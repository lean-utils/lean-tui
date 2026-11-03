import Tui

/-!
# `lake test`

The pure modules against examples and their laws. A failure prints what was
expected and what came; the exit status is the number of failures. `Tui.Term` is
lean-posix's `termCtl` under names, and is checked where it runs on a pty, by the
programs that use it (rr's `test/tui.py`).
-/

open Tui

structure T where
  bad : IO.Ref Nat

def T.check (t : T) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then IO.println s!"ok   {name}"
  else
    IO.println s!"FAIL {name}{if detail.isEmpty then "" else s!": {detail}"}"
    t.bad.modify (· + 1)

def bytes (s : String) : List UInt8 := s.toUTF8.toList

def esc (s : String) : List UInt8 := 27 :: bytes s

instance : Repr Input where
  reprPrec i _ := match i with
    | .byte b => s!"byte {b}" | .up => "up" | .down => "down" | .pageUp => "pageUp"
    | .pageDown => "pageDown" | .home => "home" | .end => "end"
    | .wheel d c r => s!"wheel {d} {c} {r}"

def showIn (r : List Input × List UInt8) : String := s!"{repr r.1} pending {r.2}"

def input (t : T) : IO Unit := do
  let cases : List (String × List UInt8 × List Input) := [
    ("plain bytes are themselves", bytes "jq", [.byte 106, .byte 113]),
    ("Ctrl-C is byte 3", [3], [.byte 3]),
    ("CSI arrows", esc "[A" ++ esc "[B", [.up, .down]),
    ("SS3 arrows", esc "OA" ++ esc "OB", [.up, .down]),
    ("Home and End, all forms", esc "[H" ++ esc "[F" ++ esc "[1~" ++ esc "[4~", [.home, .end, .home, .end]),
    ("paging", esc "[5~" ++ esc "[6~", [.pageUp, .pageDown]),
    ("an unknown CSI is nothing", esc "[2~" ++ bytes "k", [.byte 107]),
    ("wheel up and down", esc "[<64;10;5M" ++ esc "[<65;3;4M", [.wheel false 10 5, .wheel true 3 4]),
    ("wheel with a modifier", esc "[<68;1;2M" ++ esc "[<85;1;2M", [.wheel false 1 2, .wheel true 1 2]),
    ("a press, a release and a motion are nothing", esc "[<0;1;2M" ++ esc "[<64;1;2m" ++ esc "[<35;1;2M", []),
    ("a report without SGR is skipped whole", esc "[M" ++ [96, 40, 40] ++ bytes "j", [.byte 106]),
    ("ESC before a plain byte drops the ESC", esc "j", [.byte 106]),
    ("ESC ESC then a sequence", 27 :: esc "[A", [.up])]
  for (name, bs, want) in cases do
    let got := readInput [] bs
    t.check s!"input: {name}" (got == (want, [])) (showIn got)
  -- A read that ends inside a sequence leaves it pending, whatever it is.
  for bs in [esc "", esc "[", esc "[<64;1", esc "[M" ++ [96]] do
    let got := readInput [] bs
    t.check s!"input: {bs} is pending" (got == ([], bs)) (showIn got)
  -- Reads cut anywhere decode as the whole: each split point of each stream.
  let streams := [
    bytes "jk" ++ esc "[A" ++ esc "[<65;12;7M" ++ esc "OB" ++ bytes "q",
    esc "[M" ++ [96, 33, 33] ++ esc "[5~" ++ [27, 27] ++ esc "[<64;1;1M",
    27 :: bytes "x" ++ esc "[2~" ++ esc "[H"]
  for s in streams do
    let whole := readInput [] s
    let mut ok := true
    for k in [0:s.length + 1] do
      let (a, p) := readInput [] (s.take k)
      let (b, q) := readInput p (s.drop k)
      if (a ++ b, q) != whole then ok := false
    t.check s!"input: every split of {s.length} bytes decodes as the whole" ok (showIn whole)

def segs (l : List Seg) : List (List Char) := l.map (·.text)

def layout (t : T) : IO Unit := do
  t.check "charWidth: ASCII 1, CJK 2, emoji 2, combining 1"
    ([charWidth 'a', charWidth '漢', charWidth '🚀', charWidth '́'] == [1, 2, 2, 1])
  t.check "cut stops before a wide character that does not fit"
    (cut 3 "a漢字".toList == "a漢".toList && cut 2 "a漢".toList == "a".toList)
  let line := [seg "ab", seg "漢字" .bad, seg "cd" .dim]
  t.check "fitLine keeps whole segments, then cuts"
    (segs (fitLine 5 line) == ["ab".toList, "漢".toList]) s!"{segs (fitLine 5 line)}"
  for w in [0:10] do
    t.check s!"fitLine at {w} fits" (width (fitLine w line) ≤ w)
  t.check "wrap breaks at the width and leaves out what is wider"
    (wrap 3 "abcdefg".toList == ["abc", "def", "g"].map (·.toList)
      && wrap 1 "a漢b".toList == ["a", "b"].map (·.toList))
  let texts := ["", "hello world", "漢字かな交じり文", "a\tb", String.ofList (List.replicate 200 'x')]
  let mut ok := true
  for s in texts do
    for w in [0:12] do
      if rowsOf w s != (wrap w s.toList).length then ok := false
  t.check "rowsOf counts wrap's rows" ok
  -- The viewport gives the rows of the lines wrapped, from any row.
  let lines : Array String := #["one", "", "a longer line of text", "漢字漢字漢字", "end"]
  let c := ({} : Counted).recount 6 0 lines
  let all := lines.toList.flatMap fun l => wrap 6 l.toList
  ok := c.total == all.length
  for r in [0:all.length + 2] do
    for h in [0:5] do
      if c.rowsFrom r h != (all.drop r).take h then ok := false
  t.check "Counted: rowsFrom is the rows of the wrapped lines" ok
  -- Counting grown text on from the last count is counting it anew.
  let grown := lines.push "more text here" |>.extract 2 6
  let again := c.recount 6 2 grown
  let fresh := ({} : Counted).recount 6 2 grown
  t.check "Counted: a recount after growth and a cut is a fresh count"
    (again.ends == fresh.ends && again.first == 2) s!"{again.ends} {fresh.ends}"

def frame (t : T) : IO Unit := do
  let f : Frame := { lines := [[seg "a\x07b" .bad, { text := "c".toList, band := true }], [{ text := "x".toList, sgr := "1;31" }]] }
  let want := "\x1b[1;1H\x1b[0;1;31ma b\x1b[0m\x1b[48;2;188;207;247m\x1b[38;5;16mc\x1b[0m\x1b[K" ++
    "\x1b[2;1H\x1b[0;1;31mx\x1b[0m\x1b[K"
  t.check "Frame.toAnsi: rows placed, styles drawn, controls blanked" (f.toAnsi == want) (toString (repr f.toAnsi))

def words (t : T) : IO Unit := do
  let text (s : String) : List (Char × Unit) := s.toList.map (·, ())
  let rows (w : Nat) (s : String) := (Words.wrap w (text s)).map fun r => (String.ofList (Words.chars r.body), r.gap)
  t.check "Words.wrap breaks between words, counting the spaces it takes out"
    (rows 5 "hello big world" == [("hello", 1), ("big", 1), ("world", 0)]) s!"{rows 5 "hello big world"}"
  t.check "Words.wrap breaks a word wider than the row"
    (rows 4 "abcdefghij" == [("abcd", 0), ("efgh", 0), ("ij", 0)]) s!"{rows 4 "abcdefghij"}"
  t.check "Words.hard breaks wherever the width is passed"
    ((Words.hard 3 (text "ab cd")).map (String.ofList ∘ Words.chars) == ["ab ", "cd"])

def main : IO UInt32 := do
  let t : T := { bad := ← IO.mkRef 0 }
  input t
  layout t
  frame t
  words t
  let bad ← t.bad.get
  IO.println s!"{bad} failed"
  return bad.toUInt32
