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
    | .byte b => s!"byte {b}" | .up => "up" | .down => "down"
    | .left => "left" | .right => "right" | .pageUp => "pageUp"
    | .pageDown => "pageDown" | .home => "home" | .end => "end"
    | .wheel d c r => s!"wheel {d} {c} {r}"
    | .mouse b p c r => s!"mouse {b} {p} {c} {r}"
    | .motion b c r => s!"motion {repr b} {c} {r}"

def showIn (r : List Input × List UInt8) : String := s!"{repr r.1} pending {r.2}"

def input (t : T) : IO Unit := do
  let cases : List (String × List UInt8 × List Input) := [
    ("plain bytes are themselves", bytes "jq", [.byte 106, .byte 113]),
    ("Ctrl-C is byte 3", [3], [.byte 3]),
    ("CSI arrows", esc "[A" ++ esc "[B", [.up, .down]),
    ("SS3 arrows", esc "OA" ++ esc "OB", [.up, .down]),
    ("left and right arrows, CSI, SS3 and with a modifier",
      esc "[C" ++ esc "[D" ++ esc "OC" ++ esc "OD" ++ esc "[1;5D", [.right, .left, .right, .left, .left]),
    ("Home and End, all forms", esc "[H" ++ esc "[F" ++ esc "[1~" ++ esc "[4~", [.home, .end, .home, .end]),
    ("paging", esc "[5~" ++ esc "[6~", [.pageUp, .pageDown]),
    ("an unknown CSI is nothing", esc "[2~" ++ bytes "k", [.byte 107]),
    ("wheel up and down", esc "[<64;10;5M" ++ esc "[<65;3;4M", [.wheel false 10 5, .wheel true 3 4]),
    ("wheel with a modifier", esc "[<68;1;2M" ++ esc "[<85;1;2M", [.wheel false 1 2, .wheel true 1 2]),
    ("a press and its release", esc "[<0;1;2M" ++ esc "[<0;1;2m", [.mouse 0 true 1 2, .mouse 0 false 1 2]),
    ("a right press with Control", esc "[<18;3;4M", [.mouse 2 true 3 4]),
    ("motions with a button held or none, with modifiers",
      esc "[<32;1;2M" ++ esc "[<33;3;4M" ++ esc "[<34;5;6M" ++ esc "[<35;7;8M" ++ esc "[<60;9;10M" ++ esc "[<51;11;12M",
      [.motion (some 0) 1 2, .motion (some 1) 3 4, .motion (some 2) 5 6, .motion none 7 8, .motion (some 0) 9 10,
        .motion none 11 12]),
    ("a motion ending in m, a wheel's release and a fourth button are nothing",
      esc "[<35;1;2m" ++ esc "[<36;1;2m" ++ esc "[<64;1;2m" ++ esc "[<3;1;2M" ++ esc "[<66;1;2M" ++ esc "[<96;1;2M", []),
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
    esc "[M" ++ [96, 33, 33] ++ esc "[5~" ++ [27, 27] ++ esc "[<64;1;1M" ++ esc "[<0;9;9M" ++ esc "[<0;9;9m" ++ esc "[<32;9;9M" ++ esc "[C" ++ esc "OD",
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
  let line := [seg "ab", seg "漢字" { fg := some (.idx 1) }, seg "cd" { dim := true }]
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
  -- The viewport gives the rows of the lines broken between words, from any row.
  let lines : Array String := #["one", "", "a longer line of text", "漢字漢字漢字", "end"]
  let c := ({} : Counted).recount 6 0 lines
  let all := lines.toList.flatMap fun l => (Words.rows 6 l).toList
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
  let bad : Style := { fg := some (.idx 1), bold := true }
  let band : Style := { fg := some (.idx 16), bg := some (.rgb 188 207 247) }
  let f : Frame := { lines := [[seg "a\x07b" bad, seg "c" bad, seg "" {}, seg "d" band, seg "e" { fg := some (.idx 8), dim := true }],
    [{ text := "x".toList, sgr := "1;31" }]] }
  let want := "\x1b[1;1H\x1b[0;1;31ma bc\x1b[0;38;5;16;48;2;188;207;247md\x1b[0;2;90me\x1b[0m\x1b[K" ++
    "\x1b[2;1H\x1b[0;1;31mx\x1b[0m\x1b[K"
  t.check "Frame.toAnsi: rows placed, styles drawn where they change, controls blanked" (f.toAnsi == want) (toString (repr f.toAnsi))

def words (t : T) : IO Unit := do
  let text (s : String) : List (Char × Unit) := s.toList.map (·, ())
  let rows (w : Nat) (s : String) := (Words.wrap w (text s)).map fun r => (String.ofList (Words.chars r.body), r.gap)
  t.check "Words.wrap breaks between words, counting the spaces it takes out"
    (rows 5 "hello big world" == [("hello", 1), ("big", 1), ("world", 0)]) s!"{rows 5 "hello big world"}"
  t.check "Words.wrap breaks a word wider than the row"
    (rows 4 "abcdefghij" == [("abcd", 0), ("efgh", 0), ("ij", 0)]) s!"{rows 4 "abcdefghij"}"
  t.check "Words.hard breaks wherever the width is passed"
    ((Words.hard 3 (text "ab cd")).map (String.ofList ∘ Words.chars) == ["ab ", "cd"])

/-- Texts of words, runs of spaces, wide characters and words longer than a row,
made from a seed. -/
def texts (n : Nat) : List String := Id.run do
  let parts := #["a", "bb", "word", " ", "  ", "漢字", "x", "longerword", "\t", "   "]
  let mut out := ["", " ", "   ", "a", " a", "a ", "a  b", "hello big world", String.ofList (List.replicate 30 'y')]
  let mut seed := 7
  for _ in [0:n] do
    let mut s := ""
    seed := (seed * 1103515245 + 12345) % 2147483648
    for _ in [0:seed % 12] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      s := s ++ parts[seed / 65536 % parts.size]!
    out := s :: out
  return out

def lines (t : T) : IO Unit := do
  let text (s : String) : List (Char × Unit) := s.toList.map (·, ())
  let mut bad := 0
  let mut first := ""
  for s in texts 400 do
    for w in [0:14] do
      let want := (Words.wrap w (text s)).map (Words.chars ·.body)
      if (Words.rows w s).toList != want || Words.count w s != want.length then
        if bad == 0 then first := s!"{repr s} at {w}: {Words.rows w s} {Words.count w s}, wanted {want}"
        bad := bad + 1
  t.check "Words.rows and Words.count make and count Words.wrap's rows" (bad == 0) first

def widgets (t : T) : IO Unit := do
  let texts (l : List Seg) : String := String.join (l.map (String.ofList ·.text))
  let row (w : Nat) (name state : String) :=
    texts (stateRow w [seg "▌"] [seg "  └ "] name.toList {} state.toList {})
  t.check "stateRow: the name cut with …, the state whole at the right edge"
    (row 16 "a long name here" "HUNG" == "▌  └ a lon… HUNG") (row 16 "a long name here" "HUNG")
  t.check "stateRow: a short name padded" (row 16 "ab" "ok" == "▌  └ ab       ok") (row 16 "ab" "ok")
  t.check "stateRow: no room for the name, the indentation goes"
    (row 8 "name" "running" == "▌running") (row 8 "name" "running")
  t.check "stateRow: no state, the name to the edge" (row 8 "abc" "" == "▌  └ abc") (row 8 "abc" "")
  let mut ok := true
  for w in [0:20] do
    for (n, st) in [("", ""), ("name", "exit 2"), ("漢字漢字漢字", "WOKEN"), ("x", "a state wider")] do
      if width (stateRow w [seg "▌"] [seg "  "] n.toList {} st.toList {}) != w then ok := false
      if width (bandRow w 1 n.toList {} {}) != w then ok := false
  t.check "stateRow and bandRow are exactly as wide as asked" ok
  t.check "withTag: the tag at the right end while both fit"
    (texts (withTag 12 [seg "abc"] [seg "tag "]) == "abc     tag " && texts (withTag 7 [seg "abc"] [seg "tag "]) == "abc")
  t.check "centered: the selection in the middle, the window within the rows"
    ([centered 30 10 0, centered 30 10 12, centered 30 10 29, centered 5 10 3] == [0, 7, 20, 0])

def main : IO UInt32 := do
  let t : T := { bad := ← IO.mkRef 0 }
  input t
  layout t
  frame t
  words t
  lines t
  widgets t
  let bad ← t.bad.get
  IO.println s!"{bad} failed"
  return bad.toUInt32
