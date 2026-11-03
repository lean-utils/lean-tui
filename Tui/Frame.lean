import Tui.Seg

/-!
# Frames

A terminal's size, and a frame: the lines of a whole screen, written out as the
bytes that draw them over what was there.
-/

namespace Tui

structure Size where
  rows : Nat
  cols : Nat
  deriving Inhabited, DecidableEq

/-- A whole screen, a line per row from the top. -/
structure Frame where
  lines : List (List Seg)

/-- The SGR parameters of a colour, for the foreground (`base` 30) or the
background (`base` 40): the eight colours and their bright ones by their own
codes, the rest of the 256 by `5;n`, 24 bits by `2;r;g;b`. -/
def Color.sgr (base : Nat) : Color → String
  | .idx n =>
    if n < 8 then toString (base + n)
    else if n < 16 then toString (base + 60 + n - 8)
    else s!"{base + 8};5;{n}"
  | .rgb r g b => s!"{base + 8};2;{r};{g};{b}"

/-- The SGR sequence that draws a style, from a reset. -/
def Style.sgr (s : Style) : String :=
  let ps := (if s.bold then [";1"] else []) ++ (if s.dim then [";2"] else [])
    ++ (if s.italic then [";3"] else []) ++ (if s.underline then [";4"] else [])
    ++ (s.fg.map fun c => [";" ++ c.sgr 30]).getD []
    ++ (s.bg.map fun c => [";" ++ c.sgr 40]).getD []
  "\x1b[0" ++ String.join ps ++ "m"

/-- Text is not trusted: no control character reaches the terminal. -/
def visible (c : Char) : Char :=
  let n := c.toNat
  if n < 0x20 || (0x7f ≤ n && n < 0xa0) then ' ' else c

/-- The bytes that draw the frame: each line from its row's first column, in its
segments' styles, the rest of the row cleared in the terminal's own colours. A
style is written only where it changes. -/
def Frame.toAnsi (f : Frame) : String := Id.run do
  let mut out := ""
  for (line, k) in f.lines.zipIdx do
    out := out ++ s!"\x1b[{k + 1};1H"
    let mut last := ""
    for s in line do
      if s.text.isEmpty then continue
      let sgr := if s.sgr.isEmpty then s.style.sgr else s!"\x1b[0;{s.sgr}m"
      if sgr != last then
        out := out ++ sgr
        last := sgr
      out := out ++ String.ofList (s.text.map visible)
    out := out ++ "\x1b[0m\x1b[K"
  return out

end Tui
