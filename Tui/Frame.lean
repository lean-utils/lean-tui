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

/-- The SGR sequence that draws a style, from a reset. -/
def Style.sgr : Style → String
  | .plain => "\x1b[0m" | .dim => "\x1b[0;2m" | .good => "\x1b[0;32m"
  | .warn => "\x1b[0;1;33m" | .bad => "\x1b[0;1;31m" | .accent => "\x1b[0;34m"
  | .queue => "\x1b[0;1;48;5;252;38;5;235m"

/-- Text is not trusted: no control character reaches the terminal. -/
def visible (c : Char) : Char :=
  let n := c.toNat
  if n < 0x20 || (0x7f ≤ n && n < 0xa0) then ' ' else c

/-- The bytes that draw the frame: each line from its row's first column, in its
segments' styles, the rest of the row cleared. -/
def Frame.toAnsi (f : Frame) : String := Id.run do
  let mut out := ""
  for (line, k) in f.lines.zipIdx do
    out := out ++ s!"\x1b[{k + 1};1H"
    for s in line do
      out := out ++ if s.sgr.isEmpty then s.style.sgr else s!"\x1b[0;{s.sgr}m"
      if s.band then
        out := out ++ "\x1b[48;2;188;207;247m" ++ (if s.style == .plain then "\x1b[38;5;16m" else "")
      out := out ++ String.ofList (s.text.map visible)
    out := out ++ "\x1b[0m\x1b[K"
  return out

end Tui
