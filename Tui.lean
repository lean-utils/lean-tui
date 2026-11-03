import Tui.Width
import Tui.Seg
import Tui.Frame
import Tui.Rows
import Tui.Words
import Tui.Input
import Tui.Widgets

/-!
# lean-tui

The pure core of a terminal UI: columns, styled lines and frames, text broken
into rows, a viewport over wrapped lines, and keys and the mouse decoded from a
terminal's bytes, and the rows of a list (`README.md`). The terminal session, which does I/O, is
`Tui.Term`, imported on its own.
-/
