# lean-tui

The generic part of a terminal UI in Lean 4, with theorems: columns, styled lines
and frames, text broken into rows, a viewport over wrapped lines, the rows of a
list, keys and the mouse decoded from a terminal's bytes, and the terminal
session. Written for rr's
viewer, rrtuilean, and taken out of it with nothing changed on its screen; its
Markdown library, lean-markdown, counts columns and breaks lines through it too,
so the two keep one count of columns.

    import Tui          -- the pure modules
    import Tui.Term     -- the terminal session, the one module that does I/O

| Module       | What |
| ------------ | ---- |
| `Tui.Width`  | `charWidth` (two columns for East Asian Width W and F of Unicode 17.0.0, else one), `cols` of a text, `cut` to a width, `spaces` |
| `Tui.Seg`    | `Color` (of the 256, or 24 bits), `Style` (colours, bold, dim, italic, underline), `Seg` (a run of text in one style, or in SGR parameters given), `width` of a line, `fitLine` |
| `Tui.Frame`  | `Size`, `Frame` (a line per row) and `Frame.toAnsi`, which writes it with a style only where it changes and no control character of the text reaching the terminal |
| `Tui.Rows`   | `wrap` (text into rows of a width, a character wider than it left out), `rowsOf` (its rows counted), `Counted` (lines with running totals of their rows broken between words: a viewport that breaks only the lines on screen, each row with its line, `slice`) |
| `Tui.Words`  | text whose characters carry the caller's attributes, broken between words (`Words.wrap`) or wherever the width is passed (`Words.hard`), no character left out; `Words.rows` and `Words.count`, the same rows of a `String` made and counted in a loop, with no recursion per character (`Words.rows_wrap`, `Words.count_wrap`) |
| `Tui.Widgets`| the rows of a list, each exactly as wide as asked: `stateRow` (a bar, an indentation, a name cut with `…`, a state whole at the right edge), `bandRow`, `withTag` (a line with a tag at its right end while both fit), `ellipsis`, `pad`, and the window of a list's rows (`windowFirst`, `centered`) |
| `Tui.Input`  | `decodeInput` and `readInput`: bytes into `Input`s (plain bytes, cursor and paging keys of CSI and SS3; of SGR mouse reports wheel steps, the presses and releases of buttons 0 to 2 and motions), a sequence cut by a read left pending, with no timer |
| `Tui.Term`   | the full screen in raw mode through lean-posix's `termCtl` (https://github.com/lean-utils/lean-posix): enter, restore on every exit and signal that can be caught, hand the terminal to a new build across `exec`, its size, stdin and SIGWINCH on a kqueue, and reading what the terminal sent |

A program names its own palette as `Style`s; the library has none. The API is what rrtuilean uses and no
more, so it may change while it grows; a user pins it by commit.

## What is proved

Checked by `lake build`, with no `sorry`:

- `cut_cols`, `cut_of_le`: a cut text fits, and a text that fits is kept whole.
- `fitLine_width`, `fitLine_append`: a fitted line is no wider than the width, and
  what fits at its start is kept whole, only the rest cut.
- `fitLine_of_le`: a line that fits is kept whole.
- `rowsOf_wrap`: the rows counted are the rows `wrap` makes.
- `stateRow_width`, `bandRow_width`: a row of a list is exactly the width asked;
  `stateRow_state`: its state stands whole at its right end whenever the width
  holds it, the name cut first (`ellipsis_cols`, `ellipsis_of_le`), then the
  indentation.
- `withTag_width`, `withTag_prefix`: a tagged line fits, and keeps the line whole
  at its start whenever it fits.
- `windowFirst_le`, `centered_shows`: a window over a list's rows shows only rows
  there are, and one centred on a row shows it.
- `Words.wrap_spec`, `Words.hard_spec` (for a width of at least 2): no row is
  wider than the width, and the rows with the spaces each break took out put back
  are the text.
- `Words.rows_wrap`, `Words.count_wrap`, `Words.count_rows`: the loops make and
  count the rows `Words.wrap` makes of a `String`; `Counted` counts a line with
  `count` and `slice` breaks it with `rows`, at the same width.
- `charWidth_le_two`, `charWidth_pos`, and the `cols` of an append, a cons and
  spaces.

A `#guard` checks that `charWidth`'s binary search agrees with a scan of every
range at each code point where either could change. `lake test` checks the input
decoder (every split of a stream into two reads decodes as the whole), the
viewport against the rows wrapped, a recount against a fresh count, a frame's
bytes, the word wrap, `Words.rows` and `Words.count` against `Words.wrap` on 400
texts at 14 widths (so `Counted` scrolls over as many rows as it draws), and the
widgets, on examples. `Tui.Term` is checked where it runs, on a
pty, by the programs that use it (rr's `test/tui.py`); lean-posix's own tests
check `termCtl`.

## Toolchain

`lean-toolchain` pins `leanprover/lean4:nightly-2026-11-19`, the nightly shared
by the owner's Lean repositories; lean-posix is pinned by commit in
`lakefile.lean`.

    lake build        # the library; also checks every theorem
    lake test         # the tests above

MIT, `LICENSE`.
