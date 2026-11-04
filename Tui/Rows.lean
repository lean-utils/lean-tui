import Tui.Width
import Tui.Words

/-!
# Text in rows

Text broken into rows of a width (`wrap`), and a viewport over many lines that
holds the lines as they are and, per line, only how many rows `wrap` makes of it,
as running totals (`Counted`); the rows themselves are made only for the lines on
screen, when a frame is drawn. So what is held grows with the text, not with a cons
cell per character, and a frame wraps a screenful. `Counted` breaks its lines
between words, as `Words.wrap` does, with `Words.count` and `Words.rows`, which
make and count `Words.wrap`'s rows (`Words.rows_wrap`, `Words.count_wrap`,
`Words.count_rows`), so a scroll over the counts is a scroll over what is drawn.
`wrap` breaks text wherever a row is full, and `rowsOf_wrap` says `rowsOf` counts
its rows.
-/

namespace Tui

/-- Text broken into rows of at most `w` columns, at least one row. A character
wider than `w` is left out. -/
def wrap (w : Nat) (text : List Char) : List (List Char) :=
  let (rows, last, _) := text.foldl (init := ([], [], 0)) fun (rows, row, used) c =>
    let cw := charWidth c
    if cw > w then (rows, row, used)
    else if used + cw ≤ w then (rows, c :: row, used + cw)
    else (row.reverse :: rows, [c], cw)
  (last.reverse :: rows).reverse

/-- The rows `wrap w` makes of a text, counted without making them
(`rowsOf_wrap`). -/
def rowsOf (w : Nat) (s : String) : Nat :=
  (s.foldl (init := (1, 0)) fun (n, used) c =>
    let cw := charWidth c
    if cw > w then (n, used)
    else if used + cw ≤ w then (n, used + cw)
    else (n + 1, cw)).1

/-- Lines, numbered from `first` as some before them went, and the rows each breaks
into between words at `width` (`Words.count`), as running totals: `ends[i]` is the rows of lines `0` to `i`. -/
structure Counted where
  width : Nat := 0
  first : Nat := 0
  lines : Array String := #[]
  ends : Array Nat := #[]
  deriving Inhabited

/-- One step of `wrap`'s fold and of `rowsOf`'s keep the count one more than the
rows done, with the same columns used. -/
theorem rowsOf_fold (w : Nat) (l : List Char) (rows : List (List Char)) (row : List Char)
    (used : Nat) :
    (l.foldl (init := ((rows.length + 1, used) : Nat × Nat)) fun (n, used) c =>
        let cw := charWidth c
        if cw > w then (n, used)
        else if used + cw ≤ w then (n, used + cw)
        else (n + 1, cw)).1 =
    ((l.foldl (init := ((rows, row, used) : List (List Char) × List Char × Nat))
        fun (rows, row, used) c =>
        let cw := charWidth c
        if cw > w then (rows, row, used)
        else if used + cw ≤ w then (rows, c :: row, used + cw)
        else (row.reverse :: rows, [c], cw)).1.length + 1) := by
  induction l generalizing rows row used with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih rows row used
    · split
      · exact ih rows (c :: row) (used + charWidth c)
      · have := ih (row.reverse :: rows) [c] (charWidth c)
        simpa using this

/-- The rows counted are the rows `wrap` makes: a view scrolls over as many rows
as it draws. -/
theorem rowsOf_wrap (w : Nat) (s : String) : rowsOf w s = (wrap w s.toList).length := by
  have := rowsOf_fold w s.toList [] [] 0
  simp only [rowsOf, String.foldl_eq_foldl_toList, wrap]
  simp only [List.length_nil, Nat.zero_add] at this
  rw [this]
  simp

namespace Counted

def total (c : Counted) : Nat := c.ends.back?.getD 0

/-- The rows of the first `i` lines. -/
def before (c : Counted) (i : Nat) : Nat :=
  if i == 0 then 0 else c.ends.getD (i - 1) c.total

/-- `src`, numbered from `first`, counted at `w`: a line that is the same as the
counted one of its number keeps its count, so text growing at its end, or losing
lines at its start, is counted only where it changed. -/
def recount (c : Counted) (w first : Nat) (src : Array String) : Counted := Id.run do
  let shift := if w == c.width && c.first ≤ first then first - c.first else c.lines.size
  let mut k := 0
  while k < src.size && shift + k < c.lines.size && src[k]! == c.lines[shift + k]! do
    k := k + 1
  if w == c.width && shift == 0 && k == src.size && k == c.lines.size then return { c with first }
  let base := c.before shift
  let mut ends := if shift == 0 then c.ends.take k
    else (c.ends.extract shift (shift + k)).map (· - base)
  let mut at_ := ends.back?.getD 0
  for l in src[k:] do
    at_ := at_ + Words.count w l
    ends := ends.push at_
  return { width := w, first, lines := src, ends }

/-- The line row `r` is in: the first whose running total is past it; the number
of lines when `r` is past them all. -/
def lineOf (c : Counted) (r : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := c.ends.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if c.ends[mid]! ≤ r then lo := mid + 1 else hi := mid
  return lo

/-- At most `h` rows from row `r`, each with the line it comes from: only those
lines are broken into rows. -/
def slice (c : Counted) (r h : Nat) : List (String × List Char) := Id.run do
  let mut out : Array (String × List Char) := #[]
  let mut i := c.lineOf r
  let mut skip := r - c.before i
  while out.size < h && i < c.lines.size do
    let line := c.lines[i]!
    for row in (Words.rows c.width line).toList.drop skip do
      if out.size < h then out := out.push (line, row)
    skip := 0
    i := i + 1
  return out.toList

/-- At most `h` rows from row `r`. -/
def rowsFrom (c : Counted) (r h : Nat) : List (List Char) := (c.slice r h).map (·.2)

end Counted

end Tui
