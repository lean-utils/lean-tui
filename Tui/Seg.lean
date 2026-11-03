import Tui.Width

/-!
# Styled segments and lines

A line on a terminal is a list of segments, each a run of text in one style. Every
line drawn passes through `fitLine`, which cuts it to a width: `fitLine_width`
says it then fits, and `fitLine_append` that what fits at its start is kept whole.
-/

namespace Tui

/-- How a segment is drawn; `Style.sgr` (`Tui.Frame`) says in which colours. -/
inductive Style where
  | plain | dim | good | warn | bad | accent | queue
  deriving DecidableEq, Inhabited

/-- A run of text in one style; `band` puts it on the selection's band. `sgr`, when
not empty, is SGR parameters from elsewhere (digits, `;` and `:` only, such as a
program's output gave the text), drawn instead of `style`. -/
structure Seg where
  text : List Char
  style : Style := .plain
  band : Bool := false
  sgr : String := ""

def seg (s : String) (style : Style := .plain) : Seg := { text := s.toList, style }

/-- The columns of a line. -/
def width : List Seg → Nat
  | [] => 0
  | s :: rest => cols s.text + width rest

/-- A line cut to `w` columns: whole segments while they fit, then the start of
the first one that does not. -/
def fitLine : Nat → List Seg → List Seg
  | _, [] => []
  | w, s :: rest =>
    if cols s.text ≤ w then s :: fitLine (w - cols s.text) rest
    else [{ s with text := cut w s.text }]

theorem width_append (a b : List Seg) : width (a ++ b) = width a + width b := by
  induction a with
  | nil => simp [width]
  | cons s rest ih => simp only [List.cons_append, width, ih]; omega

theorem fitLine_width (w : Nat) (l : List Seg) : width (fitLine w l) ≤ w := by
  induction l generalizing w with
  | nil => simp [fitLine, width]
  | cons s rest ih =>
    unfold fitLine
    split
    · have := ih (w - cols s.text)
      simp only [width]
      omega
    · simp only [width]
      have := cut_cols w s.text
      omega

/-- What fits stays whole at the start of a cut line, and only the rest is cut. -/
theorem fitLine_append (w : Nat) (a b : List Seg) (h : width a ≤ w) :
    fitLine w (a ++ b) = a ++ fitLine (w - width a) b := by
  induction a generalizing w with
  | nil => simp [width]
  | cons s rest ih =>
    simp only [width] at h
    have hs : cols s.text ≤ w := by omega
    simp only [List.cons_append, fitLine, hs, ↓reduceIte, ih (w - cols s.text) (by omega)]
    simp only [width, Nat.sub_sub]

end Tui
