import Tui.Width

/-!
# Styled segments and lines

A line on a terminal is a list of segments, each a run of text in one style. Every
line drawn passes through `fitLine`, which cuts it to a width: `fitLine_width`
says it then fits, and `fitLine_append` that what fits at its start is kept whole.
-/

namespace Tui

/-- A colour: one of the terminal's 256, or a colour of 24 bits. -/
inductive Color where
  | idx (n : Nat)
  | rgb (r g b : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- How a segment is drawn: its colours, none for the terminal's own, and its
attributes. `Style.sgr` (`Tui.Frame`) says in which SGR. -/
structure Style where
  fg : Option Color := none
  bg : Option Color := none
  bold : Bool := false
  dim : Bool := false
  italic : Bool := false
  underline : Bool := false
  deriving DecidableEq, Inhabited, Repr

/-- The style with its background set: what a band puts under a segment. -/
def Style.on (s : Style) (bg : Option Color) : Style := { s with bg }

/-- A run of text in one style. `sgr`, when not empty, is SGR parameters from
elsewhere (digits, `;` and `:` only, such as a program's output gave the text),
drawn instead of `style`. -/
structure Seg where
  text : List Char
  style : Style := {}
  sgr : String := ""

def seg (s : String) (style : Style := {}) : Seg := { text := s.toList, style }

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

@[simp] theorem width_nil : width [] = 0 := rfl
@[simp] theorem width_cons (s : Seg) (l : List Seg) : width (s :: l) = cols s.text + width l := rfl

theorem width_append (a b : List Seg) : width (a ++ b) = width a + width b := by
  induction a with
  | nil => simp
  | cons s rest ih => simp only [List.cons_append, width, ih]; omega

theorem fitLine_width (w : Nat) (l : List Seg) : width (fitLine w l) ≤ w := by
  induction l generalizing w with
  | nil => simp [fitLine]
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

/-- A line that fits is kept whole. -/
theorem fitLine_of_le (w : Nat) (l : List Seg) (h : width l ≤ w) : fitLine w l = l := by
  have := fitLine_append w l [] h
  simpa [fitLine] using this

end Tui
