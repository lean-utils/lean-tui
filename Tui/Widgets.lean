import Tui.Seg

/-!
# Widgets of a list

The rows a sidebar is drawn of, each exactly as wide as asked: a row of a tree
with its state at the right edge (`stateRow`), a band across the list
(`bandRow`), a line with a tag at its right end while both fit (`withTag`), and
the window of a list's rows a view shows (`windowFirst`, `centered`).

What is proved, for every width:

- `stateRow_width`, `bandRow_width`: the row is exactly the width asked.
- `stateRow_state`: the state stands whole at the row's right end whenever the
  width holds it; the name is cut first, ending in `…` (`ellipsis_cols`,
  `ellipsis_of_le`), then the indentation.
- `withTag_width`, `withTag_prefix`: a tagged line fits, and the line is kept
  whole at its start whenever it fits.
- `windowFirst_le`, `centered_shows`: the window shows only rows there are, and a
  window centred on a row shows it.
-/

namespace Tui

/-- `n` spaces in a style. -/
def pad (n : Nat) (style : Style := {}) : Seg := { text := spaces n, style }

@[simp] theorem pad_cols (n : Nat) (style : Style) : cols (pad n style).text = n := by
  simp [pad, spaces]

/-- A text cut to `w` columns, ending in `…` where it was cut. -/
def ellipsis (w : Nat) (t : List Char) : List Char :=
  if cols t ≤ w then t else if w = 0 then [] else cut (w - 1) t ++ ['…']

theorem ellipsis_cols (w : Nat) (t : List Char) : cols (ellipsis w t) ≤ w := by
  unfold ellipsis
  split
  · assumption
  · split
    · simp
    · have := cut_cols (w - 1) t
      simp only [cols_append, cols_cons, cols_nil]
      have : charWidth '…' = 1 := by native_decide
      omega

/-- A text that fits is kept whole. -/
theorem ellipsis_of_le (w : Nat) (t : List Char) (h : cols t ≤ w) : ellipsis w t = t := by
  simp [ellipsis, h]

/-- A row of a list `w` columns wide: `lead` (a bar, say) at its start, then
`indent`, then `name` in `style`, cut with `…` where it does not fit, then `state`
in `stateStyle` at the right edge, a blank before it, the rest in `style`. The name
is cut first; with no column left for it, the indentation goes too, and only what
does not fit of `lead` is cut. The state is cut only when the width does not hold
it. -/
def stateRow (w : Nat) (lead indent : List Seg) (name : List Char) (style : Style)
    (state : List Char) (stateStyle : Style) : List Seg :=
  let st := cut w state
  let left := w - cols st
  let gap := if st.isEmpty then 0 else 1
  let lead' := fitLine left lead
  let body := if width lead + width indent + gap < left then
      indent ++ [{ text := ellipsis (left - width lead - width indent - gap) name, style }]
    else []
  lead' ++ body ++ [pad (left - width lead' - width body) style, { text := st, style := stateStyle }]

theorem stateRow_width (w : Nat) (lead indent : List Seg) (name : List Char) (style : Style)
    (state : List Char) (stateStyle : Style) :
    width (stateRow w lead indent name style state stateStyle) = w := by
  simp only [stateRow]
  have hst := cut_cols w state
  generalize cut w state = st at *
  generalize hgap : (if st.isEmpty then 0 else 1) = gap
  have hl := fitLine_width (w - cols st) lead
  split
  · rename_i h
    rw [fitLine_of_le _ _ (by omega)]
    have he := ellipsis_cols (w - cols st - width lead - width indent - gap) name
    simp only [width_append, width_cons, width_nil, pad_cols] at *
    omega
  · simp only [width_append, width_cons, width_nil, pad_cols] at *
    omega

/-- The state stands whole at the right end of the row whenever the width holds it. -/
theorem stateRow_state (w : Nat) (lead indent : List Seg) (name : List Char) (style : Style)
    (state : List Char) (stateStyle : Style) (h : cols state ≤ w) :
    (stateRow w lead indent name style state stateStyle).getLast? =
      some { text := state, style := stateStyle } := by
  simp only [stateRow, cut_of_le w state h]
  simp

/-- A band `w` columns wide: `lead` columns, then `text` in `textStyle` cut at the
width, the rest in `fill`. -/
def bandRow (w lead : Nat) (text : List Char) (textStyle fill : Style) : List Seg :=
  let l := min lead w
  let t := cut (w - l) text
  [pad l fill, { text := t, style := textStyle }, pad (w - l - cols t) fill]

theorem bandRow_width (w lead : Nat) (text : List Char) (textStyle fill : Style) :
    width (bandRow w lead text textStyle fill) = w := by
  simp only [bandRow, width_cons, width_nil, pad_cols]
  have := cut_cols (w - min lead w) text
  omega

/-- A line `w` columns wide at most with `tag` at its right end, a blank at least
between them, when both fit; else the line alone, cut. -/
def withTag (w : Nat) (line tag : List Seg) (style : Style := {}) : List Seg :=
  if width line + 1 + width tag ≤ w then line ++ pad (w - width line - width tag) style :: tag
  else fitLine w line

theorem withTag_width (w : Nat) (line tag : List Seg) (style : Style) :
    width (withTag w line tag style) ≤ w := by
  unfold withTag
  split
  · simp only [width_append, width_cons, pad_cols]; omega
  · exact fitLine_width w line

/-- The line is kept whole at the start whenever it fits. -/
theorem withTag_prefix (w : Nat) (line tag : List Seg) (style : Style) (h : width line ≤ w) :
    ∃ rest, withTag w line tag style = line ++ rest := by
  unfold withTag
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by rw [fitLine_of_le w line h, List.append_nil]⟩

/-- The first of `len` rows a window `h` rows high shows: `want`, moved up so that
it shows only rows there are. -/
def windowFirst (len h want : Nat) : Nat := min want (len - h)

/-- The first row of a window `h` high over `len` rows with row `sel` in its middle. -/
def centered (len h sel : Nat) : Nat := windowFirst len h (sel - h / 2)

theorem windowFirst_le (len h want : Nat) : windowFirst len h want ≤ len - h := by
  simp only [windowFirst]; omega

/-- A window centred on a row there is shows it. -/
theorem centered_shows (len h sel : Nat) (hs : sel < len) (hh : 0 < h) :
    centered len h sel ≤ sel ∧ sel < centered len h sel + h := by
  simp only [centered, windowFirst]
  have : h / 2 < h := Nat.div_lt_self hh (by decide)
  omega

end Tui
