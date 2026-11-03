import Tui.Width

/-!
# Text broken between words

Text whose characters each carry something of the caller's (`α`, such as how the
character is drawn) broken into rows of a width: between words where it can be,
the spaces at a break taken out and counted, a word wider than a row broken where
it reaches the edge (`wrap`), or broken wherever a row would pass the width, as
code is (`hard`). Unlike `Tui.wrap`, a character is never left out: one wider than
the width goes on a row of its own.

For a width `w ≥ 2` (a wide character takes two columns), `wrap_spec` and
`hard_spec` say no row is wider than `w` and the rows hold the text: put back the
spaces each break took out, and the text is what it was.
-/

namespace Tui.Words

variable {α : Type}

/-- The columns of a text. -/
def scols (l : List (Char × α)) : Nat := cols (l.map Prod.fst)

/-- A row of text, and the spaces taken out after it where it was broken. -/
structure Row (α : Type) where
  body : List (Char × α)
  gap : Nat := 0
  deriving Repr, Inhabited

/-- `cs` put after an open row `row` of `col` columns, a character at a time,
starting a new row where the next one does not fit: the rows this closes, the row
left open and its columns. A character always goes on an empty row. -/
def fill (w : Nat) (row : List (Char × α)) (col : Nat) : List (Char × α) → List (List (Char × α)) × List (Char × α) × Nat
  | [] => ([], row, col)
  | c :: cs =>
    if col + charWidth c.1 ≤ w ∨ col = 0 then fill w (row ++ [c]) (col + charWidth c.1) cs
    else
      let (rs, r, k) := fill w [c] (charWidth c.1) cs
      (row :: rs, r, k)

/-- `cs` broken into rows of at most `w` columns wherever it would pass them, as
code is. -/
def hard (w : Nat) (cs : List (Char × α)) : List (List (Char × α)) :=
  let (rs, r, _) := fill w [] 0 cs
  rs ++ [r]

/-- A word, or the spaces between words. -/
inductive Tok (α : Type) where
  | word (cs : List (Char × α))
  | gap (cs : List (Char × α))
  deriving Repr, Inhabited

def Tok.chars : Tok α → List (Char × α)
  | .word cs => cs
  | .gap cs => cs

/-- Text cut into words and the spaces between them. -/
def toks : List (Char × α) → List (Tok α)
  | [] => []
  | c :: cs =>
    match toks cs with
    | .word w :: ts => if c.1 = ' ' then .gap [c] :: .word w :: ts else .word (c :: w) :: ts
    | .gap g :: ts => if c.1 = ' ' then .gap (c :: g) :: ts else .word [c] :: .gap g :: ts
    | [] => [if c.1 = ' ' then .gap [c] else .word [c]]

/-- The columns of the word that comes next, if one does. -/
def nextWord : List (Tok α) → Nat
  | .word cs :: _ => scols cs
  | _ => 0

/-- Words put after an open row `row` of `col` columns, `w` wide: a word that does
not fit starts a new row, and the spaces before it are taken out; a word wider than
a row is broken where it reaches the edge. -/
def wrapT (w : Nat) (row : List (Char × α)) (col : Nat) : List (Tok α) → List (Row α)
  | [] => [⟨row, 0⟩]
  | [.gap sp] => if col + scols sp ≤ w then [⟨row ++ sp, 0⟩] else [⟨row, sp.length⟩]
  | .word ws :: ts =>
    if col + scols ws ≤ w then wrapT w (row ++ ws) (col + scols ws) ts
    else if 0 < col ∧ scols ws ≤ w then ⟨row, 0⟩ :: wrapT w ws (scols ws) ts
    else
      let (rs, r, k) := fill w row col ws
      rs.map (⟨·, 0⟩) ++ wrapT w r k ts
  | .gap sp :: ts =>
    if col + scols sp + nextWord ts ≤ w then wrapT w (row ++ sp) (col + scols sp) ts
    else if col = 0 then
      let (rs, r, k) := fill w row col sp
      rs.map (⟨·, 0⟩) ++ wrapT w r k ts
    else ⟨row, sp.length⟩ :: wrapT w [] 0 ts

/-- Text broken into rows of at most `w` columns, between words where it can be. -/
def wrap (w : Nat) (cs : List (Char × α)) : List (Row α) := wrapT w [] 0 (toks cs)

def chars (l : List (Char × α)) : List Char := l.map Prod.fst

@[simp] theorem chars_nil : chars ([] : List (Char × α)) = [] := rfl

@[simp] theorem chars_append (a b : List (Char × α)) : chars (a ++ b) = chars a ++ chars b := by
  simp [chars]

@[simp] theorem chars_cons (c : (Char × α)) (l : List (Char × α)) : chars (c :: l) = c.1 :: chars l := rfl

@[simp] theorem scols_nil : scols ([] : List (Char × α)) = 0 := rfl

@[simp] theorem scols_append (a b : List (Char × α)) : scols (a ++ b) = scols a + scols b := by
  simp [scols]

@[simp] theorem scols_cons (c : (Char × α)) (l : List (Char × α)) : scols (c :: l) = charWidth c.1 + scols l := by
  simp [scols]

/-! ## Characters a row at a time -/

theorem fill_spec (w : Nat) (hw : 2 ≤ w) : ∀ (cs row : List (Char × α)) (col : Nat),
    col = scols row → col ≤ w →
    (∀ x ∈ (fill w row col cs).1, scols x ≤ w) ∧ scols (fill w row col cs).2.1 ≤ w ∧
    (fill w row col cs).2.2 = scols (fill w row col cs).2.1 ∧
    ((fill w row col cs).1.flatMap chars) ++ chars (fill w row col cs).2.1 = chars row ++ chars cs := by
  intro cs
  induction cs with
  | nil => intro row col h1 h2; simp [fill]; omega
  | cons c cs ih =>
    intro row col h1 h2
    have c2 := charWidth_le_two c.1
    unfold fill
    split
    · have := ih (row ++ [c]) (col + charWidth c.1) (by simp; omega) (by omega)
      simpa using this
    · have := ih [c] (charWidth c.1) (by simp) (by omega)
      obtain ⟨a, b, d, e⟩ := this
      refine ⟨?_, b, d, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | hx
        · omega
        · exact a x hx
      · simp [List.flatMap_cons, e]

theorem hard_spec (w : Nat) (hw : 2 ≤ w) (cs : List (Char × α)) :
    (∀ x ∈ hard w cs, scols x ≤ w) ∧ (hard w cs).flatMap chars = chars cs := by
  obtain ⟨a, b, -, d⟩ := fill_spec w hw cs [] 0 rfl (by omega)
  unfold hard
  refine ⟨?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with hx | rfl
    · exact a x hx
    · exact b
  · simpa using d

/-! ## Words -/

/-- The spaces between words are spaces. -/
def Tok.ok : Tok α → Prop
  | .word _ => True
  | .gap cs => ∀ c ∈ cs, c.1 = ' '

theorem toks_spec (cs : List (Char × α)) :
    (toks cs).flatMap Tok.chars = cs ∧ ∀ t ∈ toks cs, t.ok := by
  induction cs with
  | nil => simp [toks]
  | cons c cs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    unfold toks
    split
    · next w ts h =>
      rw [h] at ih1 ih2
      split
      · refine ⟨by simp [Tok.chars] at ih1 ⊢; simp [ih1], ?_⟩
        intro t ht
        simp at ht
        rcases ht with rfl | ht
        · simp [Tok.ok]; assumption
        · exact ih2 t (by simp [ht])
      · refine ⟨by simp [Tok.chars] at ih1 ⊢; simp [ih1], ?_⟩
        intro t ht
        simp at ht
        rcases ht with rfl | ht
        · simp [Tok.ok]
        · exact ih2 t (by simp [ht])
    · next g ts h =>
      rw [h] at ih1 ih2
      split
      · refine ⟨by simp [Tok.chars] at ih1 ⊢; simp [ih1], ?_⟩
        intro t ht
        simp at ht
        rcases ht with rfl | ht
        · have := ih2 (.gap g) (by simp)
          simp [Tok.ok] at this ⊢
          constructor
          · assumption
          · exact this
        · exact ih2 t (by simp [ht])
      · refine ⟨by simp [Tok.chars] at ih1 ⊢; simp [ih1], ?_⟩
        intro t ht
        simp at ht
        rcases ht with rfl | rfl | ht
        · simp [Tok.ok]
        · exact ih2 _ (by simp)
        · exact ih2 t (by simp [ht])
    · next h =>
      rw [h] at ih1
      simp at ih1
      subst ih1
      split <;> simp [Tok.chars, Tok.ok] <;> intro a b h <;> subst h <;> assumption

/-- A row's text with the spaces its break took out. -/
def Row.flat (r : Row α) : List Char := chars r.body ++ List.replicate r.gap ' '

theorem spaces_chars (sp : List (Char × α)) (h : ∀ c ∈ sp, c.1 = ' ') :
    List.replicate sp.length ' ' = chars sp := by
  induction sp with
  | nil => rfl
  | cons c cs ih =>
    simp [List.replicate_succ] at *
    exact ⟨h.1.symm, ih h.2⟩

theorem fill_rows (w : Nat) (hw : 2 ≤ w) (cs row : List (Char × α)) (col : Nat)
    (h1 : col = scols row) (h2 : col ≤ w) (rest : List (Row α)) (tail : List Char)
    (hr : (∀ x ∈ rest, scols x.body ≤ w) ∧
      rest.flatMap Row.flat = chars (fill w row col cs).2.1 ++ tail) :
    (∀ x ∈ (fill w row col cs).1.map (fun b => (⟨b, 0⟩ : Row α)) ++ rest, scols x.body ≤ w) ∧
    ((fill w row col cs).1.map (fun b => (⟨b, 0⟩ : Row α)) ++ rest).flatMap Row.flat =
      chars row ++ chars cs ++ tail := by
  obtain ⟨a, -, -, d⟩ := fill_spec w hw cs row col h1 h2
  refine ⟨?_, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact a b hb
    · exact hr.1 x hx
  · rw [List.flatMap_append, hr.2, ← List.append_assoc, ← d]
    simp [Row.flat, List.flatMap_map]

theorem wrapT_spec (w : Nat) (hw : 2 ≤ w) : ∀ (ts : List (Tok α)) (row : List (Char × α)) (col : Nat),
    col = scols row → col ≤ w → (∀ t ∈ ts, t.ok) →
    (∀ r ∈ wrapT w row col ts, scols r.body ≤ w) ∧
    (wrapT w row col ts).flatMap Row.flat = chars row ++ chars (ts.flatMap Tok.chars) := by
  intro ts
  induction ts with
  | nil => intro row col h1 h2 _; simp [wrapT, Row.flat]; omega
  | cons t ts ih =>
    intro row col h1 h2 hok
    have hts : ∀ t ∈ ts, t.ok := fun t ht => hok t (by simp [ht])
    cases t with
    | word ws =>
      simp only [wrapT]
      split
      · have := ih (row ++ ws) (col + scols ws) (by simp; omega) (by omega) hts
        simpa [Tok.chars] using this
      · split
        · next hc =>
          have := ih ws (scols ws) rfl hc.2 hts
          refine ⟨?_, ?_⟩
          · intro r hr
            simp at hr
            rcases hr with rfl | hr
            · simp; omega
            · exact this.1 r hr
          · simp [Row.flat, this.2, Tok.chars]
        · obtain ⟨-, b, c, -⟩ := fill_spec w hw ws row col h1 h2
          have := ih _ _ c (by rw [c]; exact b) hts
          have := fill_rows w hw ws row col h1 h2 _ (chars (ts.flatMap Tok.chars)) this
          simpa [Tok.chars] using this
    | gap sp =>
      have hsp : ∀ c ∈ sp, c.1 = ' ' := hok (.gap sp) (by simp)
      cases ts with
      | nil =>
        simp only [wrapT]
        split
        · simp [Row.flat, Tok.chars]; omega
        · refine ⟨by simp; omega, ?_⟩
          simp [Row.flat, Tok.chars, spaces_chars sp hsp]
      | cons t' ts' =>
        simp only [wrapT]
        split
        · have := ih (row ++ sp) (col + scols sp) (by simp; omega) (by omega) hts
          simpa [Tok.chars] using this
        · split
          · obtain ⟨-, b, c, -⟩ := fill_spec w hw sp row col h1 h2
            have := ih _ _ c (by rw [c]; exact b) hts
            have := fill_rows w hw sp row col h1 h2 _ (chars ((t' :: ts').flatMap Tok.chars)) this
            simpa [Tok.chars] using this
          · have := ih [] 0 rfl (by omega) hts
            refine ⟨?_, ?_⟩
            · intro r hr
              simp at hr
              rcases hr with rfl | hr
              · simp; omega
              · exact this.1 r hr
            · simp only [List.flatMap_cons] at this ⊢
              rw [this.2]
              simp [Row.flat, Tok.chars, spaces_chars sp hsp]

theorem wrap_spec (w : Nat) (hw : 2 ≤ w) (cs : List (Char × α)) :
    (∀ r ∈ wrap w cs, scols r.body ≤ w) ∧ (wrap w cs).flatMap Row.flat = chars cs := by
  obtain ⟨h1, h2⟩ := toks_spec cs
  have := wrapT_spec w hw (toks cs) [] 0 rfl (by omega) h2
  rw [h1] at this
  simpa [wrap] using this

/-! ## The same rows, a character at a time

`wrap` recurs once per character and per word, so a line of a million characters
would take a deep stack. `Lines` makes the rows `wrap` makes of a `String`, and
`count` counts them without making them, each in one pass of a loop with no
recursion: the spaces before a word wait until the word is read, as `wrap` looks at
the next word to place them. `lake test` checks both against `wrap` on many texts
and widths. -/

/-- Where the pass is: the rows closed (kept only when `keep`) and how many, the
open row and its columns, and the spaces and the word read and not yet placed. -/
structure Lines where
  keep : Bool
  n : Nat := 0
  rows : Array (List Char) := #[]
  row : Array Char := #[]
  col : Nat := 0
  gap : Nat := 0
  word : Array Char := #[]
  wc : Nat := 0

namespace Lines

def close (s : Lines) : Lines :=
  { s with n := s.n + 1, rows := if s.keep then s.rows.push s.row.toList else s.rows,
           row := #[], col := 0 }

def put (s : Lines) (c : Char) (cw : Nat) : Lines :=
  { s with row := if s.keep then s.row.push c else s.row, col := s.col + cw }

/-- A character as `fill` places it: on the open row while it fits or the row is
empty, else on a new one. -/
def fillChar (w : Nat) (s : Lines) (c : Char) : Lines :=
  let cw := charWidth c
  if s.col + cw ≤ w ∨ s.col = 0 then s.put c cw else s.close.put c cw

/-- The word read, as `wrapT` places a word. -/
def placeWord (w : Nat) (s : Lines) : Lines :=
  let ws := s.word
  let wc := s.wc
  let s := { s with word := #[], wc := 0 }
  if s.col + wc ≤ w then ws.foldl (fun s c => s.put c (charWidth c)) s
  else if 0 < s.col ∧ wc ≤ w then ws.foldl (fun s c => s.put c (charWidth c)) s.close
  else ws.foldl (fillChar w) s

/-- `g` spaces before a word `nw` columns wide, as `wrapT` places a gap. -/
def placeGap (w : Nat) (s : Lines) (g nw : Nat) : Lines :=
  let s' := { s with gap := 0 }
  if s.col + g + nw ≤ w then (List.replicate g ' ').foldl (fun s c => s.put c 1) s'
  else if s.col = 0 then (List.replicate g ' ').foldl (fillChar w) s'
  else s'.close

/-- The spaces and the word read so far placed, at a space after a word or at the
end. -/
def flush (w : Nat) (s : Lines) : Lines :=
  if s.word.isEmpty then s else
  let s := if s.gap > 0 then placeGap w s s.gap s.wc else s
  placeWord w s

def step (w : Nat) (s : Lines) (c : Char) : Lines :=
  if c = ' ' then let s := flush w s; { s with gap := s.gap + 1 }
  else { s with word := s.word.push c, wc := s.wc + charWidth c }

/-- The end: the last word placed; spaces after it stay on its row when they fit,
and are taken out when they do not, closing no row. -/
def finish (w : Nat) (s : Lines) : Lines :=
  let s := if s.word.isEmpty then
      if s.col + s.gap ≤ w then (List.replicate s.gap ' ').foldl (fun s c => s.put c 1) { s with gap := 0 }
      else s
    else flush w s
  s.close

end Lines

/-- The rows `wrap w` makes of `text`, each the characters of its body. -/
def rows (w : Nat) (text : String) : Array (List Char) :=
  (Lines.finish w (text.foldl (Lines.step w) { keep := true })).rows

/-- How many rows `wrap w` makes of `text`, counted without making them. -/
def count (w : Nat) (text : String) : Nat :=
  (Lines.finish w (text.foldl (Lines.step w) { keep := false })).n

end Tui.Words
