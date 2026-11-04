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
the next word to place them. `rows_wrap` and `count_wrap` prove both make and
count `wrap`'s rows. -/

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

/-! ## The loop makes `wrap`'s rows

A pass at any point is in the middle of `wrapT`: the rows it has closed are the
rows `wrapT` makes first, and its open row, its columns, and the spaces and word it
holds unplaced, followed by the rest of the text, give the rows `wrapT` makes after
them (`Lines.run_ends`). `count` runs the same pass keeping no row
(`Lines.erase`), so it counts what `rows` makes. -/

theorem toks_cons_space (c : Char × α) (r : List (Char × α)) (h : c.1 = ' ') :
    ∃ g ts, toks (c :: r) = .gap g :: ts := by
  rw [toks.eq_2]; split <;> simp [h]

theorem toks_cons_word (c : Char × α) (r : List (Char × α)) (h : c.1 ≠ ' ') :
    ∃ v ts, toks (c :: r) = .word v :: ts := by
  rw [toks.eq_2]; split <;> simp [h]

/-- A word followed by the end or a space is one token. -/
theorem toks_word (ws rest : List (Char × α)) (hne : ws ≠ []) (hw : ∀ c ∈ ws, c.1 ≠ ' ')
    (hr : ∀ c ∈ rest.head?, c.1 = ' ') : toks (ws ++ rest) = .word ws :: toks rest := by
  induction ws with
  | nil => contradiction
  | cons c cs ih =>
    have hc : c.1 ≠ ' ' := hw c (by simp)
    cases cs with
    | nil =>
      cases rest with
      | nil => simp [toks, hc]
      | cons d r =>
        obtain ⟨g, ts, e⟩ := toks_cons_space d r (hr d (by simp))
        simp only [List.cons_append, List.nil_append]
        rw [toks.eq_2, e]; simp [hc]
    | cons d ds =>
      have := ih (by simp) (fun x hx => hw x (by simp [hx]))
      simp only [List.cons_append] at this ⊢
      rw [toks.eq_2, this]; simp [hc]

/-- Spaces followed by the end or a word are one token. -/
theorem toks_gap (sp rest : List (Char × α)) (hne : sp ≠ []) (hs : ∀ c ∈ sp, c.1 = ' ')
    (hr : ∀ c ∈ rest.head?, c.1 ≠ ' ') : toks (sp ++ rest) = .gap sp :: toks rest := by
  induction sp with
  | nil => contradiction
  | cons c cs ih =>
    have hc : c.1 = ' ' := hs c (by simp)
    cases cs with
    | nil =>
      cases rest with
      | nil => simp [toks, hc]
      | cons d r =>
        obtain ⟨g, ts, e⟩ := toks_cons_word d r (hr d (by simp))
        simp only [List.cons_append, List.nil_append]
        rw [toks.eq_2, e]; simp [hc]
    | cons d ds =>
      have := ih (by simp) (fun x hx => hs x (by simp [hx]))
      simp only [List.cons_append] at this ⊢
      rw [toks.eq_2, this]; simp [hc]

/-- A text with nothing of the caller's. -/
private def plain (l : List Char) : List (Char × Unit) := l.map (·, ())

@[local simp] private theorem plain_nil : plain [] = [] := rfl
@[local simp] private theorem plain_cons (c : Char) (l : List Char) : plain (c :: l) = (c, ()) :: plain l := rfl
@[local simp] private theorem plain_append (a b : List Char) : plain (a ++ b) = plain a ++ plain b := by simp [plain]
@[local simp] private theorem chars_plain (l : List Char) : chars (plain l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]
@[local simp] private theorem scols_plain (l : List Char) : scols (plain l) = cols l := by
  simp [scols, ← chars.eq_1]
@[local simp] private theorem plain_chars (l : List (Char × Unit)) : plain (chars l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

/-- What a pass holds, as lists. -/
private structure View where
  keep : Bool
  n : Nat
  rows : List (List Char)
  row : List Char
  col : Nat
  gap : Nat
  word : List Char
  wc : Nat

namespace Lines

private def view (s : Lines) : View := ⟨s.keep, s.n, s.rows.toList, s.row.toList, s.col, s.gap, s.word.toList, s.wc⟩

private theorem close_view (s : Lines) (hk : s.keep = true) :
    s.close.view = { s.view with n := s.n + 1, rows := s.rows.toList ++ [s.row.toList], row := [], col := 0 } := by
  simp [close, view, hk]

private theorem put_view (s : Lines) (hk : s.keep = true) (c : Char) (cw : Nat) :
    (s.put c cw).view = { s.view with row := s.row.toList ++ [c], col := s.col + cw } := by
  simp [put, view, hk]

private theorem foldl_put (ws : List Char) : ∀ (s : Lines), s.keep = true →
    (ws.foldl (fun s c => s.put c (charWidth c)) s).view =
      { s.view with row := s.row.toList ++ ws, col := s.col + cols ws } := by
  induction ws with
  | nil => intro s _; simp [view]
  | cons c cs ih =>
    intro s hk
    simp only [List.foldl_cons]
    rw [ih _ (by simp [put, hk])]
    simp [put, view, hk]; omega

private theorem foldl_spaces (g : Nat) : ∀ (s : Lines), s.keep = true →
    ((List.replicate g ' ').foldl (fun s c => s.put c 1) s).view =
      { s.view with row := s.row.toList ++ List.replicate g ' ', col := s.col + g } := by
  induction g with
  | zero => intro s _; simp [view]
  | succ g ih =>
    intro s hk
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih _ (by simp [put, hk])]
    simp [put, view, hk]; omega

private theorem foldl_fillChar (w : Nat) (ws : List Char) : ∀ (s : Lines), s.keep = true →
    (ws.foldl (fillChar w) s).view =
      let f := fill w (plain s.row.toList) s.col (plain ws)
      { s.view with n := s.n + f.1.length, rows := s.rows.toList ++ f.1.map chars,
                    row := chars f.2.1, col := f.2.2 } := by
  induction ws with
  | nil => intro s _; simp [view, fill]
  | cons c cs ih =>
    intro s hk
    simp only [List.foldl_cons, plain_cons]
    rw [fill.eq_2]
    by_cases h : s.col + charWidth c ≤ w ∨ s.col = 0
    · have e : fillChar w s c = s.put c (charWidth c) := by simp [fillChar, h]
      rw [e, ih _ (by simp [put, hk])]
      simp [put, view, hk, h]
    · have e : fillChar w s c = s.close.put c (charWidth c) := by simp [fillChar, h]
      rw [e, ih _ (by simp [put, close, hk])]
      simp [put, close, view, hk, h]
      omega

/-- Lines `s` in the middle of `ts`: `wrapT` makes rows `R` of `ts` before what it
makes of `ts'` from `s'`, and `s'` has closed `R` after `s`'s rows. -/
private def Emits (w : Nat) (s s' : Lines) (ts ts' : List (Tok Unit)) : Prop :=
  ∃ R : List (Row Unit),
    wrapT w (plain s.row.toList) s.col ts = R ++ wrapT w (plain s'.row.toList) s'.col ts' ∧
    s'.rows.toList = s.rows.toList ++ R.map (chars ·.body) ∧ s'.n = s.n + R.length

/-- `s'` has closed every row `wrapT` makes of `ts` from `s`. -/
private def Ends (w : Nat) (s s' : Lines) (ts : List (Tok Unit)) : Prop :=
  s'.rows.toList = s.rows.toList ++ (wrapT w (plain s.row.toList) s.col ts).map (chars ·.body) ∧
    s'.n = s.n + (wrapT w (plain s.row.toList) s.col ts).length

private theorem Emits.trans {w : Nat} {s s1 s2 : Lines} {ts ts1 ts2 : List (Tok Unit)}
    (a : Emits w s s1 ts ts1) (b : Emits w s1 s2 ts1 ts2) : Emits w s s2 ts ts2 := by
  obtain ⟨R, a1, a2, a3⟩ := a
  obtain ⟨R', b1, b2, b3⟩ := b
  exact ⟨R ++ R', by rw [a1, b1]; simp, by rw [b2, a2]; simp, by rw [b3, a3]; simp; omega⟩

private theorem Emits.ends {w : Nat} {s s1 s2 : Lines} {ts ts1 : List (Tok Unit)}
    (a : Emits w s s1 ts ts1) (b : Ends w s1 s2 ts1) : Ends w s s2 ts := by
  obtain ⟨R, a1, a2, a3⟩ := a
  obtain ⟨b1, b2⟩ := b
  refine ⟨?_, ?_⟩
  · rw [b1, a1, a2]; simp
  · rw [b2, a1, a3]; simp; omega

private theorem close_ends (w : Nat) (s : Lines) (hk : s.keep = true) : Ends w s s.close [] := by
  simp [Ends, wrapT, close, hk]

/-- What a fold keeps when each step keeps it. -/
private theorem foldl_keeps {β : Type} (P : Lines → Prop) (f : Lines → β → Lines)
    (h : ∀ s c, P s → P (f s c)) (l : List β) : ∀ s, P s → P (l.foldl f s) := by
  induction l with
  | nil => intro s hs; exact hs
  | cons c cs ih => intro s hs; exact ih _ (h s c hs)

/-- The fields placing text leaves alone. -/
private def Same (s t : Lines) : Prop := t.keep = s.keep ∧ t.gap = s.gap ∧ t.word = s.word ∧ t.wc = s.wc

private theorem same_put (s t : Lines) (c : Char) (cw : Nat) (h : Same s t) : Same s (t.put c cw) := by
  simpa [Same, put] using h

private theorem same_close (s t : Lines) (h : Same s t) : Same s t.close := by
  simpa [Same, close] using h

private theorem same_fillChar (w : Nat) (s t : Lines) (c : Char) (h : Same s t) : Same s (fillChar w t c) := by
  simp only [fillChar]; split
  · exact same_put _ _ _ _ h
  · exact same_put _ _ _ _ (same_close _ _ h)

private theorem placeWord_emits (w : Nat) (s : Lines) (hk : s.keep = true) (hwc : s.wc = cols s.word.toList)
    (ts : List (Tok Unit)) : Emits w s (placeWord w s) (.word (plain s.word.toList) :: ts) ts := by
  have hw : scols (plain s.word.toList) = s.wc := by simp [hwc]
  obtain ⟨t, ht⟩ : ∃ t, t = placeWord w s := ⟨_, rfl⟩
  rw [← ht]
  by_cases h : s.col + s.wc ≤ w
  · have e : t = List.foldl (fun s c => s.put c (charWidth c)) { s with word := #[], wc := 0 } s.word.toList := by
      rw [ht]; simp [placeWord, h, Array.foldl_toList]
    have f := foldl_put s.word.toList { s with word := #[], wc := 0 } hk
    rw [← e] at f
    simp only [view, View.mk.injEq] at f
    obtain ⟨-, hn, hr, hrow, hcol, -⟩ := f
    refine ⟨[], ?_, ?_, ?_⟩
    · rw [hrow, hcol]; simp only [wrapT, hw, ite_eq_left h, plain_append, List.nil_append]; rw [hwc]
    · simp [hr]
    · simp [hn]
  · by_cases h2 : 0 < s.col ∧ s.wc ≤ w
    · have e : t = List.foldl (fun s c => s.put c (charWidth c)) ({ s with word := #[], wc := 0 } : Lines).close
          s.word.toList := by
        rw [ht]; simp [placeWord, h, h2, Array.foldl_toList]
      have f := foldl_put s.word.toList ({ s with word := #[], wc := 0 } : Lines).close (by simp [close, hk])
      rw [← e] at f
      simp only [view, View.mk.injEq] at f
      obtain ⟨-, hn, hr, hrow, hcol, -⟩ := f
      refine ⟨[⟨plain s.row.toList, 0⟩], ?_, ?_, ?_⟩
      · rw [hrow, hcol]; simp only [wrapT, hw, ite_eq_right h, ite_eq_left h2]; simp [close, hwc]
      · simp [hr, close, hk]
      · simp [hn, close]
    · have e : t = List.foldl (fillChar w) { s with word := #[], wc := 0 } s.word.toList := by
        rw [ht]; simp [placeWord, h, h2, Array.foldl_toList]
      have f := foldl_fillChar w s.word.toList { s with word := #[], wc := 0 } hk
      rw [← e] at f
      simp only [view, View.mk.injEq] at f
      obtain ⟨-, hn, hr, hrow, hcol, -⟩ := f
      refine ⟨(fill w (plain s.row.toList) s.col (plain s.word.toList)).1.map (⟨·, 0⟩), ?_, ?_, ?_⟩
      · rw [hrow, hcol]; simp only [wrapT, hw, ite_eq_right h, ite_eq_right h2, plain_chars]
      · simp [hr, Function.comp_def]
      · simp [hn]

private theorem same_putFold (s t : Lines) (l : List Char) (h : Same s t) :
    Same s (l.foldl (fun s c => s.put c (charWidth c)) t) :=
  foldl_keeps (Same s) _ (fun _ _ h => same_put _ _ _ _ h) l t h

private theorem placeWord_same (w : Nat) (s : Lines) : Same { s with word := #[], wc := 0 } (placeWord w s) := by
  have h0 : Same { s with word := #[], wc := 0 } { s with word := #[], wc := 0 } := ⟨rfl, rfl, rfl, rfl⟩
  simp only [placeWord, ← Array.foldl_toList]
  split
  · exact same_putFold _ _ _ h0
  · split
    · exact same_putFold _ _ _ (same_close _ _ h0)
    · exact foldl_keeps _ _ (fun _ _ h => same_fillChar _ _ _ _ h) _ _ h0

private theorem placeGap_same (w : Nat) (s : Lines) (g nw : Nat) : Same { s with gap := 0 } (placeGap w s g nw) := by
  have h0 : Same { s with gap := 0 } { s with gap := 0 } := ⟨rfl, rfl, rfl, rfl⟩
  simp only [placeGap]
  split
  · exact foldl_keeps _ _ (fun _ _ h => same_put _ _ _ _ h) _ _ h0
  · split
    · exact foldl_keeps _ _ (fun _ _ h => same_fillChar _ _ _ _ h) _ _ h0
    · exact same_close _ _ h0

private theorem placeGap_emits (w : Nat) (s : Lines) (hk : s.keep = true) (g : Nat) (t : Tok Unit)
    (ts : List (Tok Unit)) :
    Emits w s (placeGap w s g (nextWord (t :: ts))) (.gap (plain (List.replicate g ' ')) :: t :: ts) (t :: ts) := by
  have hg : scols (plain (List.replicate g ' ')) = g := by simp
  obtain ⟨u, hu⟩ : ∃ u, u = placeGap w s g (nextWord (t :: ts)) := ⟨_, rfl⟩
  rw [← hu]
  by_cases h : s.col + g + nextWord (t :: ts) ≤ w
  · have e : u = (List.replicate g ' ').foldl (fun s c => s.put c 1) { s with gap := 0 } := by
      rw [hu]; simp only [placeGap, ite_eq_left h]
    have f := foldl_spaces g { s with gap := 0 } hk
    rw [← e] at f
    simp only [view, View.mk.injEq] at f
    obtain ⟨-, hn, hr, hrow, hcol, -⟩ := f
    refine ⟨[], ?_, ?_, ?_⟩
    · rw [hrow, hcol]; simp only [wrapT, hg, ite_eq_left h, plain_append, List.nil_append]
    · simp [hr]
    · simp [hn]
  · by_cases h2 : s.col = 0
    · have e : u = (List.replicate g ' ').foldl (fillChar w) { s with gap := 0 } := by
        rw [hu]; simp only [placeGap, ite_eq_right h, ite_eq_left h2]
      have f := foldl_fillChar w (List.replicate g ' ') { s with gap := 0 } hk
      rw [← e] at f
      simp only [view, View.mk.injEq] at f
      obtain ⟨-, hn, hr, hrow, hcol, -⟩ := f
      refine ⟨(fill w (plain s.row.toList) s.col (plain (List.replicate g ' '))).1.map (⟨·, 0⟩), ?_, ?_, ?_⟩
      · rw [hrow, hcol]; simp only [wrapT, hg, ite_eq_right h, ite_eq_left h2, plain_chars]
      · simp [hr, Function.comp_def]
      · simp [hn]
    · have e : u = ({ s with gap := 0 } : Lines).close := by
        rw [hu]; simp only [placeGap, ite_eq_right h, ite_eq_right h2]
      refine ⟨[⟨plain s.row.toList, g⟩], ?_, ?_, ?_⟩
      · rw [e]; simp only [wrapT, hg, ite_eq_right h, ite_eq_right h2]; simp [close, plain]
      · simp [e, close, hk]
      · simp [e, close]

/-- The spaces and the word a pass holds, as `toks` cuts them. -/
private def pend (s : Lines) : List (Tok Unit) :=
  (if s.gap = 0 then [] else [.gap (plain (List.replicate s.gap ' '))]) ++ [.word (plain s.word.toList)]

private theorem flush_emits (w : Nat) (s : Lines) (hk : s.keep = true) (hwc : s.wc = cols s.word.toList)
    (hne : s.word.isEmpty = false) (ts : List (Tok Unit)) :
    Emits w s (flush w s) (pend s ++ ts) ts ∧ (flush w s).keep = true ∧ (flush w s).gap = 0 ∧
      (flush w s).word = #[] ∧ (flush w s).wc = 0 := by
  have hnw : s.wc = nextWord (.word (plain s.word.toList) :: ts) := by simp [nextWord, hwc]
  by_cases hg : s.gap = 0
  · have e : flush w s = placeWord w s := by simp [flush, hne, hg]
    have sm := placeWord_same w s
    rw [e]
    refine ⟨?_, ?_⟩
    · have := placeWord_emits w s hk hwc ts
      simpa [pend, hg] using this
    · simp [Same] at sm; simp [sm, hk, hg]
  · have e : flush w s = placeWord w (placeGap w s s.gap s.wc) := by
      have hp : s.gap > 0 := by omega
      simp only [flush, hne, hp, ite_true, Bool.false_eq_true, ite_false]
    have sm := placeGap_same w s s.gap s.wc
    have sm2 := placeWord_same w (placeGap w s s.gap s.wc)
    simp only [Same] at sm sm2
    rw [e]
    have a := placeGap_emits w s hk s.gap (.word (plain s.word.toList)) ts
    rw [← hnw] at a
    have b := placeWord_emits w (placeGap w s s.gap s.wc) (by rw [sm.1]; exact hk)
      (by rw [sm.2.2.2, sm.2.2.1]; exact hwc) ts
    rw [sm.2.2.1] at b
    refine ⟨?_, ?_⟩
    · have := a.trans b
      simpa [pend, hg] using this
    · simp [sm2, sm, hk]

private theorem toks_pend (s : Lines) (hne : s.word.isEmpty = false) (hsp : ∀ c ∈ s.word.toList, c ≠ ' ')
    (rest : List Char) (hr : ∀ c ∈ rest.head?, c = ' ') :
    toks (plain (List.replicate s.gap ' ' ++ s.word.toList ++ rest)) = pend s ++ toks (plain rest) := by
  have hw : plain s.word.toList ≠ [] := by
    simp [plain]; intro h; simp [Array.isEmpty, h] at hne
  have hword : toks (plain (s.word.toList ++ rest)) = .word (plain s.word.toList) :: toks (plain rest) := by
    rw [plain_append]
    apply toks_word _ _ hw
    · intro c hc; simp [plain] at hc; obtain ⟨a, ha, rfl⟩ := hc; exact hsp a (by simpa using ha)
    · intro c hc; cases rest with
      | nil => simp at hc
      | cons d r => simp [plain] at hc; subst hc; exact hr d (by simp)
  rw [List.append_assoc]
  by_cases hg : s.gap = 0
  · rw [hg, List.replicate_zero, List.nil_append, hword]; simp [pend, hg]
  · rw [plain_append, toks_gap _ _ (by simp [plain]; omega), hword]
    · simp [pend, hg]
    · intro c hc; simp [plain] at hc; exact hc.2.symm ▸ rfl
    · intro c hc
      cases h : s.word.toList with
      | nil => exact absurd (by simp [h]) hw
      | cons d r =>
        rw [h] at hc; simp [plain] at hc; subst hc; exact hsp d (by simp [h])

private theorem finish_ends (w : Nat) (s : Lines) (hk : s.keep = true) (hwc : s.wc = cols s.word.toList)
    (hsp : ∀ c ∈ s.word.toList, c ≠ ' ') :
    Ends w s (finish w s) (toks (plain (List.replicate s.gap ' ' ++ s.word.toList))) := by
  by_cases hne : s.word.isEmpty = true
  · have hw : s.word.toList = [] := by simpa [Array.isEmpty] using hne
    rw [hw, List.append_nil]
    by_cases hg : s.gap = 0
    · have ht : toks (plain (List.replicate s.gap ' ')) = [] := by simp [hg, toks]
      rw [ht]
      have e : (finish w s).rows = s.rows.push s.row.toList ∧ (finish w s).n = s.n + 1 := by
        simp only [finish, hne, ite_true]; split <;> simp [hg, close, hk]
      simp [Ends, wrapT, e]
    · have ht : toks (plain (List.replicate s.gap ' ')) = [.gap (plain (List.replicate s.gap ' '))] := by
        have := toks_gap (plain (List.replicate s.gap ' ')) [] (by simp [plain]; omega)
          (by intro c hc; simp [plain] at hc; exact hc.2.symm ▸ rfl) (by simp)
        simpa [toks] using this
      rw [ht]
      by_cases h : s.col + s.gap ≤ w
      · obtain ⟨u, hu⟩ : ∃ u, u = (List.replicate s.gap ' ').foldl (fun (t : Lines) c => t.put c 1)
            { s with gap := 0 } := ⟨_, rfl⟩
        have f := foldl_spaces s.gap { s with gap := 0 } hk
        rw [← hu] at f
        simp only [view, View.mk.injEq] at f
        obtain ⟨hk2, hn, hr, hrow, -⟩ := f
        have e : finish w s = u.close := by rw [hu]; simp [finish, hne, h]
        rw [e]
        simp [Ends, wrapT, h, close, hk2, hk, hn, hr, hrow]
      · have e : finish w s = s.close := by simp [finish, hne, h]
        rw [e]
        simp [Ends, wrapT, h, close, hk]
  · have hne' : s.word.isEmpty = false := by simpa using hne
    have e : finish w s = (flush w s).close := by simp [finish, hne]
    obtain ⟨a, hk', -⟩ := flush_emits w s hk hwc hne' []
    have ht := toks_pend s hne' hsp [] (by simp)
    simp only [List.append_nil, plain_nil, toks] at ht a
    rw [e, ht]
    exact a.ends (close_ends w _ hk')

private theorem run_ends (w : Nat) : ∀ (q : List Char) (s : Lines), s.keep = true → s.wc = cols s.word.toList →
    (∀ c ∈ s.word.toList, c ≠ ' ') →
    Ends w s (finish w (q.foldl (step w) s)) (toks (plain (List.replicate s.gap ' ' ++ s.word.toList ++ q))) := by
  intro q
  induction q with
  | nil => intro s hk hwc hsp; simpa using finish_ends w s hk hwc hsp
  | cons c q ih =>
    intro s hk hwc hsp
    simp only [List.foldl_cons]
    by_cases hc : c = ' '
    · subst hc
      by_cases hne : s.word.isEmpty = true
      · have hw : s.word.toList = [] := by simpa [Array.isEmpty] using hne
        have e : step w s ' ' = { s with gap := s.gap + 1 } := by simp [step, flush, hne]
        rw [e, show List.replicate s.gap ' ' ++ s.word.toList ++ ' ' :: q =
          List.replicate (s.gap + 1) ' ' ++ ({ s with gap := s.gap + 1 } : Lines).word.toList ++ q by
            simp [hw, List.replicate_succ']]
        exact ih _ hk hwc hsp
      · have hne' : s.word.isEmpty = false := by simpa using hne
        obtain ⟨a, hk', hg', hw', hwc'⟩ := flush_emits w s hk hwc hne' (toks (plain (' ' :: q)))
        have e : step w s ' ' = { flush w s with gap := (flush w s).gap + 1 } := by simp [step]
        rw [e, toks_pend s hne' hsp _ (by simp)]
        have := ih { flush w s with gap := (flush w s).gap + 1 } hk' (by simp [hwc', hw'])
          (by simp [hw'])
        rw [show List.replicate ({ flush w s with gap := (flush w s).gap + 1 } : Lines).gap ' ' ++
            ({ flush w s with gap := (flush w s).gap + 1 } : Lines).word.toList ++ q = ' ' :: q by
              simp [hg', hw']] at this
        exact a.ends this
    · have e : step w s c = { s with word := s.word.push c, wc := s.wc + charWidth c } := by simp [step, hc]
      rw [e, show List.replicate s.gap ' ' ++ s.word.toList ++ c :: q =
        List.replicate s.gap ' ' ++ (s.word.push c).toList ++ q by simp]
      exact ih _ hk (by simp [hwc])
        (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hsp x (by simpa using hx); exact hc)

/-- The pass `count` runs: the same, with no row kept. -/
private def erase (s : Lines) : Lines := { s with keep := false, rows := #[], row := #[] }

private theorem erase_put (s : Lines) (c : Char) (cw : Nat) : erase (s.put c cw) = (erase s).put c cw := by
  simp [erase, put]

private theorem erase_close (s : Lines) : erase s.close = (erase s).close := by
  simp [erase, close]

private theorem erase_fillChar (w : Nat) (s : Lines) (c : Char) : erase (fillChar w s c) = fillChar w (erase s) c := by
  have : (erase s).col = s.col := rfl
  simp only [fillChar, this]
  split <;> simp [erase_put, erase_close]

private theorem foldl_erase {β : Type} (f : Lines → β → Lines) (h : ∀ s c, erase (f s c) = f (erase s) c)
    (l : List β) : ∀ s, erase (l.foldl f s) = l.foldl f (erase s) := by
  induction l with
  | nil => intro s; rfl
  | cons c cs ih => intro s; simp only [List.foldl_cons]; rw [ih, h]

private theorem foldl_put_erase (l : List Char) (s : Lines) :
    erase (l.foldl (fun s c => s.put c (charWidth c)) s) = l.foldl (fun s c => s.put c (charWidth c)) (erase s) :=
  foldl_erase _ (fun s c => erase_put s c (charWidth c)) l s

private theorem foldl_space_erase (l : List Char) (s : Lines) :
    erase (l.foldl (fun s c => s.put c 1) s) = l.foldl (fun s c => s.put c 1) (erase s) :=
  foldl_erase _ (fun s c => erase_put s c _) l s

private theorem erase_placeWord (w : Nat) (s : Lines) : erase (placeWord w s) = placeWord w (erase s) := by
  have hc : (erase s).col = s.col := rfl
  have hw : (erase s).word = s.word := rfl
  have hwc : (erase s).wc = s.wc := rfl
  simp only [placeWord, hc, hw, hwc, ← Array.foldl_toList]
  split
  · rw [foldl_put_erase]; rfl
  · split
    · rw [foldl_put_erase, erase_close]; rfl
    · rw [foldl_erase _ (erase_fillChar w)]; rfl

private theorem erase_placeGap (w : Nat) (s : Lines) (g nw : Nat) :
    erase (placeGap w s g nw) = placeGap w (erase s) g nw := by
  have hc : (erase s).col = s.col := rfl
  simp only [placeGap, hc]
  split
  · rw [foldl_space_erase]; rfl
  · split
    · rw [foldl_erase _ (erase_fillChar w)]; rfl
    · rw [erase_close]; rfl

private theorem erase_flush (w : Nat) (s : Lines) : erase (flush w s) = flush w (erase s) := by
  have hw : (erase s).word = s.word := rfl
  have hg : (erase s).gap = s.gap := rfl
  have hwc : (erase s).wc = s.wc := rfl
  simp only [flush, hw, hg, hwc]
  split
  · rfl
  · split
    · rw [erase_placeWord, erase_placeGap]
    · rw [erase_placeWord]

private theorem erase_step (w : Nat) (s : Lines) (c : Char) : erase (step w s c) = step w (erase s) c := by
  simp only [step]
  split
  · have := erase_flush w s
    simp only [erase] at this ⊢
    rw [← this]
  · rfl

private theorem erase_finish (w : Nat) (s : Lines) : erase (finish w s) = finish w (erase s) := by
  have hw : (erase s).word = s.word := rfl
  have hg : (erase s).gap = s.gap := rfl
  have hc : (erase s).col = s.col := rfl
  simp only [finish, hw, hg, hc]
  split
  · split
    · rw [erase_close, foldl_space_erase]; rfl
    · rw [erase_close]
  · rw [erase_close, erase_flush]

end Lines

/-- `rows` makes the rows `wrap` makes, each the characters of its body. -/
theorem rows_wrap (w : Nat) (text : String) :
    (rows w text).toList = (wrap w (text.toList.map (·, ()))).map (chars ·.body) := by
  have := Lines.run_ends w text.toList { keep := true } rfl rfl (by simp)
  obtain ⟨h, -⟩ := this
  simp only [rows, String.foldl_eq_foldl_toList, h, wrap]
  simp [plain]

/-- `count` counts the rows `wrap` makes. -/
theorem count_wrap (w : Nat) (text : String) : count w text = (wrap w (text.toList.map (·, ()))).length := by
  have := Lines.run_ends w text.toList { keep := true } rfl rfl (by simp)
  obtain ⟨-, h⟩ := this
  have e : count w text = (Lines.finish w (text.toList.foldl (Lines.step w) { keep := true })).n := by
    have := Lines.erase_finish w (text.toList.foldl (Lines.step w) { keep := true })
    rw [Lines.foldl_erase _ (Lines.erase_step w)] at this
    simp only [count, String.foldl_eq_foldl_toList]
    exact (congrArg Lines.n this).symm
  rw [e, h]
  simp [wrap, plain]

/-- `count` counts the rows `rows` makes. -/
theorem count_rows (w : Nat) (text : String) : count w text = (rows w text).size := by
  rw [count_wrap, ← Array.length_toList, rows_wrap, List.length_map]

end Tui.Words
