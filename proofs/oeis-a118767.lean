import OMAStatements.S_oeis_a118767

/-!
The decimal edit-distance permutation fixes 100000207. The certificate checks
eight complete decimal widths by reusing greedy traversals of equal suffix
blocks. A partial ninth-width block covers the final 207 edits. In every step
the new value is certified as the least unused neighbor.
-/

namespace A118767Cert

/-- A finite run in which each new state is the least eligible unused neighbor. -/
inductive Trace {α : Type} [LE α] (adj : α → α → Prop) :
    Set α → α → Set α → α → ℕ → Prop where
  | refl (s : Set α) (x : α) : Trace adj s x s x 0
  | step {s : Set α} {x y : α}
      (h : IsLeast {z | z ∉ s ∧ adj x z} y) : Trace adj s x (insert y s) y 1
  | trans {s t u : Set α} {x y z : α} {m n : ℕ}
      (left : Trace adj s x t y m) (right : Trace adj t y u z n) :
      Trace adj s x u z (m + n)

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

/-- Two words agree everywhere except for one replaced digit. -/
def HammingOne (xs ys : List ℕ) : Prop :=
  ∃ pre suffix : List ℕ, ∃ a b : ℕ,
    a ≠ b ∧ xs = pre ++ a :: suffix ∧ ys = pre ++ b :: suffix

@[simp] theorem hammingOne_nil_left (xs : List ℕ) : ¬ HammingOne [] xs := by
  rintro ⟨pre, suff, a, b, hab, hh, _⟩
  have := congrArg List.length hh
  simp at this

@[simp] theorem hammingOne_nil_right (xs : List ℕ) : ¬ HammingOne xs [] := by
  rintro ⟨pre, suff, a, b, hab, _, hh⟩
  have := congrArg List.length hh
  simp at this

theorem hammingOne_cons {a b : ℕ} {xs ys : List ℕ} :
    HammingOne (a :: xs) (b :: ys) ↔ (a = b ∧ HammingOne xs ys) ∨ (a ≠ b ∧ xs = ys) := by
  constructor
  · rintro ⟨pre, suff, c, d, hcd, hx, hy⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hx hy
      exact Or.inr ⟨by simpa only [hx.1, hy.1] using hcd, hx.2.trans hy.2.symm⟩
    | cons e pre =>
      simp only [List.cons_append, List.cons.injEq] at hx hy
      exact Or.inl ⟨hx.1.trans hy.1.symm, pre, suff, c, d, hcd, hx.2, hy.2⟩
  · rintro (⟨rfl, pre, suff, c, d, hcd, rfl, rfl⟩ | ⟨hab, rfl⟩)
    · exact ⟨a :: pre, suff, c, d, hcd, rfl, rfl⟩
    · exact ⟨[], xs, a, b, hab, rfl, rfl⟩

theorem oneEdit_iff_hammingOne_of_length_eq {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    OneEdit xs ys ↔ HammingOne xs ys := by
  constructor
  · rintro ⟨pre, suff, d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, hde, rfl, rfl⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨pre, suff, d, e, hde, rfl, rfl⟩
  · rintro ⟨pre, suff, d, e, hde, rfl, rfl⟩
    exact ⟨pre, suff, d, Or.inr (Or.inr ⟨e, hde, rfl, rfl⟩)⟩

theorem oneEdit_prepend (d : ℕ) (xs : List ℕ) : OneEdit xs (d :: xs) :=
  ⟨[], xs, d, Or.inl ⟨rfl, rfl⟩⟩

theorem oneEdit_length_le {xs ys : List ℕ} (h : OneEdit xs ys) : ys.length ≤ xs.length + 1 := by
  rcases h with ⟨pre, suff, d, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, hde, rfl, rfl⟩⟩ <;> simp <;> omega

/-- Interpret a word with most significant digit first; leading zeros are permitted. -/
def decimalValue (xs : List ℕ) : ℕ := Nat.ofDigits 10 xs.reverse

@[simp] theorem decimalValue_nil : decimalValue [] = 0 := rfl

@[simp] theorem decimalValue_cons (d : ℕ) (xs : List ℕ) :
    decimalValue (d :: xs) = d * 10 ^ xs.length + decimalValue xs := by
  simp [decimalValue, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

@[simp] theorem decimalValue_digits (n : ℕ) : decimalValue (decimalDigits n) = n := by
  by_cases h : n = 0
  · simp [h, decimalDigits]
  · simp [decimalDigits, h, decimalValue, Nat.ofDigits_digits]

/-- Legitimate digits in a possibly zero-padded word. -/
def ValidDigits (xs : List ℕ) : Prop := ∀ d ∈ xs, d < 10

theorem digits_valid (n : ℕ) : ValidDigits (decimalDigits n) := by
  intro d hd
  by_cases h : n = 0
  · simp [decimalDigits, h] at hd; omega
  · simp [decimalDigits, h] at hd
    exact Nat.digits_lt_base (by decide : 1 < 10) hd

theorem decimalDigits_value {a : ℕ} {xs : List ℕ} (hp : 0 < a) (hv : ValidDigits (a :: xs)) :
    decimalDigits (decimalValue (a :: xs)) = a :: xs := by
  have hn : decimalValue (a :: xs) ≠ 0 := by rw [decimalValue_cons]; positivity
  rw [decimalDigits, if_neg hn, decimalValue, Nat.digits_ofDigits 10 (by decide)]
  · simp
  · intro d hd; exact hv d (List.mem_reverse.mp hd)
  · intro h; simpa using hp.ne'

theorem decimalValue_lt_pow {xs : List ℕ} (hv : ValidDigits xs) : decimalValue xs < 10 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := hv a (List.mem_cons_self ..)
    have hx := ih (fun d hd => hv d (List.mem_cons_of_mem _ hd))
    rw [decimalValue_cons, List.length_cons, pow_succ]
    have h := Nat.mul_le_mul_right (10 ^ xs.length) (show a + 1 ≤ 10 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega


/-- Lexicographic order of equal-length valid words agrees with numerical order. -/
theorem decimalValue_lt_of_lt {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hx : ValidDigits xs) (hy : ValidDigits ys) (h : xs < ys) : decimalValue xs < decimalValue ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxs : ValidDigits xs := fun d hd => hx d (List.mem_cons_of_mem _ hd)
      have hys : ValidDigits ys := fun d hd => hy d (List.mem_cons_of_mem _ hd)
      rw [decimalValue_cons, decimalValue_cons, hlen]
      change List.Lex (· < ·) (a :: xs) (b :: ys) at h
      cases h with
      | cons h => exact Nat.add_lt_add_left (ih hlen hxs hys h) _
      | rel hab =>
        have bound := decimalValue_lt_pow hxs
        rw [hlen] at bound
        have hh := Nat.mul_le_mul_right (10 ^ ys.length) (show a + 1 ≤ b by omega)
        rw [Nat.add_mul, Nat.one_mul] at hh
        omega

theorem decimalValue_le_iff {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hx : ValidDigits xs) (hy : ValidDigits ys) : decimalValue xs ≤ decimalValue ys ↔ xs ≤ ys := by
  constructor
  · contrapose!; exact decimalValue_lt_of_lt hlen.symm hy hx
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (decimalValue_lt_of_lt hlen hx hy h).le
    · exact le_rfl

theorem decimalDigits_length_le_iff {n k : ℕ} (hk : 0 < k) :
    (decimalDigits n).length ≤ k ↔ n < 10 ^ k := by
  by_cases h : n = 0
  · simp [h, decimalDigits]; omega
  · simpa [decimalDigits, h] using Nat.digits_length_le_iff (b := 10) (by decide) n (k := k)

/-- Among one-digit insertions into an existing word beginning with at least 2,
prepending 1 gives the lexicographically least canonical word of the larger length. -/
theorem prepend_one_le_of_edit {a b : ℕ} {xs ys : List ℕ} (ha : 2 ≤ a) (hb : 0 < b)
    (hlen : (b :: ys).length = (a :: xs).length + 1)
    (he : OneEdit (a :: xs) (b :: ys)) : (1 :: a :: xs) ≤ (b :: ys) := by
  rcases he with ⟨pre, suff, d, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, hde, h1, h2⟩⟩
  · cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1 h2
      have ht : ys = a :: xs := h2.2.trans h1.symm
      rw [ht]
      by_cases h : b = 1
      · simp [h]
      · exact le_of_lt (List.Lex.rel (show 1 < b by omega))
    | cons c pre =>
      simp only [List.cons_append, List.cons.injEq] at h1 h2
      exact le_of_lt (List.Lex.rel (show 1 < b by omega))
  · rw [h1, h2] at hlen; simp at hlen; omega
  · rw [h1, h2] at hlen; simp at hlen

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

def numberEdit (n k : ℕ) : Prop := OneEdit (decimalDigits n) (decimalDigits k)

def numSeen (d : ℕ) (s : Set (List ℕ)) : Set ℕ :=
  {n | (decimalDigits n).length < d ∨ ((decimalDigits n).length = d ∧ decimalDigits n ∈ s)}

def CanonicalAt (d : ℕ) (w : List ℕ) : Prop :=
  w.length = d ∧ decimalDigits (decimalValue w) = w

theorem canonical_valid {d : ℕ} {w : List ℕ} (hw : CanonicalAt d w) : ValidDigits w :=
  hw.2 ▸ digits_valid (decimalValue w)

theorem canonical_of_word {d : ℕ} (hd : 0 < d) {w : List ℕ} (hl : w.length = d)
    (hv : ValidDigits w) (hhead : d = 1 ∨ 0 < w.headD 0) : CanonicalAt d w := by
  refine ⟨hl, ?_⟩
  cases w with
  | nil => simp at hl; omega
  | cons a xs =>
    by_cases ha : a = 0
    · subst a
      simp at hhead
      rcases hhead with rfl
      have hxs : xs = [] := by simpa using hl
      subst xs; decide
    · exact decimalDigits_value (by omega) hv

theorem decimalDigits_nonempty (n : ℕ) : decimalDigits n ≠ [] := by
  by_cases h : n = 0
  · simp [h, decimalDigits]
  · simpa [decimalDigits, h] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr h

theorem decimalDigits_head_pos {n : ℕ} (hn : n ≠ 0) {a : ℕ} {xs : List ℕ}
    (h : decimalDigits n = a :: xs) : 0 < a := by
  have he : (Nat.digits 10 n).reverse = a :: xs := by simpa [decimalDigits, hn] using h
  have hne := Nat.getLast_digit_ne_zero 10 hn
  rw [List.getLast_eq_head_reverse] at hne
  simpa [he] using Nat.pos_of_ne_zero hne

@[simp] theorem numSeen_univ {d : ℕ} (hd : 0 < d) : numSeen d Set.univ = {n | n < 10 ^ d} := by
  ext n
  simp only [numSeen, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  rw [← decimalDigits_length_le_iff hd]; omega

theorem numSeen_insert {d : ℕ} (s : Set (List ℕ)) {y : List ℕ} (hy : CanonicalAt d y) :
    numSeen d (insert y s) = insert (decimalValue y) (numSeen d s) := by
  ext n
  simp only [numSeen, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (h | ⟨hn, eq | hold⟩)
    · exact Or.inr (Or.inl h)
    · left; simp only [← eq, decimalValue_digits]
    · exact Or.inr (Or.inr ⟨hn, hold⟩)
  · rintro (rfl | hold)
    · exact Or.inr ⟨(congrArg List.length hy.2).trans hy.1, Or.inl hy.2⟩
    · tauto

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

/-- Lift the minimum in one fixed-width word step to the minimum in the complete set of
natural numbers. Shorter words were visited previously; longer words are larger. -/
theorem liftMinimum {d : ℕ} (hd : 0 < d) {s : Set (List ℕ)} {x y : List ℕ}
    (hx : CanonicalAt d x) (hy : CanonicalAt d y)
    (h : IsLeast {z | z ∉ s ∧ HammingOne x z} y) :
    IsLeast {n | n ∉ numSeen d s ∧ numberEdit (decimalValue x) n} (decimalValue y) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [numSeen, hy.2, hy.1] using h.1.1
  · unfold numberEdit
    rw [hx.2, hy.2]
    exact (oneEdit_iff_hammingOne_of_length_eq (hx.1.trans hy.1.symm)).mpr h.1.2
  · intro n hn
    obtain ⟨hnseen, hnedit⟩ := hn
    change OneEdit (decimalDigits (decimalValue x)) (decimalDigits n) at hnedit
    rw [hx.2] at hnedit
    by_cases heq : (decimalDigits n).length = d
    · have hout : decimalDigits n ∉ s := fun hh => hnseen (Or.inr ⟨heq, hh⟩)
      have ham := (oneEdit_iff_hammingOne_of_length_eq (hx.1.trans heq.symm)).mp hnedit
      have hle := (decimalValue_le_iff (hy.1.trans heq.symm) (canonical_valid hy) (digits_valid n)).mpr
        (h.2 ⟨hout, ham⟩)
      simpa only [decimalValue_digits] using hle
    · have hlen : d < (decimalDigits n).length := by
        by_contra! hh
        exact hnseen (Or.inl (by omega))
      have hn : 10 ^ d ≤ n := by
        by_contra! hh; have := (decimalDigits_length_le_iff hd).mpr hh; omega
      have bound := decimalValue_lt_pow (canonical_valid hy)
      rw [hy.1] at bound
      omega

/-- Word steps preserve the width and validity of the current word. -/
theorem liftTrace_aux {d : ℕ} (hd : 0 < d) {s t : Set (List ℕ)} {x y : List ℕ} {steps : ℕ}
    (h : Trace HammingOne s x t y steps) (hx : CanonicalAt d x)
    (hs : ∀ z ∉ s, CanonicalAt d z) :
    Trace numberEdit (numSeen d s) (decimalValue x) (numSeen d t) (decimalValue y) steps ∧
    CanonicalAt d y ∧ ∀ z ∉ t, CanonicalAt d z := by
  induction h with
  | refl => exact ⟨.refl _ _, hx, hs⟩
  | @step s x y hm =>
    have hy := hs y hm.1.1
    rw [numSeen_insert s hy]
    exact ⟨.step (liftMinimum hd hx hy hm), hy,
      fun z hz => hs z (fun hzs => hz (Set.mem_insert_of_mem _ hzs))⟩
  | trans left right ihl ihr =>
    obtain ⟨hl, hm, hseen⟩ := ihl hx hs
    obtain ⟨hr, hy, hyseen⟩ := ihr hm hseen
    exact ⟨hl.trans hr, hy, hyseen⟩

theorem liftTrace {d : ℕ} (hd : 0 < d) {s t : Set (List ℕ)} {x y : List ℕ} {steps : ℕ}
    (h : Trace HammingOne s x t y steps) (hx : CanonicalAt d x)
    (hs : ∀ z ∉ s, CanonicalAt d z) :
    Trace numberEdit (numSeen d s) (decimalValue x) (numSeen d t) (decimalValue y) steps :=
  (liftTrace_aux hd h hx hs).1

/-- When all words of a given width have been used, the next value is obtained by prepending
1 to the final word if its leading digit is at least 2. -/
theorem boundaryTrace {d a : ℕ} {xs : List ℕ} (ha : 2 ≤ a) (hx : CanonicalAt d (a :: xs)) :
    Trace numberEdit (Set.Iio (10 ^ d)) (decimalValue (a :: xs))
      (insert (decimalValue (1 :: a :: xs)) (Set.Iio (10 ^ d)))
      (decimalValue (1 :: a :: xs)) 1 := by
  have hd : 0 < d := by rw [← hx.1]; simp
  have hv := canonical_valid hx
  have hv' : ValidDigits (1 :: a :: xs) := by
    intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · decide
    · exact hv _ hj
  have hnew := decimalDigits_value (a := 1) (by decide) hv'
  apply Trace.step
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ¬ decimalValue (1 :: a :: xs) < 10 ^ d
    rw [← decimalDigits_length_le_iff hd, hnew, List.length_cons, hx.1]; omega
  · change OneEdit (decimalDigits (decimalValue (a :: xs))) (decimalDigits (decimalValue (1 :: a :: xs)))
    rw [hx.2, hnew]
    exact oneEdit_prepend 1 _
  · intro n hn
    obtain ⟨hout, hedit⟩ := hn
    change ¬ n < 10 ^ d at hout
    change OneEdit (decimalDigits (decimalValue (a :: xs))) (decimalDigits n) at hedit
    rw [hx.2] at hedit
    have hl : (decimalDigits n).length = d + 1 := by
      have hupper := oneEdit_length_le hedit
      rw [hx.1] at hupper
      rw [← decimalDigits_length_le_iff hd] at hout
      omega
    have nn : n ≠ 0 := by
      have hpow : 0 < 10 ^ d := by positivity
      omega
    have vv := digits_valid n
    obtain ⟨b, ys, hh⟩ := List.exists_cons_of_ne_nil (decimalDigits_nonempty n)
    have bpos := decimalDigits_head_pos nn hh
    have hlen : (b :: ys).length = (a :: xs).length + 1 := by rw [← hh, hl, hx.1]
    rw [hh] at hedit vv
    have hlex := prepend_one_le_of_edit ha bpos hlen hedit
    have hval := (decimalValue_le_iff (xs := 1 :: a :: xs) (ys := b :: ys) hlen.symm hv' vv).mpr hlex
    simpa only [← hh, decimalValue_digits] using hval

end A118767Cert

namespace A118767Cert

abbrev Word := List ℕ

def wordValid (n : ℕ) (w : Word) : Prop := w.length = n ∧ ∀ a ∈ w, a < 10

instance wordValidDec (n : ℕ) (w : Word) : Decidable (wordValid n w) := by
  unfold wordValid; infer_instance

def sparse (d : ℕ) (holes : List Word) : Set Word :=
  {w | ¬ wordValid d w ∨ w ∈ holes}

def starts (d lo : ℕ) (holes : List Word) : Set Word :=
  {w | w.headD 0 < lo ∨ w ∈ sparse d holes}

abbrev Fibers := List (Option (List Word))

def leaf (d : ℕ) : Option (List Word) → Set Word
  | none => Set.univ
  | some holes => sparse d holes

def table (d : ℕ) (f : Fibers) : Set Word
  | [] => True
  | i :: w => w ∈ leaf d (f[i]?.join)

def frame (i : ℕ) (out s : Set Word) : Set Word
  | [] => True
  | j :: w => if i = j then w ∈ s else j :: w ∈ out

@[simp] theorem frame_nil (i : ℕ) (out s : Set Word) : [] ∈ frame i out s := trivial
@[simp] theorem frame_cons (i j : ℕ) (out s : Set Word) (w : Word) :
    j::w ∈ frame i out s ↔ if i=j then w ∈ s else j::w ∈ out := Iff.rfl
@[simp] theorem table_nil (d : ℕ) (f : Fibers) : [] ∈ table d f := trivial
@[simp] theorem table_cons (d j : ℕ) (f : Fibers) (w : Word) :
    j::w ∈ table d f ↔ w ∈ leaf d f[j]?.join := Iff.rfl
@[simp] theorem sparse_mem (d : ℕ) (holes : List Word) (w : Word) :
    w ∈ sparse d holes ↔ ¬wordValid d w ∨ w ∈ holes := Iff.rfl
@[simp] theorem leaf_some (d : ℕ) (l : List Word) : leaf d (some l) = sparse d l := rfl
@[simp] theorem leaf_none (d : ℕ) : leaf d none = Set.univ := rfl

theorem frame_insert (i : ℕ) (out s : Set Word) (y : Word) :
    frame i out (insert y s) = insert (i :: y) (frame i out s) := by
  ext w
  cases w with
  | nil => simp [frame]
  | cons j w =>
    by_cases h : i = j
    · subst j; simp [frame]
    · simp [frame, h, Ne.symm h]

theorem liftRun {i : ℕ} {out s t : Set Word} {x y : Word} {n : ℕ}
    (full : ∀ j < i, ∀ w, j :: w ∈ out) (h : Trace HammingOne s x t y n) :
    Trace HammingOne (frame i out s) (i::x) (frame i out t) (i::y) n := by
  induction h with
  | refl => exact .refl _ _
  | step h =>
    rw [frame_insert]
    apply Trace.step
    refine ⟨⟨?_, hammingOne_cons.mpr (.inl ⟨rfl,h.1.2⟩)⟩, ?_⟩
    · simpa [frame] using h.1.1
    · intro w hw
      cases w with
      | nil => exact (hammingOne_nil_right _ hw.2).elim
      | cons j v =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact le_of_lt (List.Lex.rel hij)
        · apply List.cons_le_cons
          apply h.2
          refine ⟨?_, ?_⟩
          · simpa [frame] using hw.1
          · simpa using hammingOne_cons.mp hw.2
        · exact (hw.1 (by simpa [frame, hji.ne'] using full _ hji v)).elim
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def substitutions : Word → List Word
  | [] => []
  | a :: xs => (((List.range 10).filter (· ≠ a)).map (· :: xs)) ++
      (substitutions xs).map (a :: ·)

theorem memSubs {x y : Word} (hy : ∀ a ∈ y, a < 10) :
    y ∈ substitutions x ↔ HammingOne x y := by
  induction x generalizing y with
  | nil => simp [substitutions]
  | cons a xs ih =>
    cases y with
    | nil => simp [substitutions]
    | cons b ys =>
      have hb : b < 10 := hy b (by simp)
      have htail : ∀ j ∈ ys, j < 10 := fun j hj => hy j (by simp [hj])
      simp only [substitutions, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq, ne_eq, List.cons.injEq, hammingOne_cons]
      constructor
      · rintro (⟨c, ⟨_, hca⟩, rfl, rfl⟩ | ⟨w, hw, rfl,rfl⟩)
        · exact .inr ⟨Ne.symm hca,rfl⟩
        · exact .inl ⟨rfl,(ih htail).mp hw⟩
      · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
        · exact .inr ⟨ys,(ih htail).mpr h,rfl,rfl⟩
        · exact .inl ⟨b,⟨hb, Ne.symm h⟩,rfl,rfl⟩

end A118767Cert

namespace A118767Cert

instance tableDec (d : ℕ) (f : Fibers) (x : Word) : Decidable (x ∈ table d f) := by
  cases x with
  | nil => exact isTrue trivial
  | cons i w =>
    change Decidable (w ∈ leaf d _)
    cases f[i]?.join with
    | none => exact isTrue trivial
    | some h => change Decidable (¬ wordValid d w ∨ w ∈ h); infer_instance

theorem valid_of_unused {d : ℕ} {f : Fibers} (hlen : f.length ≤ 10) {w : Word}
    (h : w ∉ table d f) : wordValid (d+1) w := by
  cases w with
  | nil => exact (h trivial).elim
  | cons j v =>
    change v ∉ leaf d (f[j]?.join) at h
    cases hget : f[j]? with
    | none => simp [hget, leaf] at h
    | some inner =>
      have hj : j < f.length := by
        by_contra! hbad
        simp [List.getElem?_eq_none hbad] at hget
      cases inner with
      | none => simp [hget, leaf] at h
      | some l =>
        have hv : wordValid d v := by
          by_contra hn
          apply h
          simp [hget, leaf, sparse, hn]
        exact ⟨by simpa using hv.1, by simpa using And.intro (by omega : j<10) hv.2⟩

theorem single {d : ℕ} {f : Fibers} {x y : Word} (hlen : f.length ≤ 10)
    (hvalid : wordValid (d+1) y) (hy : y ∈ substitutions x) (hun : y ∉ table d f)
    (hmin : ∀ z ∈ substitutions x, z ∈ table d f ∨ y ≤ z) :
    Trace HammingOne (table d f) x (insert y (table d f)) y 1 := by
  apply Trace.step
  refine ⟨⟨hun,(memSubs hvalid.2).mp hy⟩,?_⟩
  intro z hz
  exact (hmin z ((memSubs (valid_of_unused hlen hz.1).2).mpr hz.2)).resolve_left hz.1

theorem table_update (d i : ℕ) (f : Fibers) (cell : Option (List Word)) (hi : i < f.length) :
    table d (f.set i cell) = frame i (table d f) (leaf d cell) := by
  ext w
  cases w with
  | nil => rfl
  | cons j v =>
    by_cases h : i = j
    · subst j
      simp [table,frame,List.getElem?_set_self hi]
    · simp [table,frame,List.getElem?_set_ne h,h]

theorem frame_self (d i : ℕ) (f : Fibers) :
    frame i (table d f) (leaf d f[i]?.join) = table d f := by
  ext w
  cases w with
  | nil => rfl
  | cons j v =>
    by_cases h : i = j
    · subst j; simp [frame,table]
    · simp [frame,h]

theorem sparse_insert (d : ℕ) (holes : List Word) (w : Word) :
    sparse d (w::holes) = insert w (sparse d holes) := by
  ext v; simp [sparse]; tauto

theorem singleUpdate {d i : ℕ} {f : Fibers} {x v : Word} {holes : List Word}
    (hi : i < f.length) (hget : f[i]?.join = some holes)
    (h : Trace HammingOne (table d f) x (insert (i::v) (table d f)) (i::v) 1) :
    Trace HammingOne (table d f) x (table d (f.set i (some (v::holes)))) (i::v) 1 := by
  rw [table_update d i _ _ hi]
  change Trace _ _ _ (frame i _ (sparse _ _)) _ _
  rw [sparse_insert, frame_insert]
  have hf := frame_self d i f
  rw [hget] at hf
  change frame i _ (sparse d holes) = _ at hf
  rwa [hf]

theorem fullLower (d i : ℕ) (f : Fibers) (h : ∀ j < i, f[j]?.join = none) :
    ∀ j < i, ∀ w, j::w ∈ table d f := by
  intro j hj w
  change w ∈ leaf d _
  rw [h j hj]
  trivial

theorem coverFiber {d i : ℕ} {f : Fibers} {x y : Word} {holes : List Word} {n : ℕ}
    (hi : i < f.length) (hget : f[i]?.join = some holes)
    (hlow : ∀ j < i, f[j]?.join = none)
    (h : Trace HammingOne (sparse d holes) x Set.univ y n) :
    Trace HammingOne (table d f) (i::x) (table d (f.set i none)) (i::y) n := by
  rw [table_update d i _ _ hi]
  have hf := frame_self d i f
  rw [hget] at hf
  have lifted := liftRun (fullLower d i f hlow) h
  change frame i _ (sparse d holes) = _ at hf
  rw [hf] at lifted
  exact lifted

end A118767Cert

namespace A118767Cert

def tails (i : ℕ) : List Word → List Word
  | [] => []
  | [] :: more => tails i more
  | (j::v)::more => if i=j then v :: tails i more else tails i more

theorem tails_mem (i : ℕ) (x : Word) (holes : List Word) :
    x ∈ tails i holes ↔ i::x ∈ holes := by
  induction holes with
  | nil => simp [tails]
  | cons a l ih =>
    cases a with
    | nil => simp [tails,ih]
    | cons j v =>
      by_cases h : i=j
      · subst j; simp [tails,ih]
      · simp [tails,h,ih]

def initFields (lo : ℕ) (holes : List Word) : Fibers :=
  (List.range 10).map fun i => if i < lo then none else some (tails i holes)

theorem init_eq (d lo : ℕ) (holes : List Word) :
    table d (initFields lo holes) = starts (d+1) lo holes := by
  ext w
  cases w with
  | nil =>
    change True ↔ _ ∨ ¬wordValid (d+1) [] ∨ []
      ∈ holes
    simp [wordValid]
  | cons j v =>
    change v ∈ leaf d _ ↔ (j::v).headD 0 < lo ∨ ¬wordValid (d+1) (j::v) ∨ j::v∈holes
    by_cases hj : j < 10
    · have ent : (initFields lo holes)[j]? = some (if j < lo then none else some (tails j holes)) := by
        simp [initFields, List.getElem?_eq_getElem (by simpa using hj : j < (List.range 10).length), hj]
      rw [ent]
      by_cases hlo : j < lo <;> simp [hlo, wordValid, hj, tails_mem]
    · have ent : (initFields lo holes)[j]? = none := List.getElem?_eq_none (by simpa [initFields] using Nat.le_of_not_gt hj)
      simp [ent,wordValid,hj]

theorem sparse_congr {d : ℕ} {a b : List Word} (h : a.toFinset=b.toFinset) :
    sparse d a = sparse d b := by
  ext w
  have h' : w∈a ↔ w∈b := by simpa using (show w∈a.toFinset ↔ w∈b.toFinset by rw [h])
  simp [h']

def isFullLeaf (d : ℕ) (cell : Option (List Word)) : Bool :=
  match cell with
  | none => true
  | some holes => d == 0 && holes.contains []

theorem fullTable {d : ℕ} {f : Fibers} (h : ∀ cell∈f, isFullLeaf d cell = true) :
    table d f = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  cases w with
  | nil => trivial
  | cons a v =>
    rw [table_cons]
    cases he : f[a]? with
    | none => simp
    | some c =>
      have hc := h c (List.mem_of_getElem? he)
      cases c with
      | none => simp
      | some l =>
        simp [isFullLeaf] at hc
        rcases hc with ⟨rfl, hn⟩
        by_cases hv : v=[]
        · subst v; simp [hn]
        · simp [wordValid, hv]

end A118767Cert

namespace A118767Cert

@[simp] theorem starts_zero (d : ℕ) (holes : List Word) : starts d 0 holes = sparse d holes := by
  ext w
  change (_ < 0 ∨ _) ↔ _
  simp

end A118767Cert

namespace A118767Cert

/-- Check a single substitution from the explicit fiber table. -/
theorem checkedMove {d i : ℕ} {f : Fibers} {x v : Word} (holes : List Word)
    (hi : i < f.length := by decide)
    (hget : f[i]?.join = some holes := by decide)
    (hlen : f.length ≤ 10 := by decide)
    (hvalid : wordValid (d+1) (i::v) := by decide)
    (hy : i::v ∈ substitutions x := by decide)
    (hun : i::v ∉ table d f := by decide)
    (hmin : ∀ z ∈ substitutions x, z ∈ table d f ∨ i::v ≤ z := by decide) :
    Trace HammingOne (table d f) x (table d (f.set i (some (v::holes)))) (i::v) 1 :=
  singleUpdate hi hget (single hlen hvalid hy hun hmin)

/-- Reuse a suffix certificate after comparing the initially occupied suffixes. -/
theorem checkedBlock {d i : ℕ} {f : Fibers} {x y : Word} {n : ℕ}
    {expected : List Word} (holes : List Word)
    (seg : Trace HammingOne (starts d 0 expected) x Set.univ y n)
    (hi : i < f.length := by decide)
    (hget : f[i]?.join = some holes := by decide)
    (hlow : ∀ j < i, f[j]?.join = none := by decide)
    (hperm : expected.toFinset = holes.toFinset := by decide) :
    Trace HammingOne (table d f) (i::x) (table d (f.set i none)) (i::y) n := by
  apply coverFiber hi hget hlow
  simpa only [starts_zero, sparse_congr (d := d) hperm] using seg

end A118767Cert

namespace A118767Cert

private theorem bcert0 : Trace HammingOne (starts 1 0 [[0]]) [0] Set.univ [9] 9 := by
  let f0 := initFields 0 [[0]]
  rw [← init_eq 0 0 [[0]]]
  let f1 := f0.set 1 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [0] (table 0 f1) [1] 1 :=
    checkedMove []
  let f2 := f1.set 2 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [1] (table 0 f2) [2] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [2] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert1 : Trace HammingOne (starts 1 0 [[9]]) [9] Set.univ [8] 9 := by
  let f0 := initFields 0 [[9]]
  rw [← init_eq 0 0 [[9]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  let f8 := f7.set 7 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [6] (table 0 f8) [7] 1 :=
    checkedMove []
  let f9 := f8.set 8 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [7] (table 0 f9) [8] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert2 : Trace HammingOne (starts 1 0 [[8]]) [8] Set.univ [9] 9 := by
  let f0 := initFields 0 [[8]]
  rw [← init_eq 0 0 [[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [8] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  let f8 := f7.set 7 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [6] (table 0 f8) [7] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [7] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert3 : Trace HammingOne (starts 2 1 [[1,9]]) [1,9] Set.univ [9,8] 89 := by
  let f0 := initFields 1 [[1,9]]
  rw [← init_eq 1 1 [[1,9]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 1 f0) [1,9] (table 1 f1) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f2 := f1.set 2 (some [[8]])
  have h2 : Trace HammingOne (table 1 f1) [1,8] (table 1 f2) [2,8] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 1 f2) [2,8] (table 1 f3) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f4 := f3.set 3 (some [[9]])
  have h4 : Trace HammingOne (table 1 f3) [2,9] (table 1 f4) [3,9] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 1 f4) [3,9] (table 1 f5) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f6 := f5.set 4 (some [[8]])
  have h6 : Trace HammingOne (table 1 f5) [3,8] (table 1 f6) [4,8] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 1 f6) [4,8] (table 1 f7) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f8 := f7.set 5 (some [[9]])
  have h8 : Trace HammingOne (table 1 f7) [4,9] (table 1 f8) [5,9] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 1 f8) [5,9] (table 1 f9) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f10 := f9.set 6 (some [[8]])
  have h10 : Trace HammingOne (table 1 f9) [5,8] (table 1 f10) [6,8] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 1 f10) [6,8] (table 1 f11) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f12 := f11.set 7 (some [[9]])
  have h12 : Trace HammingOne (table 1 f11) [6,9] (table 1 f12) [7,9] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 1 f12) [7,9] (table 1 f13) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f14 := f13.set 8 (some [[8]])
  have h14 : Trace HammingOne (table 1 f13) [7,8] (table 1 f14) [8,8] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 1 f14) [8,8] (table 1 f15) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f16 := f15.set 9 (some [[9]])
  have h16 : Trace HammingOne (table 1 f15) [8,9] (table 1 f16) [9,9] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 1 f16) [9,9] (table 1 f17) [9,8] 9 := by
    exact checkedBlock [[9]] bcert1
  have hfull : table 1 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert4 : Trace HammingOne (starts 1 0 [[9],[8]]) [9] Set.univ [7] 8 := by
  let f0 := initFields 0 [[9],[8]]
  rw [← init_eq 0 0 [[9],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  let f8 := f7.set 7 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [6] (table 0 f8) [7] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert5 : Trace HammingOne (starts 2 0 [[9,8]]) [9,8] Set.univ [9,7] 99 := by
  let f0 := initFields 0 [[9,8]]
  rw [← init_eq 1 0 [[9,8]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 8 := by
    exact checkedBlock [[9],[8]] bcert4
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert6 : Trace HammingOne (starts 1 0 [[7]]) [7] Set.univ [9] 9 := by
  let f0 := initFields 0 [[7]]
  rw [← init_eq 0 0 [[7]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [7] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [6] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert7 : Trace HammingOne (starts 1 0 [[9],[7]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[7]]
  rw [← init_eq 0 0 [[9],[7]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [6] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert8 : Trace HammingOne (starts 2 0 [[9,7]]) [9,7] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,7]]
  rw [← init_eq 1 0 [[9,7]]]
  let f1 := f0.set 0 (some [[7]])
  have h1 : Trace HammingOne (table 1 f0) [9,7] (table 1 f1) [0,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,7] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[7]] bcert6
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[7]] bcert7
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert9 : Trace HammingOne (starts 3 1 [[1,9,8]]) [1,9,8] Set.univ [9,9,7] 899 := by
  let f0 := initFields 1 [[1,9,8]]
  rw [← init_eq 2 1 [[1,9,8]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 2 f0) [1,9,8] (table 2 f1) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f2 := f1.set 2 (some [[9,7]])
  have h2 : Trace HammingOne (table 2 f1) [1,9,7] (table 2 f2) [2,9,7] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 2 f2) [2,9,7] (table 2 f3) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f4 := f3.set 3 (some [[9,8]])
  have h4 : Trace HammingOne (table 2 f3) [2,9,8] (table 2 f4) [3,9,8] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 2 f4) [3,9,8] (table 2 f5) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f6 := f5.set 4 (some [[9,7]])
  have h6 : Trace HammingOne (table 2 f5) [3,9,7] (table 2 f6) [4,9,7] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 2 f6) [4,9,7] (table 2 f7) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f8 := f7.set 5 (some [[9,8]])
  have h8 : Trace HammingOne (table 2 f7) [4,9,8] (table 2 f8) [5,9,8] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 2 f8) [5,9,8] (table 2 f9) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f10 := f9.set 6 (some [[9,7]])
  have h10 : Trace HammingOne (table 2 f9) [5,9,7] (table 2 f10) [6,9,7] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 2 f10) [6,9,7] (table 2 f11) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f12 := f11.set 7 (some [[9,8]])
  have h12 : Trace HammingOne (table 2 f11) [6,9,8] (table 2 f12) [7,9,8] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 2 f12) [7,9,8] (table 2 f13) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f14 := f13.set 8 (some [[9,7]])
  have h14 : Trace HammingOne (table 2 f13) [7,9,7] (table 2 f14) [8,9,7] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 2 f14) [8,9,7] (table 2 f15) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f16 := f15.set 9 (some [[9,8]])
  have h16 : Trace HammingOne (table 2 f15) [8,9,8] (table 2 f16) [9,9,8] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 2 f16) [9,9,8] (table 2 f17) [9,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  have hfull : table 2 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert10 : Trace HammingOne (starts 1 0 [[9],[7],[8]]) [9] Set.univ [6] 7 := by
  let f0 := initFields 0 [[9],[7],[8]]
  rw [← init_eq 0 0 [[9],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 6 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [6] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert11 : Trace HammingOne (starts 2 0 [[9,8],[9,7]]) [9,8] Set.univ [9,6] 98 := by
  let f0 := initFields 0 [[9,8],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,6] 7 := by
    exact checkedBlock [[9],[8],[7]] bcert10
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert12 : Trace HammingOne (starts 3 0 [[9,9,7]]) [9,9,7] Set.univ [9,9,6] 999 := by
  let f0 := initFields 0 [[9,9,7]]
  rw [← init_eq 2 0 [[9,9,7]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,6] 98 := by
    exact checkedBlock [[9,8],[9,7]] bcert11
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert13 : Trace HammingOne (starts 1 0 [[6]]) [6] Set.univ [9] 9 := by
  let f0 := initFields 0 [[6]]
  rw [← init_eq 0 0 [[6]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [6] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert14 : Trace HammingOne (starts 1 0 [[9],[6]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[6]]
  rw [← init_eq 0 0 [[9],[6]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert15 : Trace HammingOne (starts 2 0 [[9,6]]) [9,6] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,6]]
  rw [← init_eq 1 0 [[9,6]]]
  let f1 := f0.set 0 (some [[6]])
  have h1 : Trace HammingOne (table 1 f0) [9,6] (table 1 f1) [0,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,6] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[6]] bcert13
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[6]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[6]] bcert14
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert16 : Trace HammingOne (starts 1 0 [[9],[6],[8]]) [9] Set.univ [7] 7 := by
  let f0 := initFields 0 [[9],[6],[8]]
  rw [← init_eq 0 0 [[9],[6],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [5] (table 0 f7) [7] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert17 : Trace HammingOne (starts 2 0 [[9,8],[9,6]]) [9,8] Set.univ [9,7] 98 := by
  let f0 := initFields 0 [[9,8],[9,6]]
  rw [← init_eq 1 0 [[9,8],[9,6]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[6]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 7 := by
    exact checkedBlock [[9],[8],[6]] bcert16
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert18 : Trace HammingOne (starts 3 0 [[9,9,6]]) [9,9,6] Set.univ [9,9,7] 999 := by
  let f0 := initFields 0 [[9,9,6]]
  rw [← init_eq 2 0 [[9,9,6]]]
  let f1 := f0.set 0 (some [[9,6]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,6] (table 2 f1) [0,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,6] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,6]] bcert15
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,7] 98 := by
    exact checkedBlock [[9,8],[9,6]] bcert17
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert19 : Trace HammingOne (starts 4 1 [[1,9,9,7]]) [1,9,9,7] Set.univ [9,9,9,6] 8999 := by
  let f0 := initFields 1 [[1,9,9,7]]
  rw [← init_eq 3 1 [[1,9,9,7]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 3 f0) [1,9,9,7] (table 3 f1) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f2 := f1.set 2 (some [[9,9,6]])
  have h2 : Trace HammingOne (table 3 f1) [1,9,9,6] (table 3 f2) [2,9,9,6] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 3 f2) [2,9,9,6] (table 3 f3) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f4 := f3.set 3 (some [[9,9,7]])
  have h4 : Trace HammingOne (table 3 f3) [2,9,9,7] (table 3 f4) [3,9,9,7] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 3 f4) [3,9,9,7] (table 3 f5) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f6 := f5.set 4 (some [[9,9,6]])
  have h6 : Trace HammingOne (table 3 f5) [3,9,9,6] (table 3 f6) [4,9,9,6] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 3 f6) [4,9,9,6] (table 3 f7) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f8 := f7.set 5 (some [[9,9,7]])
  have h8 : Trace HammingOne (table 3 f7) [4,9,9,7] (table 3 f8) [5,9,9,7] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 3 f8) [5,9,9,7] (table 3 f9) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f10 := f9.set 6 (some [[9,9,6]])
  have h10 : Trace HammingOne (table 3 f9) [5,9,9,6] (table 3 f10) [6,9,9,6] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 3 f10) [6,9,9,6] (table 3 f11) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f12 := f11.set 7 (some [[9,9,7]])
  have h12 : Trace HammingOne (table 3 f11) [6,9,9,7] (table 3 f12) [7,9,9,7] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 3 f12) [7,9,9,7] (table 3 f13) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f14 := f13.set 8 (some [[9,9,6]])
  have h14 : Trace HammingOne (table 3 f13) [7,9,9,6] (table 3 f14) [8,9,9,6] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 3 f14) [8,9,9,6] (table 3 f15) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f16 := f15.set 9 (some [[9,9,7]])
  have h16 : Trace HammingOne (table 3 f15) [8,9,9,7] (table 3 f16) [9,9,9,7] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 3 f16) [9,9,9,7] (table 3 f17) [9,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  have hfull : table 3 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert20 : Trace HammingOne (starts 1 0 [[9],[6],[7],[8]]) [9] Set.univ [5] 6 := by
  let f0 := initFields 0 [[9],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 5 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [5] 1 :=
    checkedMove []
  have hfull : table 0 f6 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6

private theorem bcert21 : Trace HammingOne (starts 2 0 [[9,8],[9,6],[9,7]]) [9,8] Set.univ [9,5] 97 := by
  let f0 := initFields 0 [[9,8],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,5] 6 := by
    exact checkedBlock [[9],[8],[6],[7]] bcert20
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert22 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,6]]) [9,9,7] Set.univ [9,9,5] 998 := by
  let f0 := initFields 0 [[9,9,7],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,5] 97 := by
    exact checkedBlock [[9,8],[9,7],[9,6]] bcert21
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert23 : Trace HammingOne (starts 4 0 [[9,9,9,6]]) [9,9,9,6] Set.univ [9,9,9,5] 9999 := by
  let f0 := initFields 0 [[9,9,9,6]]
  rw [← init_eq 3 0 [[9,9,9,6]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,5] 998 := by
    exact checkedBlock [[9,9,7],[9,9,6]] bcert22
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert24 : Trace HammingOne (starts 1 0 [[5]]) [5] Set.univ [9] 9 := by
  let f0 := initFields 0 [[5]]
  rw [← init_eq 0 0 [[5]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [5] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert25 : Trace HammingOne (starts 1 0 [[9],[5]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[5]]
  rw [← init_eq 0 0 [[9],[5]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert26 : Trace HammingOne (starts 2 0 [[9,5]]) [9,5] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,5]]
  rw [← init_eq 1 0 [[9,5]]]
  let f1 := f0.set 0 (some [[5]])
  have h1 : Trace HammingOne (table 1 f0) [9,5] (table 1 f1) [0,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,5] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[5]] bcert24
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[5]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[5]] bcert25
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert27 : Trace HammingOne (starts 1 0 [[9],[5],[8]]) [9] Set.univ [7] 7 := by
  let f0 := initFields 0 [[9],[5],[8]]
  rw [← init_eq 0 0 [[9],[5],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert28 : Trace HammingOne (starts 2 0 [[9,8],[9,5]]) [9,8] Set.univ [9,7] 98 := by
  let f0 := initFields 0 [[9,8],[9,5]]
  rw [← init_eq 1 0 [[9,8],[9,5]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[5]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 7 := by
    exact checkedBlock [[9],[8],[5]] bcert27
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert29 : Trace HammingOne (starts 3 0 [[9,9,5]]) [9,9,5] Set.univ [9,9,7] 999 := by
  let f0 := initFields 0 [[9,9,5]]
  rw [← init_eq 2 0 [[9,9,5]]]
  let f1 := f0.set 0 (some [[9,5]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,5] (table 2 f1) [0,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,5] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,5]] bcert26
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,5]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,7] 98 := by
    exact checkedBlock [[9,8],[9,5]] bcert28
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert30 : Trace HammingOne (starts 1 0 [[9],[5],[7],[8]]) [9] Set.univ [6] 6 := by
  let f0 := initFields 0 [[9],[5],[7],[8]]
  rw [← init_eq 0 0 [[9],[5],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [4] (table 0 f6) [6] 1 :=
    checkedMove []
  have hfull : table 0 f6 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6

private theorem bcert31 : Trace HammingOne (starts 2 0 [[9,8],[9,5],[9,7]]) [9,8] Set.univ [9,6] 97 := by
  let f0 := initFields 0 [[9,8],[9,5],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,5],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[5],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[5],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,6] 6 := by
    exact checkedBlock [[9],[8],[5],[7]] bcert30
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert32 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,5]]) [9,9,7] Set.univ [9,9,6] 998 := by
  let f0 := initFields 0 [[9,9,7],[9,9,5]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,5]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,5]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,6] 97 := by
    exact checkedBlock [[9,8],[9,7],[9,5]] bcert31
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert33 : Trace HammingOne (starts 4 0 [[9,9,9,5]]) [9,9,9,5] Set.univ [9,9,9,6] 9999 := by
  let f0 := initFields 0 [[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,5]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,5] (table 3 f1) [0,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,5] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,5]] bcert29
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,6] 998 := by
    exact checkedBlock [[9,9,7],[9,9,5]] bcert32
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert34 : Trace HammingOne (starts 5 1 [[1,9,9,9,6]]) [1,9,9,9,6] Set.univ [9,9,9,9,5] 89999 := by
  let f0 := initFields 1 [[1,9,9,9,6]]
  rw [← init_eq 4 1 [[1,9,9,9,6]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 4 f0) [1,9,9,9,6] (table 4 f1) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f2 := f1.set 2 (some [[9,9,9,5]])
  have h2 : Trace HammingOne (table 4 f1) [1,9,9,9,5] (table 4 f2) [2,9,9,9,5] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 4 f2) [2,9,9,9,5] (table 4 f3) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f4 := f3.set 3 (some [[9,9,9,6]])
  have h4 : Trace HammingOne (table 4 f3) [2,9,9,9,6] (table 4 f4) [3,9,9,9,6] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 4 f4) [3,9,9,9,6] (table 4 f5) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f6 := f5.set 4 (some [[9,9,9,5]])
  have h6 : Trace HammingOne (table 4 f5) [3,9,9,9,5] (table 4 f6) [4,9,9,9,5] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 4 f6) [4,9,9,9,5] (table 4 f7) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f8 := f7.set 5 (some [[9,9,9,6]])
  have h8 : Trace HammingOne (table 4 f7) [4,9,9,9,6] (table 4 f8) [5,9,9,9,6] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 4 f8) [5,9,9,9,6] (table 4 f9) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f10 := f9.set 6 (some [[9,9,9,5]])
  have h10 : Trace HammingOne (table 4 f9) [5,9,9,9,5] (table 4 f10) [6,9,9,9,5] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 4 f10) [6,9,9,9,5] (table 4 f11) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f12 := f11.set 7 (some [[9,9,9,6]])
  have h12 : Trace HammingOne (table 4 f11) [6,9,9,9,6] (table 4 f12) [7,9,9,9,6] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 4 f12) [7,9,9,9,6] (table 4 f13) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f14 := f13.set 8 (some [[9,9,9,5]])
  have h14 : Trace HammingOne (table 4 f13) [7,9,9,9,5] (table 4 f14) [8,9,9,9,5] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 4 f14) [8,9,9,9,5] (table 4 f15) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f16 := f15.set 9 (some [[9,9,9,6]])
  have h16 : Trace HammingOne (table 4 f15) [8,9,9,9,6] (table 4 f16) [9,9,9,9,6] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 4 f16) [9,9,9,9,6] (table 4 f17) [9,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  have hfull : table 4 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert35 : Trace HammingOne (starts 1 0 [[9],[5],[6],[7],[8]]) [9] Set.univ [4] 5 := by
  let f0 := initFields 0 [[9],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 4 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [4] 1 :=
    checkedMove []
  have hfull : table 0 f5 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5

private theorem bcert36 : Trace HammingOne (starts 2 0 [[9,8],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,4] 96 := by
  let f0 := initFields 0 [[9,8],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,4] 5 := by
    exact checkedBlock [[9],[8],[5],[6],[7]] bcert35
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert37 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,4] 997 := by
  let f0 := initFields 0 [[9,9,7],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,4] 96 := by
    exact checkedBlock [[9,8],[9,7],[9,5],[9,6]] bcert36
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert38 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,4] 9998 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,4] 997 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,5]] bcert37
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert39 : Trace HammingOne (starts 5 0 [[9,9,9,9,5]]) [9,9,9,9,5] Set.univ [9,9,9,9,4] 99999 := by
  let f0 := initFields 0 [[9,9,9,9,5]]
  rw [← init_eq 4 0 [[9,9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,4] 9998 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5]] bcert38
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert40 : Trace HammingOne (starts 1 0 [[4]]) [4] Set.univ [9] 9 := by
  let f0 := initFields 0 [[4]]
  rw [← init_eq 0 0 [[4]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [4] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert41 : Trace HammingOne (starts 1 0 [[9],[4]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[4]]
  rw [← init_eq 0 0 [[9],[4]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert42 : Trace HammingOne (starts 2 0 [[9,4]]) [9,4] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,4]]
  rw [← init_eq 1 0 [[9,4]]]
  let f1 := f0.set 0 (some [[4]])
  have h1 : Trace HammingOne (table 1 f0) [9,4] (table 1 f1) [0,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,4] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[4]] bcert40
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[4]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[4]] bcert41
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert43 : Trace HammingOne (starts 1 0 [[9],[4],[8]]) [9] Set.univ [7] 7 := by
  let f0 := initFields 0 [[9],[4],[8]]
  rw [← init_eq 0 0 [[9],[4],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert44 : Trace HammingOne (starts 2 0 [[9,8],[9,4]]) [9,8] Set.univ [9,7] 98 := by
  let f0 := initFields 0 [[9,8],[9,4]]
  rw [← init_eq 1 0 [[9,8],[9,4]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[4]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 7 := by
    exact checkedBlock [[9],[8],[4]] bcert43
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert45 : Trace HammingOne (starts 3 0 [[9,9,4]]) [9,9,4] Set.univ [9,9,7] 999 := by
  let f0 := initFields 0 [[9,9,4]]
  rw [← init_eq 2 0 [[9,9,4]]]
  let f1 := f0.set 0 (some [[9,4]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,4] (table 2 f1) [0,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,4] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,4]] bcert42
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,4]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,7] 98 := by
    exact checkedBlock [[9,8],[9,4]] bcert44
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert46 : Trace HammingOne (starts 1 0 [[9],[4],[7],[8]]) [9] Set.univ [6] 6 := by
  let f0 := initFields 0 [[9],[4],[7],[8]]
  rw [← init_eq 0 0 [[9],[4],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  have hfull : table 0 f6 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6

private theorem bcert47 : Trace HammingOne (starts 2 0 [[9,8],[9,4],[9,7]]) [9,8] Set.univ [9,6] 97 := by
  let f0 := initFields 0 [[9,8],[9,4],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,4],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[4],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[4],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,6] 6 := by
    exact checkedBlock [[9],[8],[4],[7]] bcert46
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert48 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,4]]) [9,9,7] Set.univ [9,9,6] 998 := by
  let f0 := initFields 0 [[9,9,7],[9,9,4]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,4]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,4]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,6] 97 := by
    exact checkedBlock [[9,8],[9,7],[9,4]] bcert47
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert49 : Trace HammingOne (starts 4 0 [[9,9,9,4]]) [9,9,9,4] Set.univ [9,9,9,6] 9999 := by
  let f0 := initFields 0 [[9,9,9,4]]
  rw [← init_eq 3 0 [[9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,4]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,4] (table 3 f1) [0,9,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,4] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,4]] bcert45
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,4]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,6] 998 := by
    exact checkedBlock [[9,9,7],[9,9,4]] bcert48
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert50 : Trace HammingOne (starts 1 0 [[9],[4],[6],[7],[8]]) [9] Set.univ [5] 5 := by
  let f0 := initFields 0 [[9],[4],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[4],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [3] (table 0 f5) [5] 1 :=
    checkedMove []
  have hfull : table 0 f5 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5

private theorem bcert51 : Trace HammingOne (starts 2 0 [[9,8],[9,4],[9,6],[9,7]]) [9,8] Set.univ [9,5] 96 := by
  let f0 := initFields 0 [[9,8],[9,4],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,4],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[4],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[4],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,5] 5 := by
    exact checkedBlock [[9],[8],[4],[6],[7]] bcert50
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert52 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,4],[9,9,6]]) [9,9,7] Set.univ [9,9,5] 997 := by
  let f0 := initFields 0 [[9,9,7],[9,9,4],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,4],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,4],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,4],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,5] 96 := by
    exact checkedBlock [[9,8],[9,7],[9,4],[9,6]] bcert51
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert53 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,4]]) [9,9,9,6] Set.univ [9,9,9,5] 9998 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,4]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,4]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,5] 997 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,4]] bcert52
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert54 : Trace HammingOne (starts 5 0 [[9,9,9,9,4]]) [9,9,9,9,4] Set.univ [9,9,9,9,5] 99999 := by
  let f0 := initFields 0 [[9,9,9,9,4]]
  rw [← init_eq 4 0 [[9,9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,9,4]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,4] (table 4 f1) [0,9,9,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,4] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,4]] bcert49
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,4]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,5] 9998 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,4]] bcert53
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert55 : Trace HammingOne (starts 6 1 [[1,9,9,9,9,5]]) [1,9,9,9,9,5] Set.univ [9,9,9,9,9,4] 899999 := by
  let f0 := initFields 1 [[1,9,9,9,9,5]]
  rw [← init_eq 5 1 [[1,9,9,9,9,5]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 5 f0) [1,9,9,9,9,5] (table 5 f1) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f2 := f1.set 2 (some [[9,9,9,9,4]])
  have h2 : Trace HammingOne (table 5 f1) [1,9,9,9,9,4] (table 5 f2) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 5 f2) [2,9,9,9,9,4] (table 5 f3) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f4 := f3.set 3 (some [[9,9,9,9,5]])
  have h4 : Trace HammingOne (table 5 f3) [2,9,9,9,9,5] (table 5 f4) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 5 f4) [3,9,9,9,9,5] (table 5 f5) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f6 := f5.set 4 (some [[9,9,9,9,4]])
  have h6 : Trace HammingOne (table 5 f5) [3,9,9,9,9,4] (table 5 f6) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 5 f6) [4,9,9,9,9,4] (table 5 f7) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f8 := f7.set 5 (some [[9,9,9,9,5]])
  have h8 : Trace HammingOne (table 5 f7) [4,9,9,9,9,5] (table 5 f8) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 5 f8) [5,9,9,9,9,5] (table 5 f9) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f10 := f9.set 6 (some [[9,9,9,9,4]])
  have h10 : Trace HammingOne (table 5 f9) [5,9,9,9,9,4] (table 5 f10) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 5 f10) [6,9,9,9,9,4] (table 5 f11) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f12 := f11.set 7 (some [[9,9,9,9,5]])
  have h12 : Trace HammingOne (table 5 f11) [6,9,9,9,9,5] (table 5 f12) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 5 f12) [7,9,9,9,9,5] (table 5 f13) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f14 := f13.set 8 (some [[9,9,9,9,4]])
  have h14 : Trace HammingOne (table 5 f13) [7,9,9,9,9,4] (table 5 f14) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 5 f14) [8,9,9,9,9,4] (table 5 f15) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f16 := f15.set 9 (some [[9,9,9,9,5]])
  have h16 : Trace HammingOne (table 5 f15) [8,9,9,9,9,5] (table 5 f16) [9,9,9,9,9,5] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 5 f16) [9,9,9,9,9,5] (table 5 f17) [9,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  have hfull : table 5 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert56 : Trace HammingOne (starts 1 0 [[9],[4],[5],[6],[7],[8]]) [9] Set.univ [3] 4 := by
  let f0 := initFields 0 [[9],[4],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[4],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 3 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [3] 1 :=
    checkedMove []
  have hfull : table 0 f4 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4

private theorem bcert57 : Trace HammingOne (starts 2 0 [[9,8],[9,4],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,3] 95 := by
  let f0 := initFields 0 [[9,8],[9,4],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,4],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[4],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[4],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,3] 4 := by
    exact checkedBlock [[9],[8],[4],[5],[6],[7]] bcert56
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert58 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,4],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,3] 996 := by
  let f0 := initFields 0 [[9,9,7],[9,9,4],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,4],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,4],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,4],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,3] 95 := by
    exact checkedBlock [[9,8],[9,7],[9,4],[9,5],[9,6]] bcert57
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert59 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,4],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,3] 9997 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,4],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,4],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,4],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,4],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,3] 996 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,4],[9,9,5]] bcert58
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert60 : Trace HammingOne (starts 5 0 [[9,9,9,9,5],[9,9,9,9,4]]) [9,9,9,9,5] Set.univ [9,9,9,9,3] 99998 := by
  let f0 := initFields 0 [[9,9,9,9,5],[9,9,9,9,4]]
  rw [← init_eq 4 0 [[9,9,9,9,5],[9,9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5],[9,9,9,4]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5],[9,9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,3] 9997 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5],[9,9,9,4]] bcert59
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert61 : Trace HammingOne (starts 6 0 [[9,9,9,9,9,4]]) [9,9,9,9,9,4] Set.univ [9,9,9,9,9,3] 999999 := by
  let f0 := initFields 0 [[9,9,9,9,9,4]]
  rw [← init_eq 5 0 [[9,9,9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,9,9,4]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,4] (table 5 f1) [0,9,9,9,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 5 f1) [0,9,9,9,9,4] (table 5 f2) [0,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f3 := f2.set 1 (some [[9,9,9,9,5]])
  have h3 : Trace HammingOne (table 5 f2) [0,9,9,9,9,5] (table 5 f3) [1,9,9,9,9,5] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 5 f3) [1,9,9,9,9,5] (table 5 f4) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f5 := f4.set 2 (some [[9,9,9,9,4]])
  have h5 : Trace HammingOne (table 5 f4) [1,9,9,9,9,4] (table 5 f5) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 5 f5) [2,9,9,9,9,4] (table 5 f6) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f7 := f6.set 3 (some [[9,9,9,9,5]])
  have h7 : Trace HammingOne (table 5 f6) [2,9,9,9,9,5] (table 5 f7) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 5 f7) [3,9,9,9,9,5] (table 5 f8) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f9 := f8.set 4 (some [[9,9,9,9,4]])
  have h9 : Trace HammingOne (table 5 f8) [3,9,9,9,9,4] (table 5 f9) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 5 f9) [4,9,9,9,9,4] (table 5 f10) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f11 := f10.set 5 (some [[9,9,9,9,5]])
  have h11 : Trace HammingOne (table 5 f10) [4,9,9,9,9,5] (table 5 f11) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 5 f11) [5,9,9,9,9,5] (table 5 f12) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f13 := f12.set 6 (some [[9,9,9,9,4]])
  have h13 : Trace HammingOne (table 5 f12) [5,9,9,9,9,4] (table 5 f13) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 5 f13) [6,9,9,9,9,4] (table 5 f14) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f15 := f14.set 7 (some [[9,9,9,9,5]])
  have h15 : Trace HammingOne (table 5 f14) [6,9,9,9,9,5] (table 5 f15) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 5 f15) [7,9,9,9,9,5] (table 5 f16) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f17 := f16.set 8 (some [[9,9,9,9,4]])
  have h17 : Trace HammingOne (table 5 f16) [7,9,9,9,9,4] (table 5 f17) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 5 f17) [8,9,9,9,9,4] (table 5 f18) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f19 := f18.set 9 (some [[9,9,9,9,5],[9,9,9,9,4]])
  have h19 : Trace HammingOne (table 5 f18) [8,9,9,9,9,5] (table 5 f19) [9,9,9,9,9,5] 1 :=
    checkedMove [[9,9,9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 5 f19) [9,9,9,9,9,5] (table 5 f20) [9,9,9,9,9,3] 99998 := by
    exact checkedBlock [[9,9,9,9,5],[9,9,9,9,4]] bcert60
  have hfull : table 5 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert62 : Trace HammingOne (starts 1 0 [[3]]) [3] Set.univ [9] 9 := by
  let f0 := initFields 0 [[3]]
  rw [← init_eq 0 0 [[3]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [3] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert63 : Trace HammingOne (starts 1 0 [[9],[3]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[3]]
  rw [← init_eq 0 0 [[9],[3]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert64 : Trace HammingOne (starts 2 0 [[9,3]]) [9,3] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,3]]
  rw [← init_eq 1 0 [[9,3]]]
  let f1 := f0.set 0 (some [[3]])
  have h1 : Trace HammingOne (table 1 f0) [9,3] (table 1 f1) [0,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,3] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[3]] bcert62
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[3]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[3]] bcert63
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert65 : Trace HammingOne (starts 1 0 [[9],[3],[8]]) [9] Set.univ [7] 7 := by
  let f0 := initFields 0 [[9],[3],[8]]
  rw [← init_eq 0 0 [[9],[3],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert66 : Trace HammingOne (starts 2 0 [[9,8],[9,3]]) [9,8] Set.univ [9,7] 98 := by
  let f0 := initFields 0 [[9,8],[9,3]]
  rw [← init_eq 1 0 [[9,8],[9,3]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[3]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 7 := by
    exact checkedBlock [[9],[8],[3]] bcert65
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert67 : Trace HammingOne (starts 3 0 [[9,9,3]]) [9,9,3] Set.univ [9,9,7] 999 := by
  let f0 := initFields 0 [[9,9,3]]
  rw [← init_eq 2 0 [[9,9,3]]]
  let f1 := f0.set 0 (some [[9,3]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,3] (table 2 f1) [0,9,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,3] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,3]] bcert64
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,3]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,7] 98 := by
    exact checkedBlock [[9,8],[9,3]] bcert66
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert68 : Trace HammingOne (starts 1 0 [[9],[3],[7],[8]]) [9] Set.univ [6] 6 := by
  let f0 := initFields 0 [[9],[3],[7],[8]]
  rw [← init_eq 0 0 [[9],[3],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  have hfull : table 0 f6 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6

private theorem bcert69 : Trace HammingOne (starts 2 0 [[9,8],[9,3],[9,7]]) [9,8] Set.univ [9,6] 97 := by
  let f0 := initFields 0 [[9,8],[9,3],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,3],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[3],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[3],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,6] 6 := by
    exact checkedBlock [[9],[8],[3],[7]] bcert68
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert70 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,3]]) [9,9,7] Set.univ [9,9,6] 998 := by
  let f0 := initFields 0 [[9,9,7],[9,9,3]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,3]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,3]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,6] 97 := by
    exact checkedBlock [[9,8],[9,7],[9,3]] bcert69
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert71 : Trace HammingOne (starts 4 0 [[9,9,9,3]]) [9,9,9,3] Set.univ [9,9,9,6] 9999 := by
  let f0 := initFields 0 [[9,9,9,3]]
  rw [← init_eq 3 0 [[9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,3]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,3] (table 3 f1) [0,9,9,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,3] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,3]] bcert67
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,3]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,6] 998 := by
    exact checkedBlock [[9,9,7],[9,9,3]] bcert70
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert72 : Trace HammingOne (starts 1 0 [[9],[3],[6],[7],[8]]) [9] Set.univ [5] 5 := by
  let f0 := initFields 0 [[9],[3],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[3],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  have hfull : table 0 f5 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5

private theorem bcert73 : Trace HammingOne (starts 2 0 [[9,8],[9,3],[9,6],[9,7]]) [9,8] Set.univ [9,5] 96 := by
  let f0 := initFields 0 [[9,8],[9,3],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,3],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[3],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[3],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,5] 5 := by
    exact checkedBlock [[9],[8],[3],[6],[7]] bcert72
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert74 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,3],[9,9,6]]) [9,9,7] Set.univ [9,9,5] 997 := by
  let f0 := initFields 0 [[9,9,7],[9,9,3],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,3],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,3],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,3],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,5] 96 := by
    exact checkedBlock [[9,8],[9,7],[9,3],[9,6]] bcert73
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert75 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,3]]) [9,9,9,6] Set.univ [9,9,9,5] 9998 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,3]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,3]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,5] 997 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,3]] bcert74
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert76 : Trace HammingOne (starts 5 0 [[9,9,9,9,3]]) [9,9,9,9,3] Set.univ [9,9,9,9,5] 99999 := by
  let f0 := initFields 0 [[9,9,9,9,3]]
  rw [← init_eq 4 0 [[9,9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,9,3]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,3] (table 4 f1) [0,9,9,9,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,3] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,3]] bcert71
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,3]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,5] 9998 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,3]] bcert75
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert77 : Trace HammingOne (starts 1 0 [[9],[3],[5],[6],[7],[8]]) [9] Set.univ [4] 4 := by
  let f0 := initFields 0 [[9],[3],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[3],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [2] (table 0 f4) [4] 1 :=
    checkedMove []
  have hfull : table 0 f4 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4

private theorem bcert78 : Trace HammingOne (starts 2 0 [[9,8],[9,3],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,4] 95 := by
  let f0 := initFields 0 [[9,8],[9,3],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,3],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[3],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[3],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,4] 4 := by
    exact checkedBlock [[9],[8],[3],[5],[6],[7]] bcert77
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert79 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,3],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,4] 996 := by
  let f0 := initFields 0 [[9,9,7],[9,9,3],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,3],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,3],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,3],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,4] 95 := by
    exact checkedBlock [[9,8],[9,7],[9,3],[9,5],[9,6]] bcert78
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert80 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,3],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,4] 9997 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,3],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,3],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,3],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,3],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,4] 996 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,3],[9,9,5]] bcert79
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert81 : Trace HammingOne (starts 5 0 [[9,9,9,9,5],[9,9,9,9,3]]) [9,9,9,9,5] Set.univ [9,9,9,9,4] 99998 := by
  let f0 := initFields 0 [[9,9,9,9,5],[9,9,9,9,3]]
  rw [← init_eq 4 0 [[9,9,9,9,5],[9,9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5],[9,9,9,3]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5],[9,9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,4] 9997 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5],[9,9,9,3]] bcert80
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert82 : Trace HammingOne (starts 6 0 [[9,9,9,9,9,3]]) [9,9,9,9,9,3] Set.univ [9,9,9,9,9,4] 999999 := by
  let f0 := initFields 0 [[9,9,9,9,9,3]]
  rw [← init_eq 5 0 [[9,9,9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,9,9,3]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,3] (table 5 f1) [0,9,9,9,9,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 5 f1) [0,9,9,9,9,3] (table 5 f2) [0,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,3]] bcert76
  let f3 := f2.set 1 (some [[9,9,9,9,5]])
  have h3 : Trace HammingOne (table 5 f2) [0,9,9,9,9,5] (table 5 f3) [1,9,9,9,9,5] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 5 f3) [1,9,9,9,9,5] (table 5 f4) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f5 := f4.set 2 (some [[9,9,9,9,4]])
  have h5 : Trace HammingOne (table 5 f4) [1,9,9,9,9,4] (table 5 f5) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 5 f5) [2,9,9,9,9,4] (table 5 f6) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f7 := f6.set 3 (some [[9,9,9,9,5]])
  have h7 : Trace HammingOne (table 5 f6) [2,9,9,9,9,5] (table 5 f7) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 5 f7) [3,9,9,9,9,5] (table 5 f8) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f9 := f8.set 4 (some [[9,9,9,9,4]])
  have h9 : Trace HammingOne (table 5 f8) [3,9,9,9,9,4] (table 5 f9) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 5 f9) [4,9,9,9,9,4] (table 5 f10) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f11 := f10.set 5 (some [[9,9,9,9,5]])
  have h11 : Trace HammingOne (table 5 f10) [4,9,9,9,9,5] (table 5 f11) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 5 f11) [5,9,9,9,9,5] (table 5 f12) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f13 := f12.set 6 (some [[9,9,9,9,4]])
  have h13 : Trace HammingOne (table 5 f12) [5,9,9,9,9,4] (table 5 f13) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 5 f13) [6,9,9,9,9,4] (table 5 f14) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f15 := f14.set 7 (some [[9,9,9,9,5]])
  have h15 : Trace HammingOne (table 5 f14) [6,9,9,9,9,5] (table 5 f15) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 5 f15) [7,9,9,9,9,5] (table 5 f16) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f17 := f16.set 8 (some [[9,9,9,9,4]])
  have h17 : Trace HammingOne (table 5 f16) [7,9,9,9,9,4] (table 5 f17) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 5 f17) [8,9,9,9,9,4] (table 5 f18) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f19 := f18.set 9 (some [[9,9,9,9,5],[9,9,9,9,3]])
  have h19 : Trace HammingOne (table 5 f18) [8,9,9,9,9,5] (table 5 f19) [9,9,9,9,9,5] 1 :=
    checkedMove [[9,9,9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 5 f19) [9,9,9,9,9,5] (table 5 f20) [9,9,9,9,9,4] 99998 := by
    exact checkedBlock [[9,9,9,9,5],[9,9,9,9,3]] bcert81
  have hfull : table 5 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert83 : Trace HammingOne (starts 7 1 [[1,9,9,9,9,9,4]]) [1,9,9,9,9,9,4] Set.univ [9,9,9,9,9,9,3] 8999999 := by
  let f0 := initFields 1 [[1,9,9,9,9,9,4]]
  rw [← init_eq 6 1 [[1,9,9,9,9,9,4]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 6 f0) [1,9,9,9,9,9,4] (table 6 f1) [1,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f2 := f1.set 2 (some [[9,9,9,9,9,3]])
  have h2 : Trace HammingOne (table 6 f1) [1,9,9,9,9,9,3] (table 6 f2) [2,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 6 f2) [2,9,9,9,9,9,3] (table 6 f3) [2,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f4 := f3.set 3 (some [[9,9,9,9,9,4]])
  have h4 : Trace HammingOne (table 6 f3) [2,9,9,9,9,9,4] (table 6 f4) [3,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 6 f4) [3,9,9,9,9,9,4] (table 6 f5) [3,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f6 := f5.set 4 (some [[9,9,9,9,9,3]])
  have h6 : Trace HammingOne (table 6 f5) [3,9,9,9,9,9,3] (table 6 f6) [4,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 6 f6) [4,9,9,9,9,9,3] (table 6 f7) [4,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f8 := f7.set 5 (some [[9,9,9,9,9,4]])
  have h8 : Trace HammingOne (table 6 f7) [4,9,9,9,9,9,4] (table 6 f8) [5,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 6 f8) [5,9,9,9,9,9,4] (table 6 f9) [5,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f10 := f9.set 6 (some [[9,9,9,9,9,3]])
  have h10 : Trace HammingOne (table 6 f9) [5,9,9,9,9,9,3] (table 6 f10) [6,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 6 f10) [6,9,9,9,9,9,3] (table 6 f11) [6,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f12 := f11.set 7 (some [[9,9,9,9,9,4]])
  have h12 : Trace HammingOne (table 6 f11) [6,9,9,9,9,9,4] (table 6 f12) [7,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 6 f12) [7,9,9,9,9,9,4] (table 6 f13) [7,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f14 := f13.set 8 (some [[9,9,9,9,9,3]])
  have h14 : Trace HammingOne (table 6 f13) [7,9,9,9,9,9,3] (table 6 f14) [8,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 6 f14) [8,9,9,9,9,9,3] (table 6 f15) [8,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f16 := f15.set 9 (some [[9,9,9,9,9,4]])
  have h16 : Trace HammingOne (table 6 f15) [8,9,9,9,9,9,4] (table 6 f16) [9,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 6 f16) [9,9,9,9,9,9,4] (table 6 f17) [9,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  have hfull : table 6 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

private theorem bcert84 : Trace HammingOne (starts 1 0 [[9],[3],[4],[5],[6],[7],[8]]) [9] Set.univ [2] 3 := by
  let f0 := initFields 0 [[9],[3],[4],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[3],[4],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 2 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [2] 1 :=
    checkedMove []
  have hfull : table 0 f3 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3

private theorem bcert85 : Trace HammingOne (starts 2 0 [[9,8],[9,3],[9,4],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,2] 94 := by
  let f0 := initFields 0 [[9,8],[9,3],[9,4],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,3],[9,4],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[3],[4],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[3],[4],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,2] 3 := by
    exact checkedBlock [[9],[8],[3],[4],[5],[6],[7]] bcert84
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert86 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,3],[9,9,4],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,2] 995 := by
  let f0 := initFields 0 [[9,9,7],[9,9,3],[9,9,4],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,3],[9,9,4],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,3],[9,4],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,3],[9,4],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,2] 94 := by
    exact checkedBlock [[9,8],[9,7],[9,3],[9,4],[9,5],[9,6]] bcert85
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert87 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,3],[9,9,9,4],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,2] 9996 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,3],[9,9,9,4],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,3],[9,9,9,4],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,3],[9,9,4],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,3],[9,9,4],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,2] 995 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,3],[9,9,4],[9,9,5]] bcert86
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert88 : Trace HammingOne (starts 5 0 [[9,9,9,9,5],[9,9,9,9,3],[9,9,9,9,4]]) [9,9,9,9,5] Set.univ [9,9,9,9,2] 99997 := by
  let f0 := initFields 0 [[9,9,9,9,5],[9,9,9,9,3],[9,9,9,9,4]]
  rw [← init_eq 4 0 [[9,9,9,9,5],[9,9,9,9,3],[9,9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5],[9,9,9,3],[9,9,9,4]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5],[9,9,9,3],[9,9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,2] 9996 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5],[9,9,9,3],[9,9,9,4]] bcert87
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert89 : Trace HammingOne (starts 6 0 [[9,9,9,9,9,4],[9,9,9,9,9,3]]) [9,9,9,9,9,4] Set.univ [9,9,9,9,9,2] 999998 := by
  let f0 := initFields 0 [[9,9,9,9,9,4],[9,9,9,9,9,3]]
  rw [← init_eq 5 0 [[9,9,9,9,9,4],[9,9,9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,9,9,4]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,4] (table 5 f1) [0,9,9,9,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 5 f1) [0,9,9,9,9,4] (table 5 f2) [0,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f3 := f2.set 1 (some [[9,9,9,9,5]])
  have h3 : Trace HammingOne (table 5 f2) [0,9,9,9,9,5] (table 5 f3) [1,9,9,9,9,5] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 5 f3) [1,9,9,9,9,5] (table 5 f4) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f5 := f4.set 2 (some [[9,9,9,9,4]])
  have h5 : Trace HammingOne (table 5 f4) [1,9,9,9,9,4] (table 5 f5) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 5 f5) [2,9,9,9,9,4] (table 5 f6) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f7 := f6.set 3 (some [[9,9,9,9,5]])
  have h7 : Trace HammingOne (table 5 f6) [2,9,9,9,9,5] (table 5 f7) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 5 f7) [3,9,9,9,9,5] (table 5 f8) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f9 := f8.set 4 (some [[9,9,9,9,4]])
  have h9 : Trace HammingOne (table 5 f8) [3,9,9,9,9,4] (table 5 f9) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 5 f9) [4,9,9,9,9,4] (table 5 f10) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f11 := f10.set 5 (some [[9,9,9,9,5]])
  have h11 : Trace HammingOne (table 5 f10) [4,9,9,9,9,5] (table 5 f11) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 5 f11) [5,9,9,9,9,5] (table 5 f12) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f13 := f12.set 6 (some [[9,9,9,9,4]])
  have h13 : Trace HammingOne (table 5 f12) [5,9,9,9,9,4] (table 5 f13) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 5 f13) [6,9,9,9,9,4] (table 5 f14) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f15 := f14.set 7 (some [[9,9,9,9,5]])
  have h15 : Trace HammingOne (table 5 f14) [6,9,9,9,9,5] (table 5 f15) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 5 f15) [7,9,9,9,9,5] (table 5 f16) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f17 := f16.set 8 (some [[9,9,9,9,4]])
  have h17 : Trace HammingOne (table 5 f16) [7,9,9,9,9,4] (table 5 f17) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 5 f17) [8,9,9,9,9,4] (table 5 f18) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f19 := f18.set 9 (some [[9,9,9,9,5],[9,9,9,9,4],[9,9,9,9,3]])
  have h19 : Trace HammingOne (table 5 f18) [8,9,9,9,9,5] (table 5 f19) [9,9,9,9,9,5] 1 :=
    checkedMove [[9,9,9,9,4],[9,9,9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 5 f19) [9,9,9,9,9,5] (table 5 f20) [9,9,9,9,9,2] 99997 := by
    exact checkedBlock [[9,9,9,9,5],[9,9,9,9,4],[9,9,9,9,3]] bcert88
  have hfull : table 5 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert90 : Trace HammingOne (starts 7 0 [[9,9,9,9,9,9,3]]) [9,9,9,9,9,9,3] Set.univ [9,9,9,9,9,9,2] 9999999 := by
  let f0 := initFields 0 [[9,9,9,9,9,9,3]]
  rw [← init_eq 6 0 [[9,9,9,9,9,9,3]]]
  let f1 := f0.set 0 (some [[9,9,9,9,9,3]])
  have h1 : Trace HammingOne (table 6 f0) [9,9,9,9,9,9,3] (table 6 f1) [0,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 6 f1) [0,9,9,9,9,9,3] (table 6 f2) [0,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f3 := f2.set 1 (some [[9,9,9,9,9,4]])
  have h3 : Trace HammingOne (table 6 f2) [0,9,9,9,9,9,4] (table 6 f3) [1,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 6 f3) [1,9,9,9,9,9,4] (table 6 f4) [1,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f5 := f4.set 2 (some [[9,9,9,9,9,3]])
  have h5 : Trace HammingOne (table 6 f4) [1,9,9,9,9,9,3] (table 6 f5) [2,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 6 f5) [2,9,9,9,9,9,3] (table 6 f6) [2,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f7 := f6.set 3 (some [[9,9,9,9,9,4]])
  have h7 : Trace HammingOne (table 6 f6) [2,9,9,9,9,9,4] (table 6 f7) [3,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 6 f7) [3,9,9,9,9,9,4] (table 6 f8) [3,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f9 := f8.set 4 (some [[9,9,9,9,9,3]])
  have h9 : Trace HammingOne (table 6 f8) [3,9,9,9,9,9,3] (table 6 f9) [4,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 6 f9) [4,9,9,9,9,9,3] (table 6 f10) [4,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f11 := f10.set 5 (some [[9,9,9,9,9,4]])
  have h11 : Trace HammingOne (table 6 f10) [4,9,9,9,9,9,4] (table 6 f11) [5,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 6 f11) [5,9,9,9,9,9,4] (table 6 f12) [5,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f13 := f12.set 6 (some [[9,9,9,9,9,3]])
  have h13 : Trace HammingOne (table 6 f12) [5,9,9,9,9,9,3] (table 6 f13) [6,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 6 f13) [6,9,9,9,9,9,3] (table 6 f14) [6,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f15 := f14.set 7 (some [[9,9,9,9,9,4]])
  have h15 : Trace HammingOne (table 6 f14) [6,9,9,9,9,9,4] (table 6 f15) [7,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 6 f15) [7,9,9,9,9,9,4] (table 6 f16) [7,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f17 := f16.set 8 (some [[9,9,9,9,9,3]])
  have h17 : Trace HammingOne (table 6 f16) [7,9,9,9,9,9,3] (table 6 f17) [8,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 6 f17) [8,9,9,9,9,9,3] (table 6 f18) [8,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f19 := f18.set 9 (some [[9,9,9,9,9,4],[9,9,9,9,9,3]])
  have h19 : Trace HammingOne (table 6 f18) [8,9,9,9,9,9,4] (table 6 f19) [9,9,9,9,9,9,4] 1 :=
    checkedMove [[9,9,9,9,9,3]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 6 f19) [9,9,9,9,9,9,4] (table 6 f20) [9,9,9,9,9,9,2] 999998 := by
    exact checkedBlock [[9,9,9,9,9,4],[9,9,9,9,9,3]] bcert89
  have hfull : table 6 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert91 : Trace HammingOne (starts 1 0 [[2]]) [2] Set.univ [9] 9 := by
  let f0 := initFields 0 [[2]]
  rw [← init_eq 0 0 [[2]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [2] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  let f9 := f8.set 9 (some [[]])
  have h9 : Trace HammingOne (table 0 f8) [8] (table 0 f9) [9] 1 :=
    checkedMove []
  have hfull : table 0 f9 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9

private theorem bcert92 : Trace HammingOne (starts 1 0 [[9],[2]]) [9] Set.univ [8] 8 := by
  let f0 := initFields 0 [[9],[2]]
  rw [← init_eq 0 0 [[9],[2]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  let f8 := f7.set 8 (some [[]])
  have h8 : Trace HammingOne (table 0 f7) [7] (table 0 f8) [8] 1 :=
    checkedMove []
  have hfull : table 0 f8 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8

private theorem bcert93 : Trace HammingOne (starts 2 0 [[9,2]]) [9,2] Set.univ [9,8] 99 := by
  let f0 := initFields 0 [[9,2]]
  rw [← init_eq 1 0 [[9,2]]]
  let f1 := f0.set 0 (some [[2]])
  have h1 : Trace HammingOne (table 1 f0) [9,2] (table 1 f1) [0,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,2] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[2]] bcert91
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[2]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,8] 8 := by
    exact checkedBlock [[9],[2]] bcert92
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert94 : Trace HammingOne (starts 1 0 [[9],[2],[8]]) [9] Set.univ [7] 7 := by
  let f0 := initFields 0 [[9],[2],[8]]
  rw [← init_eq 0 0 [[9],[2],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  let f7 := f6.set 7 (some [[]])
  have h7 : Trace HammingOne (table 0 f6) [6] (table 0 f7) [7] 1 :=
    checkedMove []
  have hfull : table 0 f7 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7

private theorem bcert95 : Trace HammingOne (starts 2 0 [[9,8],[9,2]]) [9,8] Set.univ [9,7] 98 := by
  let f0 := initFields 0 [[9,8],[9,2]]
  rw [← init_eq 1 0 [[9,8],[9,2]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[2]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,7] 7 := by
    exact checkedBlock [[9],[8],[2]] bcert94
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert96 : Trace HammingOne (starts 3 0 [[9,9,2]]) [9,9,2] Set.univ [9,9,7] 999 := by
  let f0 := initFields 0 [[9,9,2]]
  rw [← init_eq 2 0 [[9,9,2]]]
  let f1 := f0.set 0 (some [[9,2]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,2] (table 2 f1) [0,9,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,2] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,2]] bcert93
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,2]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,7] 98 := by
    exact checkedBlock [[9,8],[9,2]] bcert95
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert97 : Trace HammingOne (starts 1 0 [[9],[2],[7],[8]]) [9] Set.univ [6] 6 := by
  let f0 := initFields 0 [[9],[2],[7],[8]]
  rw [← init_eq 0 0 [[9],[2],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  let f6 := f5.set 6 (some [[]])
  have h6 : Trace HammingOne (table 0 f5) [5] (table 0 f6) [6] 1 :=
    checkedMove []
  have hfull : table 0 f6 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6

private theorem bcert98 : Trace HammingOne (starts 2 0 [[9,8],[9,2],[9,7]]) [9,8] Set.univ [9,6] 97 := by
  let f0 := initFields 0 [[9,8],[9,2],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,2],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[2],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[2],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,6] 6 := by
    exact checkedBlock [[9],[8],[2],[7]] bcert97
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert99 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,2]]) [9,9,7] Set.univ [9,9,6] 998 := by
  let f0 := initFields 0 [[9,9,7],[9,9,2]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,2]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,2]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,6] 97 := by
    exact checkedBlock [[9,8],[9,7],[9,2]] bcert98
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert100 : Trace HammingOne (starts 4 0 [[9,9,9,2]]) [9,9,9,2] Set.univ [9,9,9,6] 9999 := by
  let f0 := initFields 0 [[9,9,9,2]]
  rw [← init_eq 3 0 [[9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,2]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,2] (table 3 f1) [0,9,9,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,2] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,2]] bcert96
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,2]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,6] 998 := by
    exact checkedBlock [[9,9,7],[9,9,2]] bcert99
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert101 : Trace HammingOne (starts 1 0 [[9],[2],[6],[7],[8]]) [9] Set.univ [5] 5 := by
  let f0 := initFields 0 [[9],[2],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[2],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  let f5 := f4.set 5 (some [[]])
  have h5 : Trace HammingOne (table 0 f4) [4] (table 0 f5) [5] 1 :=
    checkedMove []
  have hfull : table 0 f5 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5

private theorem bcert102 : Trace HammingOne (starts 2 0 [[9,8],[9,2],[9,6],[9,7]]) [9,8] Set.univ [9,5] 96 := by
  let f0 := initFields 0 [[9,8],[9,2],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,2],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[2],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[2],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,5] 5 := by
    exact checkedBlock [[9],[8],[2],[6],[7]] bcert101
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert103 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,2],[9,9,6]]) [9,9,7] Set.univ [9,9,5] 997 := by
  let f0 := initFields 0 [[9,9,7],[9,9,2],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,2],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,2],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,2],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,5] 96 := by
    exact checkedBlock [[9,8],[9,7],[9,2],[9,6]] bcert102
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert104 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,2]]) [9,9,9,6] Set.univ [9,9,9,5] 9998 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,2]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,2]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,5] 997 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,2]] bcert103
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert105 : Trace HammingOne (starts 5 0 [[9,9,9,9,2]]) [9,9,9,9,2] Set.univ [9,9,9,9,5] 99999 := by
  let f0 := initFields 0 [[9,9,9,9,2]]
  rw [← init_eq 4 0 [[9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,2]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,2] (table 4 f1) [0,9,9,9,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,2] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,2]] bcert100
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,2]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,5] 9998 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,2]] bcert104
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert106 : Trace HammingOne (starts 1 0 [[9],[2],[5],[6],[7],[8]]) [9] Set.univ [4] 4 := by
  let f0 := initFields 0 [[9],[2],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[2],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  let f4 := f3.set 4 (some [[]])
  have h4 : Trace HammingOne (table 0 f3) [3] (table 0 f4) [4] 1 :=
    checkedMove []
  have hfull : table 0 f4 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4

private theorem bcert107 : Trace HammingOne (starts 2 0 [[9,8],[9,2],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,4] 95 := by
  let f0 := initFields 0 [[9,8],[9,2],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,2],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[2],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[2],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,4] 4 := by
    exact checkedBlock [[9],[8],[2],[5],[6],[7]] bcert106
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert108 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,2],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,4] 996 := by
  let f0 := initFields 0 [[9,9,7],[9,9,2],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,2],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,2],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,2],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,4] 95 := by
    exact checkedBlock [[9,8],[9,7],[9,2],[9,5],[9,6]] bcert107
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert109 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,2],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,4] 9997 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,2],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,2],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,2],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,2],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,4] 996 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,2],[9,9,5]] bcert108
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert110 : Trace HammingOne (starts 5 0 [[9,9,9,9,5],[9,9,9,9,2]]) [9,9,9,9,5] Set.univ [9,9,9,9,4] 99998 := by
  let f0 := initFields 0 [[9,9,9,9,5],[9,9,9,9,2]]
  rw [← init_eq 4 0 [[9,9,9,9,5],[9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5],[9,9,9,2]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5],[9,9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,4] 9997 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5],[9,9,9,2]] bcert109
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert111 : Trace HammingOne (starts 6 0 [[9,9,9,9,9,2]]) [9,9,9,9,9,2] Set.univ [9,9,9,9,9,4] 999999 := by
  let f0 := initFields 0 [[9,9,9,9,9,2]]
  rw [← init_eq 5 0 [[9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,2]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,2] (table 5 f1) [0,9,9,9,9,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 5 f1) [0,9,9,9,9,2] (table 5 f2) [0,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,2]] bcert105
  let f3 := f2.set 1 (some [[9,9,9,9,5]])
  have h3 : Trace HammingOne (table 5 f2) [0,9,9,9,9,5] (table 5 f3) [1,9,9,9,9,5] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 5 f3) [1,9,9,9,9,5] (table 5 f4) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f5 := f4.set 2 (some [[9,9,9,9,4]])
  have h5 : Trace HammingOne (table 5 f4) [1,9,9,9,9,4] (table 5 f5) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 5 f5) [2,9,9,9,9,4] (table 5 f6) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f7 := f6.set 3 (some [[9,9,9,9,5]])
  have h7 : Trace HammingOne (table 5 f6) [2,9,9,9,9,5] (table 5 f7) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 5 f7) [3,9,9,9,9,5] (table 5 f8) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f9 := f8.set 4 (some [[9,9,9,9,4]])
  have h9 : Trace HammingOne (table 5 f8) [3,9,9,9,9,4] (table 5 f9) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 5 f9) [4,9,9,9,9,4] (table 5 f10) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f11 := f10.set 5 (some [[9,9,9,9,5]])
  have h11 : Trace HammingOne (table 5 f10) [4,9,9,9,9,5] (table 5 f11) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 5 f11) [5,9,9,9,9,5] (table 5 f12) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f13 := f12.set 6 (some [[9,9,9,9,4]])
  have h13 : Trace HammingOne (table 5 f12) [5,9,9,9,9,4] (table 5 f13) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 5 f13) [6,9,9,9,9,4] (table 5 f14) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f15 := f14.set 7 (some [[9,9,9,9,5]])
  have h15 : Trace HammingOne (table 5 f14) [6,9,9,9,9,5] (table 5 f15) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 5 f15) [7,9,9,9,9,5] (table 5 f16) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f17 := f16.set 8 (some [[9,9,9,9,4]])
  have h17 : Trace HammingOne (table 5 f16) [7,9,9,9,9,4] (table 5 f17) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 5 f17) [8,9,9,9,9,4] (table 5 f18) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f19 := f18.set 9 (some [[9,9,9,9,5],[9,9,9,9,2]])
  have h19 : Trace HammingOne (table 5 f18) [8,9,9,9,9,5] (table 5 f19) [9,9,9,9,9,5] 1 :=
    checkedMove [[9,9,9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 5 f19) [9,9,9,9,9,5] (table 5 f20) [9,9,9,9,9,4] 99998 := by
    exact checkedBlock [[9,9,9,9,5],[9,9,9,9,2]] bcert110
  have hfull : table 5 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert112 : Trace HammingOne (starts 1 0 [[9],[2],[4],[5],[6],[7],[8]]) [9] Set.univ [3] 3 := by
  let f0 := initFields 0 [[9],[2],[4],[5],[6],[7],[8]]
  rw [← init_eq 0 0 [[9],[2],[4],[5],[6],[7],[8]]]
  let f1 := f0.set 0 (some [[]])
  have h1 : Trace HammingOne (table 0 f0) [9] (table 0 f1) [0] 1 :=
    checkedMove []
  let f2 := f1.set 1 (some [[]])
  have h2 : Trace HammingOne (table 0 f1) [0] (table 0 f2) [1] 1 :=
    checkedMove []
  let f3 := f2.set 3 (some [[]])
  have h3 : Trace HammingOne (table 0 f2) [1] (table 0 f3) [3] 1 :=
    checkedMove []
  have hfull : table 0 f3 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3

private theorem bcert113 : Trace HammingOne (starts 2 0 [[9,8],[9,2],[9,4],[9,5],[9,6],[9,7]]) [9,8] Set.univ [9,3] 94 := by
  let f0 := initFields 0 [[9,8],[9,2],[9,4],[9,5],[9,6],[9,7]]
  rw [← init_eq 1 0 [[9,8],[9,2],[9,4],[9,5],[9,6],[9,7]]]
  let f1 := f0.set 0 (some [[8]])
  have h1 : Trace HammingOne (table 1 f0) [9,8] (table 1 f1) [0,8] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 1 f1) [0,8] (table 1 f2) [0,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f3 := f2.set 1 (some [[9]])
  have h3 : Trace HammingOne (table 1 f2) [0,9] (table 1 f3) [1,9] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 1 f3) [1,9] (table 1 f4) [1,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f5 := f4.set 2 (some [[8]])
  have h5 : Trace HammingOne (table 1 f4) [1,8] (table 1 f5) [2,8] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 1 f5) [2,8] (table 1 f6) [2,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f7 := f6.set 3 (some [[9]])
  have h7 : Trace HammingOne (table 1 f6) [2,9] (table 1 f7) [3,9] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 1 f7) [3,9] (table 1 f8) [3,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f9 := f8.set 4 (some [[8]])
  have h9 : Trace HammingOne (table 1 f8) [3,8] (table 1 f9) [4,8] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 1 f9) [4,8] (table 1 f10) [4,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f11 := f10.set 5 (some [[9]])
  have h11 : Trace HammingOne (table 1 f10) [4,9] (table 1 f11) [5,9] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 1 f11) [5,9] (table 1 f12) [5,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f13 := f12.set 6 (some [[8]])
  have h13 : Trace HammingOne (table 1 f12) [5,8] (table 1 f13) [6,8] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 1 f13) [6,8] (table 1 f14) [6,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f15 := f14.set 7 (some [[9]])
  have h15 : Trace HammingOne (table 1 f14) [6,9] (table 1 f15) [7,9] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 1 f15) [7,9] (table 1 f16) [7,8] 9 := by
    exact checkedBlock [[9]] bcert1
  let f17 := f16.set 8 (some [[8]])
  have h17 : Trace HammingOne (table 1 f16) [7,8] (table 1 f17) [8,8] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 1 f17) [8,8] (table 1 f18) [8,9] 9 := by
    exact checkedBlock [[8]] bcert2
  let f19 := f18.set 9 (some [[9],[8],[2],[4],[5],[6],[7]])
  have h19 : Trace HammingOne (table 1 f18) [8,9] (table 1 f19) [9,9] 1 :=
    checkedMove [[8],[2],[4],[5],[6],[7]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 1 f19) [9,9] (table 1 f20) [9,3] 3 := by
    exact checkedBlock [[9],[8],[2],[4],[5],[6],[7]] bcert112
  have hfull : table 1 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert114 : Trace HammingOne (starts 3 0 [[9,9,7],[9,9,2],[9,9,4],[9,9,5],[9,9,6]]) [9,9,7] Set.univ [9,9,3] 995 := by
  let f0 := initFields 0 [[9,9,7],[9,9,2],[9,9,4],[9,9,5],[9,9,6]]
  rw [← init_eq 2 0 [[9,9,7],[9,9,2],[9,9,4],[9,9,5],[9,9,6]]]
  let f1 := f0.set 0 (some [[9,7]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,7] (table 2 f1) [0,9,7] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,7] (table 2 f2) [0,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 2 f5) [2,9,7] (table 2 f6) [2,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f7 := f6.set 3 (some [[9,8]])
  have h7 : Trace HammingOne (table 2 f6) [2,9,8] (table 2 f7) [3,9,8] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 2 f7) [3,9,8] (table 2 f8) [3,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f9 := f8.set 4 (some [[9,7]])
  have h9 : Trace HammingOne (table 2 f8) [3,9,7] (table 2 f9) [4,9,7] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 2 f9) [4,9,7] (table 2 f10) [4,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f11 := f10.set 5 (some [[9,8]])
  have h11 : Trace HammingOne (table 2 f10) [4,9,8] (table 2 f11) [5,9,8] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 2 f11) [5,9,8] (table 2 f12) [5,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f13 := f12.set 6 (some [[9,7]])
  have h13 : Trace HammingOne (table 2 f12) [5,9,7] (table 2 f13) [6,9,7] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 2 f13) [6,9,7] (table 2 f14) [6,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f15 := f14.set 7 (some [[9,8]])
  have h15 : Trace HammingOne (table 2 f14) [6,9,8] (table 2 f15) [7,9,8] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 2 f15) [7,9,8] (table 2 f16) [7,9,7] 99 := by
    exact checkedBlock [[9,8]] bcert5
  let f17 := f16.set 8 (some [[9,7]])
  have h17 : Trace HammingOne (table 2 f16) [7,9,7] (table 2 f17) [8,9,7] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 2 f17) [8,9,7] (table 2 f18) [8,9,8] 99 := by
    exact checkedBlock [[9,7]] bcert8
  let f19 := f18.set 9 (some [[9,8],[9,7],[9,2],[9,4],[9,5],[9,6]])
  have h19 : Trace HammingOne (table 2 f18) [8,9,8] (table 2 f19) [9,9,8] 1 :=
    checkedMove [[9,7],[9,2],[9,4],[9,5],[9,6]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 2 f19) [9,9,8] (table 2 f20) [9,9,3] 94 := by
    exact checkedBlock [[9,8],[9,7],[9,2],[9,4],[9,5],[9,6]] bcert113
  have hfull : table 2 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert115 : Trace HammingOne (starts 4 0 [[9,9,9,6],[9,9,9,2],[9,9,9,4],[9,9,9,5]]) [9,9,9,6] Set.univ [9,9,9,3] 9996 := by
  let f0 := initFields 0 [[9,9,9,6],[9,9,9,2],[9,9,9,4],[9,9,9,5]]
  rw [← init_eq 3 0 [[9,9,9,6],[9,9,9,2],[9,9,9,4],[9,9,9,5]]]
  let f1 := f0.set 0 (some [[9,9,6]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,6] (table 3 f1) [0,9,9,6] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 3 f1) [0,9,9,6] (table 3 f2) [0,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f3 := f2.set 1 (some [[9,9,7]])
  have h3 : Trace HammingOne (table 3 f2) [0,9,9,7] (table 3 f3) [1,9,9,7] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 3 f3) [1,9,9,7] (table 3 f4) [1,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f5 := f4.set 2 (some [[9,9,6]])
  have h5 : Trace HammingOne (table 3 f4) [1,9,9,6] (table 3 f5) [2,9,9,6] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 3 f5) [2,9,9,6] (table 3 f6) [2,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f7 := f6.set 3 (some [[9,9,7]])
  have h7 : Trace HammingOne (table 3 f6) [2,9,9,7] (table 3 f7) [3,9,9,7] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 3 f7) [3,9,9,7] (table 3 f8) [3,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f9 := f8.set 4 (some [[9,9,6]])
  have h9 : Trace HammingOne (table 3 f8) [3,9,9,6] (table 3 f9) [4,9,9,6] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 3 f9) [4,9,9,6] (table 3 f10) [4,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f11 := f10.set 5 (some [[9,9,7]])
  have h11 : Trace HammingOne (table 3 f10) [4,9,9,7] (table 3 f11) [5,9,9,7] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 3 f11) [5,9,9,7] (table 3 f12) [5,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f13 := f12.set 6 (some [[9,9,6]])
  have h13 : Trace HammingOne (table 3 f12) [5,9,9,6] (table 3 f13) [6,9,9,6] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 3 f13) [6,9,9,6] (table 3 f14) [6,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f15 := f14.set 7 (some [[9,9,7]])
  have h15 : Trace HammingOne (table 3 f14) [6,9,9,7] (table 3 f15) [7,9,9,7] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 3 f15) [7,9,9,7] (table 3 f16) [7,9,9,6] 999 := by
    exact checkedBlock [[9,9,7]] bcert12
  let f17 := f16.set 8 (some [[9,9,6]])
  have h17 : Trace HammingOne (table 3 f16) [7,9,9,6] (table 3 f17) [8,9,9,6] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 3 f17) [8,9,9,6] (table 3 f18) [8,9,9,7] 999 := by
    exact checkedBlock [[9,9,6]] bcert18
  let f19 := f18.set 9 (some [[9,9,7],[9,9,6],[9,9,2],[9,9,4],[9,9,5]])
  have h19 : Trace HammingOne (table 3 f18) [8,9,9,7] (table 3 f19) [9,9,9,7] 1 :=
    checkedMove [[9,9,6],[9,9,2],[9,9,4],[9,9,5]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 3 f19) [9,9,9,7] (table 3 f20) [9,9,9,3] 995 := by
    exact checkedBlock [[9,9,7],[9,9,6],[9,9,2],[9,9,4],[9,9,5]] bcert114
  have hfull : table 3 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert116 : Trace HammingOne (starts 5 0 [[9,9,9,9,5],[9,9,9,9,2],[9,9,9,9,4]]) [9,9,9,9,5] Set.univ [9,9,9,9,3] 99997 := by
  let f0 := initFields 0 [[9,9,9,9,5],[9,9,9,9,2],[9,9,9,9,4]]
  rw [← init_eq 4 0 [[9,9,9,9,5],[9,9,9,9,2],[9,9,9,9,4]]]
  let f1 := f0.set 0 (some [[9,9,9,5]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,5] (table 4 f1) [0,9,9,9,5] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 4 f1) [0,9,9,9,5] (table 4 f2) [0,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f3 := f2.set 1 (some [[9,9,9,6]])
  have h3 : Trace HammingOne (table 4 f2) [0,9,9,9,6] (table 4 f3) [1,9,9,9,6] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 4 f3) [1,9,9,9,6] (table 4 f4) [1,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f5 := f4.set 2 (some [[9,9,9,5]])
  have h5 : Trace HammingOne (table 4 f4) [1,9,9,9,5] (table 4 f5) [2,9,9,9,5] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 4 f5) [2,9,9,9,5] (table 4 f6) [2,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f7 := f6.set 3 (some [[9,9,9,6]])
  have h7 : Trace HammingOne (table 4 f6) [2,9,9,9,6] (table 4 f7) [3,9,9,9,6] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 4 f7) [3,9,9,9,6] (table 4 f8) [3,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f9 := f8.set 4 (some [[9,9,9,5]])
  have h9 : Trace HammingOne (table 4 f8) [3,9,9,9,5] (table 4 f9) [4,9,9,9,5] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 4 f9) [4,9,9,9,5] (table 4 f10) [4,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f11 := f10.set 5 (some [[9,9,9,6]])
  have h11 : Trace HammingOne (table 4 f10) [4,9,9,9,6] (table 4 f11) [5,9,9,9,6] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 4 f11) [5,9,9,9,6] (table 4 f12) [5,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f13 := f12.set 6 (some [[9,9,9,5]])
  have h13 : Trace HammingOne (table 4 f12) [5,9,9,9,5] (table 4 f13) [6,9,9,9,5] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 4 f13) [6,9,9,9,5] (table 4 f14) [6,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f15 := f14.set 7 (some [[9,9,9,6]])
  have h15 : Trace HammingOne (table 4 f14) [6,9,9,9,6] (table 4 f15) [7,9,9,9,6] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 4 f15) [7,9,9,9,6] (table 4 f16) [7,9,9,9,5] 9999 := by
    exact checkedBlock [[9,9,9,6]] bcert23
  let f17 := f16.set 8 (some [[9,9,9,5]])
  have h17 : Trace HammingOne (table 4 f16) [7,9,9,9,5] (table 4 f17) [8,9,9,9,5] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 4 f17) [8,9,9,9,5] (table 4 f18) [8,9,9,9,6] 9999 := by
    exact checkedBlock [[9,9,9,5]] bcert33
  let f19 := f18.set 9 (some [[9,9,9,6],[9,9,9,5],[9,9,9,2],[9,9,9,4]])
  have h19 : Trace HammingOne (table 4 f18) [8,9,9,9,6] (table 4 f19) [9,9,9,9,6] 1 :=
    checkedMove [[9,9,9,5],[9,9,9,2],[9,9,9,4]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 4 f19) [9,9,9,9,6] (table 4 f20) [9,9,9,9,3] 9996 := by
    exact checkedBlock [[9,9,9,6],[9,9,9,5],[9,9,9,2],[9,9,9,4]] bcert115
  have hfull : table 4 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert117 : Trace HammingOne (starts 6 0 [[9,9,9,9,9,4],[9,9,9,9,9,2]]) [9,9,9,9,9,4] Set.univ [9,9,9,9,9,3] 999998 := by
  let f0 := initFields 0 [[9,9,9,9,9,4],[9,9,9,9,9,2]]
  rw [← init_eq 5 0 [[9,9,9,9,9,4],[9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,4]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,4] (table 5 f1) [0,9,9,9,9,4] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 5 f1) [0,9,9,9,9,4] (table 5 f2) [0,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f3 := f2.set 1 (some [[9,9,9,9,5]])
  have h3 : Trace HammingOne (table 5 f2) [0,9,9,9,9,5] (table 5 f3) [1,9,9,9,9,5] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 5 f3) [1,9,9,9,9,5] (table 5 f4) [1,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f5 := f4.set 2 (some [[9,9,9,9,4]])
  have h5 : Trace HammingOne (table 5 f4) [1,9,9,9,9,4] (table 5 f5) [2,9,9,9,9,4] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 5 f5) [2,9,9,9,9,4] (table 5 f6) [2,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f7 := f6.set 3 (some [[9,9,9,9,5]])
  have h7 : Trace HammingOne (table 5 f6) [2,9,9,9,9,5] (table 5 f7) [3,9,9,9,9,5] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 5 f7) [3,9,9,9,9,5] (table 5 f8) [3,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f9 := f8.set 4 (some [[9,9,9,9,4]])
  have h9 : Trace HammingOne (table 5 f8) [3,9,9,9,9,4] (table 5 f9) [4,9,9,9,9,4] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 5 f9) [4,9,9,9,9,4] (table 5 f10) [4,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f11 := f10.set 5 (some [[9,9,9,9,5]])
  have h11 : Trace HammingOne (table 5 f10) [4,9,9,9,9,5] (table 5 f11) [5,9,9,9,9,5] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 5 f11) [5,9,9,9,9,5] (table 5 f12) [5,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f13 := f12.set 6 (some [[9,9,9,9,4]])
  have h13 : Trace HammingOne (table 5 f12) [5,9,9,9,9,4] (table 5 f13) [6,9,9,9,9,4] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 5 f13) [6,9,9,9,9,4] (table 5 f14) [6,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f15 := f14.set 7 (some [[9,9,9,9,5]])
  have h15 : Trace HammingOne (table 5 f14) [6,9,9,9,9,5] (table 5 f15) [7,9,9,9,9,5] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 5 f15) [7,9,9,9,9,5] (table 5 f16) [7,9,9,9,9,4] 99999 := by
    exact checkedBlock [[9,9,9,9,5]] bcert39
  let f17 := f16.set 8 (some [[9,9,9,9,4]])
  have h17 : Trace HammingOne (table 5 f16) [7,9,9,9,9,4] (table 5 f17) [8,9,9,9,9,4] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 5 f17) [8,9,9,9,9,4] (table 5 f18) [8,9,9,9,9,5] 99999 := by
    exact checkedBlock [[9,9,9,9,4]] bcert54
  let f19 := f18.set 9 (some [[9,9,9,9,5],[9,9,9,9,4],[9,9,9,9,2]])
  have h19 : Trace HammingOne (table 5 f18) [8,9,9,9,9,5] (table 5 f19) [9,9,9,9,9,5] 1 :=
    checkedMove [[9,9,9,9,4],[9,9,9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 5 f19) [9,9,9,9,9,5] (table 5 f20) [9,9,9,9,9,3] 99997 := by
    exact checkedBlock [[9,9,9,9,5],[9,9,9,9,4],[9,9,9,9,2]] bcert116
  have hfull : table 5 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert118 : Trace HammingOne (starts 7 0 [[9,9,9,9,9,9,2]]) [9,9,9,9,9,9,2] Set.univ [9,9,9,9,9,9,3] 9999999 := by
  let f0 := initFields 0 [[9,9,9,9,9,9,2]]
  rw [← init_eq 6 0 [[9,9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,9,2]])
  have h1 : Trace HammingOne (table 6 f0) [9,9,9,9,9,9,2] (table 6 f1) [0,9,9,9,9,9,2] 1 :=
    checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 6 f1) [0,9,9,9,9,9,2] (table 6 f2) [0,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,2]] bcert111
  let f3 := f2.set 1 (some [[9,9,9,9,9,4]])
  have h3 : Trace HammingOne (table 6 f2) [0,9,9,9,9,9,4] (table 6 f3) [1,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 6 f3) [1,9,9,9,9,9,4] (table 6 f4) [1,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f5 := f4.set 2 (some [[9,9,9,9,9,3]])
  have h5 : Trace HammingOne (table 6 f4) [1,9,9,9,9,9,3] (table 6 f5) [2,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f6 := f5.set 2 none
  have h6 : Trace HammingOne (table 6 f5) [2,9,9,9,9,9,3] (table 6 f6) [2,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f7 := f6.set 3 (some [[9,9,9,9,9,4]])
  have h7 : Trace HammingOne (table 6 f6) [2,9,9,9,9,9,4] (table 6 f7) [3,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f8 := f7.set 3 none
  have h8 : Trace HammingOne (table 6 f7) [3,9,9,9,9,9,4] (table 6 f8) [3,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f9 := f8.set 4 (some [[9,9,9,9,9,3]])
  have h9 : Trace HammingOne (table 6 f8) [3,9,9,9,9,9,3] (table 6 f9) [4,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f10 := f9.set 4 none
  have h10 : Trace HammingOne (table 6 f9) [4,9,9,9,9,9,3] (table 6 f10) [4,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f11 := f10.set 5 (some [[9,9,9,9,9,4]])
  have h11 : Trace HammingOne (table 6 f10) [4,9,9,9,9,9,4] (table 6 f11) [5,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f12 := f11.set 5 none
  have h12 : Trace HammingOne (table 6 f11) [5,9,9,9,9,9,4] (table 6 f12) [5,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f13 := f12.set 6 (some [[9,9,9,9,9,3]])
  have h13 : Trace HammingOne (table 6 f12) [5,9,9,9,9,9,3] (table 6 f13) [6,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f14 := f13.set 6 none
  have h14 : Trace HammingOne (table 6 f13) [6,9,9,9,9,9,3] (table 6 f14) [6,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f15 := f14.set 7 (some [[9,9,9,9,9,4]])
  have h15 : Trace HammingOne (table 6 f14) [6,9,9,9,9,9,4] (table 6 f15) [7,9,9,9,9,9,4] 1 :=
    checkedMove []
  let f16 := f15.set 7 none
  have h16 : Trace HammingOne (table 6 f15) [7,9,9,9,9,9,4] (table 6 f16) [7,9,9,9,9,9,3] 999999 := by
    exact checkedBlock [[9,9,9,9,9,4]] bcert61
  let f17 := f16.set 8 (some [[9,9,9,9,9,3]])
  have h17 : Trace HammingOne (table 6 f16) [7,9,9,9,9,9,3] (table 6 f17) [8,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f18 := f17.set 8 none
  have h18 : Trace HammingOne (table 6 f17) [8,9,9,9,9,9,3] (table 6 f18) [8,9,9,9,9,9,4] 999999 := by
    exact checkedBlock [[9,9,9,9,9,3]] bcert82
  let f19 := f18.set 9 (some [[9,9,9,9,9,4],[9,9,9,9,9,2]])
  have h19 : Trace HammingOne (table 6 f18) [8,9,9,9,9,9,4] (table 6 f19) [9,9,9,9,9,9,4] 1 :=
    checkedMove [[9,9,9,9,9,2]]
  let f20 := f19.set 9 none
  have h20 : Trace HammingOne (table 6 f19) [9,9,9,9,9,9,4] (table 6 f20) [9,9,9,9,9,9,3] 999998 := by
    exact checkedBlock [[9,9,9,9,9,4],[9,9,9,9,9,2]] bcert117
  have hfull : table 6 f20 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17 |>.trans h18 |>.trans h19 |>.trans h20

private theorem bcert119 : Trace HammingOne (starts 8 1 [[1,9,9,9,9,9,9,3]]) [1,9,9,9,9,9,9,3] Set.univ [9,9,9,9,9,9,9,2] 89999999 := by
  let f0 := initFields 1 [[1,9,9,9,9,9,9,3]]
  rw [← init_eq 7 1 [[1,9,9,9,9,9,9,3]]]
  let f1 := f0.set 1 none
  have h1 : Trace HammingOne (table 7 f0) [1,9,9,9,9,9,9,3] (table 7 f1) [1,9,9,9,9,9,9,2] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,3]] bcert90
  let f2 := f1.set 2 (some [[9,9,9,9,9,9,2]])
  have h2 : Trace HammingOne (table 7 f1) [1,9,9,9,9,9,9,2] (table 7 f2) [2,9,9,9,9,9,9,2] 1 :=
    checkedMove []
  let f3 := f2.set 2 none
  have h3 : Trace HammingOne (table 7 f2) [2,9,9,9,9,9,9,2] (table 7 f3) [2,9,9,9,9,9,9,3] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,2]] bcert118
  let f4 := f3.set 3 (some [[9,9,9,9,9,9,3]])
  have h4 : Trace HammingOne (table 7 f3) [2,9,9,9,9,9,9,3] (table 7 f4) [3,9,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f5 := f4.set 3 none
  have h5 : Trace HammingOne (table 7 f4) [3,9,9,9,9,9,9,3] (table 7 f5) [3,9,9,9,9,9,9,2] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,3]] bcert90
  let f6 := f5.set 4 (some [[9,9,9,9,9,9,2]])
  have h6 : Trace HammingOne (table 7 f5) [3,9,9,9,9,9,9,2] (table 7 f6) [4,9,9,9,9,9,9,2] 1 :=
    checkedMove []
  let f7 := f6.set 4 none
  have h7 : Trace HammingOne (table 7 f6) [4,9,9,9,9,9,9,2] (table 7 f7) [4,9,9,9,9,9,9,3] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,2]] bcert118
  let f8 := f7.set 5 (some [[9,9,9,9,9,9,3]])
  have h8 : Trace HammingOne (table 7 f7) [4,9,9,9,9,9,9,3] (table 7 f8) [5,9,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f9 := f8.set 5 none
  have h9 : Trace HammingOne (table 7 f8) [5,9,9,9,9,9,9,3] (table 7 f9) [5,9,9,9,9,9,9,2] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,3]] bcert90
  let f10 := f9.set 6 (some [[9,9,9,9,9,9,2]])
  have h10 : Trace HammingOne (table 7 f9) [5,9,9,9,9,9,9,2] (table 7 f10) [6,9,9,9,9,9,9,2] 1 :=
    checkedMove []
  let f11 := f10.set 6 none
  have h11 : Trace HammingOne (table 7 f10) [6,9,9,9,9,9,9,2] (table 7 f11) [6,9,9,9,9,9,9,3] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,2]] bcert118
  let f12 := f11.set 7 (some [[9,9,9,9,9,9,3]])
  have h12 : Trace HammingOne (table 7 f11) [6,9,9,9,9,9,9,3] (table 7 f12) [7,9,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f13 := f12.set 7 none
  have h13 : Trace HammingOne (table 7 f12) [7,9,9,9,9,9,9,3] (table 7 f13) [7,9,9,9,9,9,9,2] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,3]] bcert90
  let f14 := f13.set 8 (some [[9,9,9,9,9,9,2]])
  have h14 : Trace HammingOne (table 7 f13) [7,9,9,9,9,9,9,2] (table 7 f14) [8,9,9,9,9,9,9,2] 1 :=
    checkedMove []
  let f15 := f14.set 8 none
  have h15 : Trace HammingOne (table 7 f14) [8,9,9,9,9,9,9,2] (table 7 f15) [8,9,9,9,9,9,9,3] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,2]] bcert118
  let f16 := f15.set 9 (some [[9,9,9,9,9,9,3]])
  have h16 : Trace HammingOne (table 7 f15) [8,9,9,9,9,9,9,3] (table 7 f16) [9,9,9,9,9,9,9,3] 1 :=
    checkedMove []
  let f17 := f16.set 9 none
  have h17 : Trace HammingOne (table 7 f16) [9,9,9,9,9,9,9,3] (table 7 f17) [9,9,9,9,9,9,9,2] 9999999 := by
    exact checkedBlock [[9,9,9,9,9,9,3]] bcert90
  have hfull : table 7 f17 = Set.univ := fullTable (by decide)
  rw [←hfull]
  exact h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13 |>.trans h14 |>.trans h15 |>.trans h16 |>.trans h17

theorem block1 : Trace HammingOne (starts 1 0 [[0]]) [0] Set.univ [9] 9 := bcert0

theorem block2 : Trace HammingOne (starts 2 1 [[1,9]]) [1,9] Set.univ [9,8] 89 := bcert3

theorem block3 : Trace HammingOne (starts 3 1 [[1,9,8]]) [1,9,8] Set.univ [9,9,7] 899 := bcert9

theorem block4 : Trace HammingOne (starts 4 1 [[1,9,9,7]]) [1,9,9,7] Set.univ [9,9,9,6] 8999 := bcert19

theorem block5 : Trace HammingOne (starts 5 1 [[1,9,9,9,6]]) [1,9,9,9,6] Set.univ [9,9,9,9,5] 89999 := bcert34

theorem block6 : Trace HammingOne (starts 6 1 [[1,9,9,9,9,5]]) [1,9,9,9,9,5] Set.univ [9,9,9,9,9,4] 899999 := bcert55

theorem block7 : Trace HammingOne (starts 7 1 [[1,9,9,9,9,9,4]]) [1,9,9,9,9,9,4] Set.univ [9,9,9,9,9,9,3] 8999999 := bcert83

theorem block8 : Trace HammingOne (starts 8 1 [[1,9,9,9,9,9,9,3]]) [1,9,9,9,9,9,9,3] Set.univ [9,9,9,9,9,9,9,2] 89999999 := bcert119

end A118767Cert

namespace A118767Cert

/-- Lift a suffix run that stops before the current leading-digit fiber is full. -/
theorem partialFiber {d i : ℕ} {f : Fibers} {x y : Word} {n : ℕ} {expected : List Word}
    (holes : List Word) (seg : ∃ t, Trace HammingOne (starts d 0 expected) x t y n)
    (hget : f[i]?.join = some holes := by decide)
    (hlow : ∀ j < i, f[j]?.join = none := by decide)
    (hperm : expected.toFinset = holes.toFinset := by decide) :
    ∃ t, Trace HammingOne (table d f) (i::x) t (i::y) n := by
  obtain ⟨t,hseg⟩ := seg
  rw [starts_zero, sparse_congr (d := d) hperm] at hseg
  have h := liftRun (fullLower d i f hlow) hseg
  have hf := frame_self d i f
  rw [hget] at hf
  change frame i _ (sparse d holes) = _ at hf
  rw [hf] at h
  exact ⟨_,h⟩

end A118767Cert

namespace A118767Cert

private theorem partialBlock0 : ∃ t, Trace HammingOne (starts 2 0 [[9,7]]) [9,7] t [0,7] 1 := by
  let f0 := initFields 0 [[9,7]]
  rw [← init_eq 1 0 [[9,7]]]
  let f1 := f0.set 0 (some [[7]])
  have h1 : Trace HammingOne (table 1 f0) [9,7] (table 1 f1) [0,7] 1 := checkedMove []
  exact ⟨_, h1⟩

private theorem partialBlock1 : ∃ t, Trace HammingOne (starts 3 0 [[9,9,2]]) [9,9,2] t [2,0,7] 202 := by
  let f0 := initFields 0 [[9,9,2]]
  rw [← init_eq 2 0 [[9,9,2]]]
  let f1 := f0.set 0 (some [[9,2]])
  have h1 : Trace HammingOne (table 2 f0) [9,9,2] (table 2 f1) [0,9,2] 1 := checkedMove []
  let f2 := f1.set 0 none
  have h2 : Trace HammingOne (table 2 f1) [0,9,2] (table 2 f2) [0,9,8] 99 := checkedBlock [[9,2]] bcert93
  let f3 := f2.set 1 (some [[9,8]])
  have h3 : Trace HammingOne (table 2 f2) [0,9,8] (table 2 f3) [1,9,8] 1 := checkedMove []
  let f4 := f3.set 1 none
  have h4 : Trace HammingOne (table 2 f3) [1,9,8] (table 2 f4) [1,9,7] 99 := checkedBlock [[9,8]] bcert5
  let f5 := f4.set 2 (some [[9,7]])
  have h5 : Trace HammingOne (table 2 f4) [1,9,7] (table 2 f5) [2,9,7] 1 := checkedMove []
  obtain ⟨final, h6⟩ : ∃ t, Trace HammingOne (table 2 f5) [2,9,7] t [2,0,7] 1 :=
    partialFiber [[9,7]] partialBlock0
  exact ⟨_, h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6⟩

private theorem partialBlock2 : ∃ t, Trace HammingOne (starts 4 0 [[9,9,9,2]]) [9,9,9,2] t [0,2,0,7] 203 := by
  let f0 := initFields 0 [[9,9,9,2]]
  rw [← init_eq 3 0 [[9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,2]])
  have h1 : Trace HammingOne (table 3 f0) [9,9,9,2] (table 3 f1) [0,9,9,2] 1 := checkedMove []
  obtain ⟨final, h2⟩ : ∃ t, Trace HammingOne (table 3 f1) [0,9,9,2] t [0,2,0,7] 202 :=
    partialFiber [[9,9,2]] partialBlock1
  exact ⟨_, h1 |>.trans h2⟩

private theorem partialBlock3 : ∃ t, Trace HammingOne (starts 5 0 [[9,9,9,9,2]]) [9,9,9,9,2] t [0,0,2,0,7] 204 := by
  let f0 := initFields 0 [[9,9,9,9,2]]
  rw [← init_eq 4 0 [[9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,2]])
  have h1 : Trace HammingOne (table 4 f0) [9,9,9,9,2] (table 4 f1) [0,9,9,9,2] 1 := checkedMove []
  obtain ⟨final, h2⟩ : ∃ t, Trace HammingOne (table 4 f1) [0,9,9,9,2] t [0,0,2,0,7] 203 :=
    partialFiber [[9,9,9,2]] partialBlock2
  exact ⟨_, h1 |>.trans h2⟩

private theorem partialBlock4 : ∃ t, Trace HammingOne (starts 6 0 [[9,9,9,9,9,2]]) [9,9,9,9,9,2] t [0,0,0,2,0,7] 205 := by
  let f0 := initFields 0 [[9,9,9,9,9,2]]
  rw [← init_eq 5 0 [[9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,2]])
  have h1 : Trace HammingOne (table 5 f0) [9,9,9,9,9,2] (table 5 f1) [0,9,9,9,9,2] 1 := checkedMove []
  obtain ⟨final, h2⟩ : ∃ t, Trace HammingOne (table 5 f1) [0,9,9,9,9,2] t [0,0,0,2,0,7] 204 :=
    partialFiber [[9,9,9,9,2]] partialBlock3
  exact ⟨_, h1 |>.trans h2⟩

private theorem partialBlock5 : ∃ t, Trace HammingOne (starts 7 0 [[9,9,9,9,9,9,2]]) [9,9,9,9,9,9,2] t [0,0,0,0,2,0,7] 206 := by
  let f0 := initFields 0 [[9,9,9,9,9,9,2]]
  rw [← init_eq 6 0 [[9,9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,9,2]])
  have h1 : Trace HammingOne (table 6 f0) [9,9,9,9,9,9,2] (table 6 f1) [0,9,9,9,9,9,2] 1 := checkedMove []
  obtain ⟨final, h2⟩ : ∃ t, Trace HammingOne (table 6 f1) [0,9,9,9,9,9,2] t [0,0,0,0,2,0,7] 205 :=
    partialFiber [[9,9,9,9,9,2]] partialBlock4
  exact ⟨_, h1 |>.trans h2⟩

private theorem partialBlock6 : ∃ t, Trace HammingOne (starts 8 0 [[9,9,9,9,9,9,9,2]]) [9,9,9,9,9,9,9,2] t [0,0,0,0,0,2,0,7] 207 := by
  let f0 := initFields 0 [[9,9,9,9,9,9,9,2]]
  rw [← init_eq 7 0 [[9,9,9,9,9,9,9,2]]]
  let f1 := f0.set 0 (some [[9,9,9,9,9,9,2]])
  have h1 : Trace HammingOne (table 7 f0) [9,9,9,9,9,9,9,2] (table 7 f1) [0,9,9,9,9,9,9,2] 1 := checkedMove []
  obtain ⟨final, h2⟩ : ∃ t, Trace HammingOne (table 7 f1) [0,9,9,9,9,9,9,2] t [0,0,0,0,0,2,0,7] 206 :=
    partialFiber [[9,9,9,9,9,9,2]] partialBlock5
  exact ⟨_, h1 |>.trans h2⟩

private theorem partialBlock7 : ∃ t, Trace HammingOne (starts 9 1 [[1,9,9,9,9,9,9,9,2]]) [1,9,9,9,9,9,9,9,2] t [1,0,0,0,0,0,2,0,7] 207 := by
  let f0 := initFields 1 [[1,9,9,9,9,9,9,9,2]]
  rw [← init_eq 8 1 [[1,9,9,9,9,9,9,9,2]]]
  obtain ⟨final, h1⟩ : ∃ t, Trace HammingOne (table 8 f0) [1,9,9,9,9,9,9,9,2] t [1,0,0,0,0,0,2,0,7] 207 :=
    partialFiber [[9,9,9,9,9,9,9,2]] partialBlock6
  exact ⟨_, h1⟩

theorem block9partial : ∃ t, Trace HammingOne (starts 9 1 [[1,9,9,9,9,9,9,9,2]]) [1,9,9,9,9,9,9,9,2] t [1,0,0,0,0,0,2,0,7] 207 := partialBlock7

end A118767Cert

namespace A118767Cert

open OMA.S_oeis_a118767

/-- A complete history up to an index, together with its last value and its used numbers. -/
def PrefixAt (n : ℕ) (seen : Set ℕ) (x : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, GreedyPrefix a n ∧ a n = x ∧
    ∀ k : ℕ, k ∈ seen ↔ ∃ i ≤ n, a i = k

lemma prefix_zero : PrefixAt 0 {0} 0 := by
  refine ⟨fun _ => 0, ⟨rfl, by simp⟩, rfl, ?_⟩
  intro k
  simp [eq_comm]

lemma prefix_extend {n x y : ℕ} {seen : Set ℕ}
    (h : PrefixAt n seen x)
    (step : IsLeast {z : ℕ | z ∉ seen ∧ OneEdit (decimalDigits x) (decimalDigits z)} y) :
    PrefixAt (n+1) (insert y seen) y := by
  obtain ⟨a, ⟨ha0, ha⟩, hlast, hseen⟩ := h
  let b (i : ℕ) := if i ≤ n then a i else y
  have bold (i : ℕ) (hi : i ≤ n) : b i = a i := if_pos hi
  have bend : b (n + 1) = y := if_neg (by omega)
  refine ⟨b, ⟨(bold 0 (by omega)).trans ha0, ?_⟩, bend, ?_⟩
  · intro j hj
    by_cases eq : j = n
    · subst j
      rw [bend, bold n le_rfl, hlast]
      have same : {k : ℕ | (∀ i ≤ n, b i ≠ k) ∧ OneEdit (decimalDigits x) (decimalDigits k)}
          = {k : ℕ | k ∉ seen ∧ OneEdit (decimalDigits x) (decimalDigits k)} := by
        ext k
        simp only [Set.mem_ofPred_eq, hseen, not_exists, not_and]
        constructor
        · rintro ⟨unused, he⟩
          exact ⟨fun i hi => by simpa only [← bold i hi] using unused i hi, he⟩
        · rintro ⟨unused, he⟩
          exact ⟨fun i hi => by simpa only [bold i hi] using unused i hi, he⟩
      rw [same]
      exact step
    · have hj' : j < n := by omega
      rw [bold _ (by omega), bold _ (by omega)]
      convert ha j hj' using 1
      ext k
      simp only [Set.mem_ofPred_eq]
      exact and_congr_left fun _ => forall_congr' fun i => forall_congr' fun hi => by
        rw [bold i (by omega)]
  · intro k
    constructor
    · rintro (rfl | old)
      · exact ⟨n+1, le_rfl, bend⟩
      · obtain ⟨i, hi, hk⟩ := (hseen k).mp old
        exact ⟨i, by omega, (bold i hi).trans hk⟩
    · rintro ⟨i, hi, hk⟩
      by_cases hn : i ≤ n
      · exact Or.inr ((hseen k).mpr ⟨i, hn, (bold i hn).symm.trans hk⟩)
      · have heq : i = n+1 := by omega
        exact Or.inl (hk.symm.trans (heq ▸ bend))

lemma prefix_of_trace {s t : Set ℕ} {x y steps : ℕ}
    (h : Trace (fun v w => OneEdit (decimalDigits v) (decimalDigits w)) s x t y steps)
    {n : ℕ} (init : PrefixAt n s x) : PrefixAt (n + steps) t y := by
  induction h generalizing n with
  | refl => simpa using init
  | step h => exact prefix_extend init h
  | trans _ _ ih₁ ih₂ => simpa only [Nat.add_assoc] using ih₂ (ih₁ init)

lemma solution_of_trace {s : Set ℕ}
    (h : Trace (fun v w => OneEdit (decimalDigits v) (decimalDigits w))
      {0} 0 s 100000207 100000207) : type_of% @OMA.S_oeis_a118767.main := by
  obtain ⟨a, ha, hx, _⟩ := prefix_of_trace h prefix_zero
  exact ⟨100000207, by decide, a, ha, hx⟩

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

private def widthStart (d : ℕ) := if d = 1 then 0 else 10^(d-1)

private lemma shorter_decimal_iff {n d : ℕ} (hd : 0 < d) :
    (decimalDigits n).length < d ↔ n < widthStart d := by
  by_cases h : d = 1
  · subst d
    have hpos := List.length_pos_iff.mpr (decimalDigits_nonempty n)
    rw [show widthStart 1 = 0 by decide]
    omega
  · have hp : 0 < d - 1 := by omega
    have lim := decimalDigits_length_le_iff (n := n) hp
    simpa only [widthStart, if_neg h] using
      (show (decimalDigits n).length < d ↔ n < 10^(d-1) by omega)

private lemma initial_digit_allowed {n d : ℕ} (hs : (decimalDigits n).length = d) :
    (if d = 1 then 0 else 1) ≤ (decimalDigits n).headD 0 := by
  by_cases hd : d = 1
  · simp [hd]
  · have hn : n ≠ 0 := by
      intro h
      subst n
      simp [decimalDigits] at hs
      omega
    cases he : decimalDigits n with
    | nil => exact (decimalDigits_nonempty n he).elim
    | cons a xs =>
      have hp := decimalDigits_head_pos hn he
      rw [if_neg hd]
      exact hp

theorem numSeen_starts {d x : ℕ} (hd : 0 < d) (hx : (decimalDigits x).length = d) :
    numSeen d (starts d (if d = 1 then 0 else 1) [decimalDigits x]) =
      Set.Iio (widthStart d) ∪ {x} := by
  ext n
  change ((decimalDigits n).length < d ∨
      (decimalDigits n).length = d ∧ decimalDigits n ∈ starts d _ [decimalDigits x]) ↔
    n < widthStart d ∨ n = x
  rw [shorter_decimal_iff hd]
  apply or_congr_right
  constructor
  · rintro ⟨hlen, hm⟩
    have hv : wordValid d (decimalDigits n) := ⟨hlen, digits_valid n⟩
    have hlo := initial_digit_allowed hlen
    have he : decimalDigits n = decimalDigits x := by
      rcases hm with bad | bad | good
      · exact False.elim ((not_lt_of_ge hlo) bad)
      · exact False.elim (bad hv)
      · simpa using good
    simpa using congrArg decimalValue he
  · rintro rfl
    exact ⟨hx, Or.inr (Or.inr (by simp))⟩

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

private lemma remaining_canonical {d : ℕ} (hd : 0 < d) (holes : List Word) :
    ∀ z ∉ starts d (if d = 1 then 0 else 1) holes, CanonicalAt d z := by
  intro z hz
  have hv : wordValid d z := by
    by_contra hn
    exact hz (Or.inr (Or.inl hn))
  apply canonical_of_word hd hv.1 hv.2
  by_cases h : d = 1
  · exact Or.inl h
  · right
    have hh : ¬ z.headD 0 < (if d = 1 then 0 else 1) := fun bad => hz (Or.inl bad)
    rw [if_neg h] at hh
    omega

private lemma numericBlock {d x y n : ℕ} (hd : 0 < d) (hx : (decimalDigits x).length = d)
    (hb : Trace HammingOne (starts d (if d = 1 then 0 else 1) [decimalDigits x])
      (decimalDigits x) Set.univ (decimalDigits y) n) :
    Trace numberEdit (Set.Iio (widthStart d) ∪ {x}) x (Set.Iio (10^d)) y n := by
  have hc : CanonicalAt d (decimalDigits x) := ⟨hx, by rw [decimalValue_digits]⟩
  have h := liftTrace hd hb hc (remaining_canonical hd _)
  rw [numSeen_starts hd hx, decimalValue_digits, decimalValue_digits, numSeen_univ hd] at h
  exact h

end A118767Cert

namespace A118767Cert

open OMA.S_oeis_a118767

private lemma numericPartialBlock {d x y n : ℕ} (hd : 0 < d) (hx : (decimalDigits x).length = d)
    (hb : ∃ t, Trace HammingOne (starts d (if d = 1 then 0 else 1) [decimalDigits x])
      (decimalDigits x) t (decimalDigits y) n) :
    ∃ used, Trace numberEdit (Set.Iio (widthStart d) ∪ {x}) x used y n := by
  obtain ⟨t, ht⟩ := hb
  have hc : CanonicalAt d (decimalDigits x) := ⟨hx, by rw [decimalValue_digits]⟩
  have h := liftTrace hd ht hc (remaining_canonical hd _)
  rw [numSeen_starts hd hx, decimalValue_digits, decimalValue_digits] at h
  exact ⟨_, h⟩

theorem suffixTrace : ∃ used, Trace numberEdit (Set.Iio 100000000 ∪ {199999992})
    199999992 used 100000207 207 :=
  numericPartialBlock (d := 9) (x := 199999992) (y := 100000207) (n := 207)
    (by decide) (by decide) block9partial

end A118767Cert

namespace A118767Cert
open OMA.S_oeis_a118767

private lemma full_run : ∃ s, Trace numberEdit {0} 0 s 100000207 100000207 := by
  have w1 := numericBlock (d := 1) (x := 0) (y := 9) (n := 9) (by decide) (by decide) block1
  rw [show widthStart 1 = 0 by decide, show Set.Iio (0:ℕ) = ∅ by simp, Set.empty_union] at w1
  have b1 := boundaryTrace (d := 1) (a := 9) (xs := []) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b1
  have w2 := numericBlock (d := 2) (x := 19) (y := 98) (n := 89) (by decide) (by decide) block2
  have b2 := boundaryTrace (d := 2) (a := 9) (xs := [8]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b2
  have w3 := numericBlock (d := 3) (x := 198) (y := 997) (n := 899) (by decide) (by decide) block3
  have b3 := boundaryTrace (d := 3) (a := 9) (xs := [9,7]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b3
  have w4 := numericBlock (d := 4) (x := 1997) (y := 9996) (n := 8999) (by decide) (by decide) block4
  have b4 := boundaryTrace (d := 4) (a := 9) (xs := [9,9,6]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b4
  have w5 := numericBlock (d := 5) (x := 19996) (y := 99995) (n := 89999) (by decide) (by decide) block5
  have b5 := boundaryTrace (d := 5) (a := 9) (xs := [9,9,9,5]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b5
  have w6 := numericBlock (d := 6) (x := 199995) (y := 999994) (n := 899999) (by decide) (by decide) block6
  have b6 := boundaryTrace (d := 6) (a := 9) (xs := [9,9,9,9,4]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b6
  have w7 := numericBlock (d := 7) (x := 1999994) (y := 9999993) (n := 8999999) (by decide) (by decide) block7
  have b7 := boundaryTrace (d := 7) (a := 9) (xs := [9,9,9,9,9,3]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b7
  have w8 := numericBlock (d := 8) (x := 19999993) (y := 99999992) (n := 89999999) (by decide) (by decide) block8
  have b8 := boundaryTrace (d := 8) (a := 9) (xs := [9,9,9,9,9,9,2]) (by decide) ⟨by decide, by decide⟩
  rw [← Set.union_singleton] at b8
  obtain ⟨s, last⟩ := suffixTrace
  exact ⟨s, w1 |>.trans b1 |>.trans w2 |>.trans b2 |>.trans w3 |>.trans b3 |>.trans w4 |>.trans b4 |>.trans w5 |>.trans b5 |>.trans w6 |>.trans b6 |>.trans w7 |>.trans b7 |>.trans w8 |>.trans b8 |>.trans last⟩

end A118767Cert

theorem OMA.solution : type_of% @OMA.S_oeis_a118767.main := by
  obtain ⟨_, h⟩ := A118767Cert.full_run
  exact A118767Cert.solution_of_trace h
