import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1
/-!
# The two-colouring case with 111 and 124 red

Colouring the new point 217 red would give a colouring of 218 points with
no red three-term or blue fifteen-term arithmetic progression. The certificate
exhausts this possibility by splitting on a point's colour. Each terminal
branch produces a point forced to have both colours. The kernel checks the
explicit tree in blocks using bit-parallel unit propagation.

The propagation checker and the extension argument are adapted from the
merged sibling proof Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2, which credits
Michael Siebert for the original checker. This case uses its own decision tree.
-/
namespace OMA.W315ThirdCase

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def rejectBlock (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let st := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land st.1 st.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma rejectBlock_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectBlock N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectBlock at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma checkedBlock (g rounds h code : Nat) {s : Nat × Nat}
    (hclosed : rejectBlock 218 g rounds h code s = true := by as_aux_lemma => decide +kernel) :
    ClosedState 218 s := rejectBlock_sound (by decide) hclosed

def rootR : Nat := 0x2000000000000000000000010009000000000000000000000000000
def rootB : Nat := 0x4000006100000000000000000000000000
lemma initialRed : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel
lemma initialBlue : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 80
(br 131
(br 157
(br 158
(br 126
(checkedBlock 8 6 14 0x1324990951453c151a22c399fee72469294e2f9ec71a7d0a039bfd3257122212734c9ec488e705f2339a7c934a923127290e649a46ff0731ee46e352aec3fcde22e2bc56a2e46e1468af04592ae12b9c6399bc4242ba2d0a177234abfd62155232550e4a4a59699bc95174985c587a5ac72324a15e3ed85695c646f1266e34f87b27c53a2c5d5614589f2eca643d2622d665707b5d91645c9296394a2d261ec6f599942ec9e57d3ee320a96abe5866e879cd4acb)
(br 147
(checkedBlock 6 6 10 0x24d2b052a3c7360a7c64b8c7f90f48c47c153ebb1261772919e49a75ea1767b24c5da7e0a06792cf29f01cdc279aca467b1c2936a8931cc134f62b9fd4ab3)
(checkedBlock 7 6 12 0x27c92bb427c1ecbabb789c7053d459b54659764a6063c4d54b4769aa52ca56627c81a1c4f8871ed462b252cb56610ebf81a6e4a1aa7b21c5da7c609035f83e9228b41445a95962530f5143d4a53d8f54fcb5768d91d7c3565638c59867a2c52acdab0fb192904f99f0f599772bab827ebe5dc8e8a169a78bbaf86a9c69fadc8e5b431037a9293d495a06d5598d529684bed235f92909f78c1596e1)))
(br 150
(br 122
(checkedBlock 7 7 10 0x26e5d4a326e93ad80e6bfada4e4efb14a153474a91b8094713e950d53d926bf77acc4988d24c91a7ce62b7239484aacc8b8ef52cbf2ba4c5895f4d8acabf051274aac4e69f8d852a7c19c73389de936392349dfebb)
(br 146
(checkedBlock 8 6 12 0xb5409aa9fa087b2167e9bcb1b4d145d966778a3047256cb379ce17590babf6622c49f0465fa4d8ed7093b48bb2ceb22cc937781632339aec0e6b1b4b2dfb090a2ac4de2ecfb4f8b3d2ca3acefb998c7192870c756b3d461ccd5204cf599371aa76afc3ec63afefe35545b3c2c32eea426ca4ded2fd49a6c237631965dd9e1618e31ddecb2ee460b1c2d8efb0f6afa46bb0b99bc9b85823c2d0ecb39835cdec70ae63aec63b2c65bed262542ec734f8671bd2655039a7d769b0de08eb13d9fd66a5)
(br 152
(checkedBlock 6 7 9 0x3fe16cb1e285afc4d8efaa94ab32167794a5951b3fd2abb0a32c4ea2c47faed2a12abb1c663b2c7197663dd54afd1262c4fe21d9650d0b7f8439634996652d3f1b4dad4638b35285fdfd36d5)
(checkedBlock 7 7 15 0xff0ff67d94bcc144f9431672726d3282d14499667b8599834582a9442ee204f3a962cb1262524f51afc778cf4dacd323bcb3608b15a448d8e52cb165dc5fa24ca32cc9f2c56a246d52e2fd42c4f8a342c85ad4fd65bfe8a1df1b07b19d3e4387385b56b22ccef0bb4a8eafd848b310ee3196919c68d15b430b332cbb4a82ff718db2d0eef2b2a58ad58c2d4b55))))
(br 146
(br 126
(checkedBlock 7 6 11 0x1672313659a9485a7c85a4c31e1654ca9d2c58c0d3642546c912326caf5890512239a553e514258af61246730a2b9c59c8d6224eb1d860a675291749aec28d0e2669f0b151a1c7898e61ea693a58af28c4e54a2b658526a563a53051334f8abdd58749bc4de56c9f28a52eca24553b1875b4a4e6e1e263a7c4098ea51295890e55d5f6908b43a8e46cb)
(br 118
(checkedBlock 6 7 10 0xb3579ec28d928719e28d0e0cebb2fc51b3c2fe06874dd7c48e6621ce65d85dac566197372fd26ef15e2be365157f0b1465157727)
(br 166
(checkedBlock 7 6 10 0x28d0ec929681a7c398a5a7d760731f6369f59856b2c8dcdc849631eb738dafd26ef04fd92937d89ba96cf24d662cc59a7c5aa0a935dc9c52e6618e4eccc4cc63d8df673ac863c1435d774b3ecbf49c2c3d92b23cc73789b15a1ec6f0fe33a052ab316a56a8d9e196303634fdf733046cce39d1c9a3cacd3e52c46d9635d7e9517ed52d41ccf16587f0732aa2c9f90946d1e6d5fab526e1)
(checkedBlock 8 8 12 0x216a319eb31632320651b245f89117e59bee4e414a9bec6b9655a522bf85a4c5d89cbed161627ba6e060cb5897e6f17e3bd96871f64da7ce60aa6f1e26aa7cbf0734291627c9194a570711f48a2c9550cf9ca4f652a9bcfeb1598851f47399223cc7679d43e99e23c85649bc679928751878b2c3ed372a8f12ecdab1093d966ef710977a4e27efb5049fd55c2bf2a6938b2c6c3a95336a3c2fcfed570d2d26ad))))
(br 126
(checkedBlock 6 6 8 0xe13263e51d4118e2c451b2dfe1c70557ce6475521e6a88739c6597b5c6474baa8a547c3c4ff4a848cce9552aec48d4623ef14a92352b2eeb31)
(br 118
(checkedBlock 7 6 10 0x5f976f523646cbf23f75a191b77d54958bf2ec599774391d1448d7648d7e2eccb21ea287d1b4779366524c81a3612bfaaca446dde4cc5dd2e163bc324ad658cf598e75dc6eca0932ccbb8dbbc5f94b0933790ecb8dc2eab31)
(checkedBlock 7 6 10 0x91843c3c439771b9c87fa36e110f70a7662126ad2468d26e91ac491a6eb09031df1baaafe52f523624f651af614e5eb0514b998bf878b31674b16654d26bf8d91b283091094ce2e2ce3e166b126e931663bce149afcbb8dcc5ea1c31f0bf70c6d270cb12a2eccb46d563693ce60b4d))))))
(br 146
(br 133
(br 162
(checkedBlock 7 6 12 0x94afc2eec623657d2e8eb52c623caa8cb33caa81578484aa5554727ddc73619470eaaf30daa0bbb1c5d4b2d1266789b2bc24526bf6a92351c95ca5869d28e918911692ea541c261dde46a39d57efd1761674fa8e8745d23658bb126619d57eed)
(br 152
(checkedBlock 7 6 10 0x28e8dafcac963998b1ccea64ce8efb159999599cc8c2df33a68bf30c61b568f2d2a654ec62ce2fea663d8e4e22e5f6cf6396d0491aa63f451926c77084dab456d659e5bcbb1768315a33d3a63a8c3549d23ea6275165d87563a4e9b4b)
(checkedBlock 8 8 14 0x13948c4169a4cdda27cbf96d6455d3982933a5a4609b64845d53a0a4d7e5854d22f415a5869d17e24e962832d0c324d4b3982b1c4e55a7e8933f54b29b184e53363ab4ed123999059ca7499926618588eaad1231274b82a958f2dacb5c82a9e4b6964e6a6087569ae76d2c82ce4a5cb6b252c18f59b1bed2da6841a7c63aa617f5331d22931065fb0c5d9864386192767176fd82a9683271418d8b599933049afe37411065195965ce55a2473307319e0b3950491929a0b0c29682c7127a0afdfae1)))
(br 145
(br 112
(checkedBlock 6 6 11 0xad28c25612e96fd4f4de3f4f6b30a59c88b11612d6651d8c40abc4ac52d8e7a1fcbf2bea67b1163293940a1dfa116b106545a1d5acb2725152a0f695d15aa2de1d52b5f895d153940a55fac3)
(br 126
(checkedBlock 7 6 11 0x14a204733aaec3a8872942a9467540b2c13e45b1d964a5773112b257459494528ea2ca57614a31d624f9d45a54558ca4a585893f63a2a1d97092562564ac58ccf4745a741ccf62751612a7309d196528b95d157e1f4519d48514643947123634e54529516651622150e8292b262b1d4d453abc48485522ca3a2a0596c3)
(checkedBlock 7 7 11 0x3555e7b146870877d9962bd769f13951d459492925345768a2ca67a1ac4e54533a2c51d39516527b236a2bb42ee632d0379453d9165265cf6bec309f14796a52f5295663b49698e2c454d6399a8e87a2a9596ef)))
(br 97
(br 126
(checkedBlock 6 5 10 0xcba2c5d3f078a0b53419cf332a65868e58517384a3d168251c23c8b9ca8f5f39d6239c386c2788ed296535f9e8a2d055328b292521cc384ba8b0e675a2d1d7f2b)
(br 112
(checkedBlock 6 6 9 0x514acc9c5666e1aa63d660b33159af895d666e2f624ec7535f9411aa2829b9bcc09752b0182c6c7395916349d4e6e2c759159a2b56573d)
(br 147
(checkedBlock 5 6 7 0x7309d7b9eebe3249fc14add7d7f1b1672fccfa986acb53d15b378d52ad3446d37acbb6bf2b)
(br 84
(checkedBlock 7 7 11 0xd517eed266948bf4cc95d149593d999be9a4f437d368e51c998bf3ad345f87537ca5daf113d8b84d9d46f1eb3da684dbb47aa047b9be533729a0df530df4d9986393b33acc140d6565ee9b1da8b9ba7e4a46ad64564d62ee5af5958a2921ac9eb2d0ce3d85ac844dafd0221c7b414ba28b2128e4ed64b7ab70537d341228b598f74dbb6375f)
(checkedBlock 7 6 11 0x1da672c66f7b8a6decd7370ce368564a5ada8e670ca36b065a166471924f1ee6499c5f92c7b9bd3a28eb11413386f19e8ef776c6cac9ea3065a4b4a514a8f2b240ec6d59e82b24b33ac4564ce40afc5054d2b7592b33d359bd3a2ea13b63accb5db2b)))))
(br 103
(checkedBlock 7 7 10 0x42545b18ed8d84b566f595a6c5352b59895859c6c2ccf641cae974d2375f5dc9c9384a976966585a89182ace3616695c6c499660bab395d2c5a84a99c246365d59d8c5a95f337d865847ce5f6953567a2b2b1cdc2cc9332b2c14d5666e7f59c6c4e6c623e96999664cc13ea71b49bed5ae1)
(checkedBlock 7 7 12 0x2666592d3851b5990510930b453550646d675f11b56b85f620c27c82d4dfa2b5c2cb059ab57f1b13f5f96a4fc5fd2e7a4cc3fc6c4589e13e7ebf56bed274715a274ed5f92b46d76206bf266bb7e8fb46dc2e70e1514e65d8a0a96a2bf49e8a57eb8566384bb2a670a4c54c93779c2b38d8bf196d73f60717)))))
(br 122
(br 97
(br 112
(checkedBlock 6 6 8 0x46d2926e56e47451239cc1443c8786f82cce3e11658c3e564c4adc15378dd3499841dae3e95933056cf67d94ce6473d)
(br 84
(checkedBlock 7 6 10 0x4e482ca45fbb48f9058da624de534d21e2529b9b90f4145dc5e663546f43e5606f458f63544ece507291febb91cf45d89d3546ac843da56561dc8708627c9e1bc7521cce9b03bd6d367b8d86d1d43389e35daca6cfc31d26254eabb13948eb61444520487171909d4e21ab2141ca6872d)
(checkedBlock 7 7 12 0x46d291239894508791dd652ed24645a5612a94c8d773d046d0f75237692364597771a391b2ee522ec4f89f5d97d18594ddc94dc5175b91cb49086a8ff3565b21958770671deb64082fcea6721c9bd344384f92ccf2da39377690e362fc90a0c9c93d879058da424f457e37050c7afc865b0124257d478dcde869b)))
(br 93
(checkedBlock 8 6 11 0x14529a27273af87314339a565b1b2429494d4b636930e64cc5fd0d271710650c937d89ca5b4325727479430e24d91a4988d0ce934189396ccd8ecf24e1328f1fc2a4be7b24c8ba0e9652c9594641d7e5a083afc84399464194d4f8a6a7d27277dbfc529621163596139a5445a9c4e4484cf3d4b6be83468b32a4058d3e5257938539065746c9ea5aff13d256474a9cebe8d3d94349c1ae4eff27a8283b95c4f132553f89e9545d4694e4f41e86627a544b5454f4d68d389cd3f23)
(checkedBlock 8 8 12 0x25ad54f8af51426ea70f09b6acb52967833a6c82a5a9f252988ef96c5e3627c4f64e7094a9529c25ad54586b27e362972d3dbbe46b309e92643a6e8e14d498934057e6b17e8b8b84f443d54d645afe4645c98b8454cf64c53d45c3d9f030a1a5abf8d93d4b53e13649c84588ad136a527e42c77f8a5143968a524ed59ea7ca0a6250e5a3567a22c28b5b50c9ea5aa2d1d167129e52bf9194d4f458a8f2d11e3c9339ea731f27a4f559a1c8410656a6c5a95b4390ca59efb)))
(br 158
(br 106
(checkedBlock 8 6 12 0xfb0e393b0491a06bf117958fd91867a5a80a6e622964f8f72393841bec52d4549d9f2b0f72370acc1744188370c7d271521de475b3d9213f50324343131a3a421fae358c17c837e9c347a28a93840ce2fd1e8ab1bf6b72345864a5c83033a7cc942827d555f3ec853624e709e46b1c2ac9233588b1c2ac9e46b9b9c4484abb0f2d988e111f969aec622e919ae8a8324293a1f010ba20c592b848ce63ca7cd63d927246e137a5425c9628b474584aa8afd49c57916e13792712afd246e13dafe56c3)
(br 130
(checkedBlock 7 6 12 0x99b0c1775907edc68a70b2e67171634cc0ba955dd0d8630ccb70c7c61c9c0f6bb12a5293ecb7e9392ec4b5f627d965da35ae2fc4eb24295829f0d64f8f6b3053ab69f39aee4e11b450d70f643833a2d1b3978b2dc21c73926f450e352827ab2e34aaec4882949e8314a7727d760e1acac3450df394589ca8b5317ba2a728b0fd719dcf75b13e28afd718e1171a7833acc8bb1a8afd32b2d8723)
(br 126
(br 101
(checkedBlock 8 5 11 0x256a561ca42952d94c7c4a473848c37f8b492bb0cdca5cb68b1712a13e554692912b310914382cc2ba2ec68594d15862142b8b143a544a86f45887043d8cce8b588b8d8d3f457f8570a915a8b4699411a2c50e672ba55c213c4f94c2f89e29ca68b08b43b8c378791c2673d8339ec6f4590e6508720caa254e113e871c243d8cce4a47fd94a7dd5633c94f2627fd7ca9ce54b139af917b08328c4610ca33956e34517110679948672b50f634595d4b23)
(checkedBlock 8 7 11 0x1457386f1ed2a123450de3da56462473181afc958a2caca2ca5ce4adfe266ff11a52927458b81712ea568aaf1454688b4292aff0331ec4c95d2aa591aec96838ac28b9192325673845d157e10e1345f45d16475b3288745c73a1f292ca4acbba2c8c3d8ba48ca22ec789fed7515328325694a475b4280ae799483c9544597532835294129a96c7c4aea70f1165d8afa947f971a297657171692565ddc4ba7f8873853a71c8d2ac3))
(checkedBlock 7 10 10 0x21258d312627f9872d1968198709958c34c4618cb7fa6252cb45998630ca55d9974591d7c257095f92948c4f99f2b59884c5c98a8b235d85290f42a6c429c421ce29561d0c2e22948594c8eb6214cf958ff5157727))))
(br 170
(br 126
(checkedBlock 7 7 12 0x39c989aaa9b0c659334ad4761cb4848c39c92d17f6352c429aa10b4acead54ab0c1bec65f8bf32e97530995d9964fc6add5874798c7c2c5962c4955d98610e63d2dc25785c696ff03ab2cbb2bc1dc953ab0ee3459689930c8752c52cea11abf12a5bceacb70d14a384c90e4699446a557f418495726e30dab6312a30c3fd2abb1c663b2cea6add4658e1639ab4b988998b354edeaf057a04c765b860b23)
(br 118
(checkedBlock 7 8 13 0xafc8c13e61d7e5691d0448dde4cd3f2a65d98624e971b85cc42ecef9984db3cff212afb0e560e2c33fd3119e1969b61d66360cba2dc531109c88ffb8d0cb8a62ef91865bfc32ee345043afdaa0d726cffa5aec91afd3259c5dd2e9b311861e2c33a87898675a68bf30dab5985cb4658a2838aeccb849d6464c41527561d14958c3a18c321c1cd768d91c257f29)
(checkedBlock 8 7 11 0x85abc1870f21661ccc5a9864a8c35fc6e6226c2d616ff05a9f53661cc6434d02a6731b18613f4cd433eb0eb321a6c149092124248652a54d8c310ea51474d890b0e1699a291b48c24ccb99a5691bbc568e3a69454c8a2a654d6189952c2e62236a1a6ca58ad9092a80861ecf2b65c2dfe48c5fc2c59a1633c5a8875697f0b4dcc4045a0e42ad85bfc909234a81e4de278cf1b4d84a64345a188b07590a0c564ea9528a4587522d2abf85b0dab2d)))
(br 152
(br 126
(checkedBlock 8 6 10 0x3dc5f986d52166adf451c32c65b1e97235284ab0dab711625d84ec2d7e3fd0f618c323e85afdab4d282938bf2ec3fee222ca5708b127c5f95d0ecb0de35439a54f62be2feaf4742d86f791d1426695618b7a569a30d33948bb14acb12ac3a380bb6b4ad3425b2b61d1e3e0eab10b19d656c309d6184eb0d0e32c27ce6bb1fe4eb0cea951662fc3aa5586d512958895618955d86f1ec8b21c4a5622b50e4a95c3c916c765a964775)
(br 118
(checkedBlock 7 7 10 0xc3067acc93a16c36ad648da4e7785f8735d96761cb6164cc61c9d1b19613a754dd2d6a2cc49d7ec36ad34618c32ec21d2abf85899354618c385bde4630c53d536599e33c4dd7d86f78dd9442dde3c5962ec8db2e96216cb24665b0dee42c4daec4c93661cad7f45)
(checkedBlock 8 8 11 0x166afc6c61c5c5a98613677c6c324b54d8cf599864d9081c26f8db0d2a24c4851b49c46e034b49c2c2369b4eb0d7f4d13e15b71594a2a644fd361612a9f216cb17650d2632d0b51b3dfe174991457794585b2d4a51d5f28a28a99b2c2cba89f20c932ee9a24c954fcbb2eaa58631c59a947d9fe2cd9e2d463ab4bf85a6c95a364d81c6e31b4ae4e22c8318e7107590a6e8620e1650c3aaa44b9170b4ab0dab2d)))
(checkedBlock 8 7 13 0x304af9b8ff21ec3a69410e124e56636c3bece41c22735361c6c12637acd0b61c9d3b450a961a3e13761d142ccbf498634ba9527586e121619eb370853c3bcdcba57d5b37a5587398d8c36244cd4361d6446d874590d360a10b7fb3cb2b0c8590b939655358705143618ef19e4fc2d8250c61c9cbcae22549f2ac2d3249c57c2c53ca0d6e3653d5b9389ba192750e16c382d14608cb30c52ecb0b2e8ff06d1dd36c32caa2c2d3232d0e5148da4e28619c770ef458da6ebec3060de68b0b82a965b01)))))))
(br 157
(br 122
(br 93
(br 70
(br 83
(checkedBlock 6 5 8 0x6b2fcada362ae3f051e70f09f22e7b230a6388fe27cf32ac9ec8cd69110a12a7b3289536856de63fe466711611cda1b48b9e9ecbaa5)
(checkedBlock 8 7 12 0x4fb8cd708b58c3c22e4647d238496d8d8c71263995e1e5142ad173d8bafc50d0f45d7e1630f45dae2429f18e8ba3c31d1736afce62c4bf0ff87b5c49b1d372d13d15359e864f5c659d7f2d938ff1170f47dae50471c848ad353d8bc04156676b811d327f2a88f0aa48caf9c47a671175f95c4782ba2eab5f91ce69512d8d91f1268fb1ca694d17f6996c9e1229b414b62e25a93126ab46c2c5e62fd2149b1e1eef))
(br 86
(checkedBlock 8 7 13 0x7f1de2f8ef4583ccbe792fcfe57038c73239fc5fa3cda3bc6b8d74d9df212fd166f0ae14c2baccfe4d857039964de9b0da096c715cf27f90a94638779667f23c48d0f2f9de8b2b8c72cc3bd66851de8f0738b8e191a2cdeb11fe1fc9b6388b8db2d47b3c7797e164751b51e0feb335c8d91b87bbc599438bafcae931278d836c9e2e1173589ac9d7e6d808d731c50c87c7d8f272f87924e8b9ac25926bf122c722e8b388c705917e6d378b12bc9c484fe37a5a498bf39c5ddeab)
(br 118
(checkedBlock 7 5 10 0x48d2724f153fca18ef9394f1b11e127432fc49bbcae10a778accb52138aac49bfdae2641cc21a54b34c9ec368574a84a9c646ab53c3c96a460e693123a195d2a0ea9524d524b4bf13223d2652cb0c8d2d55b5ce243c3994a4ad5b5594d4955b49cb5df17)
(br 54
(checkedBlock 8 7 13 0x9b02ea551796a3c3999e1c7151df1b14e93c150f7991b38ca7918737fa6445cc78793645c254ae63c3dde6b97e9304d9de539ce420478da3ca714e8ba46e38288d9744b4ba55046e5a87bbcae0e25d539cd2a9f24631d17259231bc8b9c66b94e4b8284325a471269a9540f4411fe479387797c41969d52aab1de8b8ef90863c7ca723e53d4c9284b53c9e0a22c9318e7f853719fc43c5e43cbe31c7b1165d095399569923bbc43e0a35cc73ca6e5a24c8b1237f891bfcab5383cc9d2d719fc7f8ff6ba6e7aa5)
(checkedBlock 8 8 12 0xb127c15cfe17ce21c4e69311b256ff2f871399ec5592621eab46c95bfcbe0ce2b95619d26ef399d463895398673bd2646c4488dc94f20f24719d2aef3d917156639e4953fa94879419288f27c4990f4f9cd2a2fc11f1758d2c3cc1ed2a934798e13e9539c3dde1669323c8292b87a15c22026f11e9f11e4f89311e9f39a541c69f91a1e71116e19e80aee1599de931de8f11622d6622c8d89363c85dea51434f85f1ec5f9ae930e69f3887b0ce1ec5f9ccae930ce2a91b43d1749ce69f77a565a5d)))))
(br 95
(br 85
(br 86
(checkedBlock 7 6 12 0x8bcb49106d48896bbd0e1df0921f2d18e38c54ff5508a88a7f3bc33a34b2274ea0e657e06c704a22a2ce222c9ba4e930e640cbe7f36ca438d031c26f13745d272aa4cda8f29a1aeca1bc870e63695ce215c43b8c4dd232b9cdde0ec2fa1c5711f49d1771890cd6064b0aa45cbe438ae49c2bcdd1725c8cfe79)
(checkedBlock 8 6 11 0x2a51e45c573ca544391621cfe152671cc790ce458f2d74a9170fe4c87348caf0f3abb42b86f19d02080c6ebe6715ce61cc48cfe5124a752be2b9c4d79483789e4947125d7c778273895cf29d055518fe2be2b9c496a2ad794a345d5619492122a8da072921e8da4335b684bae9037681be2b271c71f0de6bc5c25271495264960303b390f454718e1498a715ce76b206385267907f15e06405c645cd749a3e9a6d))
(br 73
(checkedBlock 7 6 12 0xe66bc5c84a2a25a9ab549694e47d4e1efb1ae3693d282aac545d55d5b4baabab69c61f211ae35d1f252aa2436d9bca6864945bd01a7c866b031de2451a1b50f0fe1749e37a458e4fc22d5a5117d0e51d0f4dc2cd5a87d0c87a2e9bbbc3cb84af1b)
(checkedBlock 7 6 11 0xa31461e566718a322e469913640d161fc8ba4a9d04a64a7d24a9d3fb5c3e8aa45d16ad59ac439a3e43df62ce36718d51ab0f16649cef589273bdab4724a599c6d7919ec45a4643d473987789945c8c3895a7375887d0c2df4f9a8879af6fa1a2c1f49d264fe9b8183c8e6711dead2364a90140b5435a65c687)))
(br 99
(br 125
(br 146
(checkedBlock 6 5 8 0xae12cfeb10a31cd62871664db3ca1881ab5369f15a1b49d206ad3caac1b4ad558575985f19c9f21d36a5)
(checkedBlock 8 6 11 0xda46aacb310e37a8c1372d25a9ca362a206879e68d9082eacc43a8e3f6d1162427f3799e49d150459fc9b5694b214f9292427f06b4695a2f9cc17cdea355cdc456425153920b619388fa435b20aaca437f9a9090872ae6b1f48493921a1c56ba49c58a423feeb439685596208b56ac6531522a2ae731f0aa27e873a88b19e872e86722c51cfd1b21b69c45887d4f89d55829672ab04b52a7cfe27d522ac8b28d1aa7))
(br 121
(checkedBlock 7 7 11 0x1273bc5181f5c22b4feb335d622cc45926d797c5457494db6423bc9689f296bb2128c5689f2b2aa96fae92ebeb184cdcaf8a992829d1b4f1164d527378d8d70a6aba93b2cde4f0512624e6e29458a4dde2b64b1de8b5382c46f24dde7925a45a95670f)
(checkedBlock 7 6 13 0x82c7c9b92d7788d53a4c0ae9d23ead558a721eef49acc9289b24c4dc95ae4852512e87a9c4e91aab07d495262b556b3a79211372512f14b21b6c3e860fa4855a0f36f414da9f2be2354eab1c224a94a2a3b29c294768f1254553e6b12982812ede9f97a6cda939bc0c25b1749839cb50e11b45e5a26f1b82a4c875289bc84968aea9a6b9bc5c5381b43a9e55a9b9bc6d3ee3)))
(br 96
(br 77
(checkedBlock 6 6 10 0x6a9e423f0940c82c3c3cc84db3714a970791f4126ff90a0a6d5283ee42ff4fb5c206d7458ff2ad3e87)
(checkedBlock 8 6 11 0x35d373ed3e9312a3cacc36aac3c8d54f85f1e48f55cf43cc9e8f52a43d0e27a951b52643c6d22c479f6936789e9746bab53e214ad1b4768da8f559c421c755689f13ea726eab368cf24c17cdaab4783da9c47a4c3fdf6355e649a7c38d5a17cdaab0fab33c83e84b0f2209ecdaa70ca1943384b539043ed2615d17a197cdaab529fc7190f48ce34383d8e69907b21e4b90a95e623c731aa8dbcd3e43c4852d3ca642e92f8d92d24e53c6cf29f599232464b55d2bb273cc848d9c691a1d56ef))
(checkedBlock 7 8 9 0x12b1473743c8a92713e9b9b89ba6e1ef340c2b49f4387138456a6d2e22a8b13e4ba6de621c38a5c1f53ea781bec23df651849a3c948939bbce4e29cfb70ad4455f649d179691f43eaa4846aa4e3862f2d22a53bec11c5f3f9370f3c92d40c53bee52b3)))))
(br 128
(br 106
(checkedBlock 7 7 13 0x24ca31269f2b4819f64de3646d360ad8dcdd5eb3022e7aa5558972aca314e28cf629cef43bcd5ec914e558fb24a3ee2aa52be9e1154b85d539667bdb457d36562bcab0afa6a54b37184162a90cdc3da5c468fa8713ef74d8175697da7c71882c55e6af1c64544fc9df64da967ac11361ec116ad9aaac258aa494a3a6f1b2ba4dc25551f24e56e2ea31563bd0e42e6ae32cd5ebf)
(br 130
(br 95
(checkedBlock 7 6 11 0x1263de4ae108d9b5272d1c24944982ad14e61b55727ac88fa1f351230b0ba24cdae1a6857de65a952b23ace3439261b5450da0db2522a45569d12146d161c64b12d70a4cda4d493cf4ba11573a2c93608671848f824ca6918b9b424cdae1a68551568b38d328d)
(br 96
(checkedBlock 6 6 9 0xab46abc1b64296a944e91a11a915586d0ab1966ba2edb2d529941f68d8aa2e1f63ed3e215674593cf44f93a2ac8b0f39ba369f4696d4f421cca09a614fa349e91bb69b54a9b)
(checkedBlock 7 7 12 0x9f45c39c6c4f62eab0cee32d45153246e4a136994942a66d22cb34c95f59d5392db65a4551749492d667aa512726d3a35cda1b54a1544d95992a755ec928a719c24d88da2ee310f49eb2564bb3d4a9270de71b5c8ba4e71925accf54a12637b5c4594aa70af8b8af2954e204ab6ba24938a7116d7878af35e2f3d06f6ba6c8d8a58bb8d1abb)))
(br 138
(br 86
(checkedBlock 7 6 12 0x24c2e9362bc732aa64ab09b0ae7f3ca9415e6f1437fa1d925589b4f4cb2fd320ab15c9a174bf1a93d2fcca9115e5d9961cd7e554689b1ce659544d89315d9687087659754a8b02bd0c2e9e59616c19d964d1165d5287340cb326eacc6c50d96ff192e32aa7c1febb2a9271ce9b2b248cd4a23a89f24d9226c479c67f85765954750fe4d89765a94f209f658932b28f5d954ba1c66f2ac930ab48cd57e6d)
(checkedBlock 7 7 12 0x1c627d367d25a0674097496acd9e09396a657ee113626d8206d53aec1949b1e69f43b051a2ecb33ec21d82e31825d8a9b85965b5665a45e432db582874d846b05c72f969252cc4595ec91322da14e4d9c66db8a64f2166e71c26b87353bfc96b8cbabb1561345d27c1351e3edc695ac87191e4da4f6bb8b067aa5))
(br 146
(br 86
(checkedBlock 7 6 10 0x39d366f1168710e3dd3642d3510e7b915223ddc221c599e426c7f3c9b54aab06f64845cda8f4994a0a52b9e48ba2c26c7f52849b849a89322a457e6d5582ea3c4d9965fa2d0f5309b4f89b24e7ba455626a91384935f893122ab2cc519ee8f67851abd92036aacf2c152cdca0893a7ca523e7799687a58a55b64214347b3dee1168716636aac70a4d7f1b)
(checkedBlock 6 7 9 0x11e4f91b4997e6d13e27cea2cc2aa8cbf40abc11e6d1f53e9b25a1b4aea5a8146c499959e117a9a366d5fb8410e49bbc9b6588f1e465a1c65966438599df655b6427bc6e5aa5))
(checkedBlock 6 6 9 0x1c6af2ae21eceff1de4d821e87452af5365a947197e2fe5727137528937f8659664ddb555978935fc3c2ec5d97e930936588f21c9b60a95de49d37598ad1829b38d3f1b)))))
(br 146
(br 101
(br 86
(br 85
(checkedBlock 7 6 11 0x4d9e47ea1d4b150f7398d721d3e3eca3638fb2aeb38f7399bc35ea6931eea536c2c3394628cf22cc8724c439214b4aa7352c5c42cfb0873fc8caaa471f6392b7b8398ce3f8a31ee7327d7c26c733a84899c730e67f2595911fa99ccde13d266d0499b4653f8a3428551b41666a851ee0824fac9d4e605939a14795295e6f09)
(checkedBlock 7 6 12 0x428fe1fc9b3ab3c15566385462ae8bb85164d8a3116736488ba8c46cfeb367846e8e9b98e154a99ce2e8b26d4a6f28e0fecf9b8fb1fb237892363a7c7789aa171b1faf1298f10bec7518c90ca18f2d2a875238ef7da94e6870bf8588aa136751df60da3dcca2bc241bd16338a539c5e6e7894714b1717e67cde3693))
(br 126
(checkedBlock 7 7 11 0x1374ac14705589264e4d74ad56f70a3dce0a136b14cece20b1f1ee35d5382a57571460ded721c67b1a5a7bd9d570b051d2edaae89592b52dd44994b52db68226ea59f4af2729e8ab95a96d20ab4b2eae1166176671e52621c931bc9b95d1627264aad3739a9428d569b8a3146ab91abec317)
(br 118
(checkedBlock 6 7 10 0x10eeb10e9b16652923438734ad5649c5c4395e35c1d68aaf25628e8b9cee655c529af67a9cb4de2bd7e1b464aaaaf10e7ba56a503cc868296b5d570b)
(br 90
(checkedBlock 6 6 8 0x4797f0b0399bc9336a6c22451a052b57b3c958938593610eef0f74dcda9bae92b10e1b52645d474ad1f0b08f1ec7ba6e9336a6e5aa5)
(checkedBlock 7 7 12 0x35c78a369f3242ae428d8abc2e134d0bf4993e54857afe172d1ae4f92d425933d09fa683ca7e7ae111570860a4caf858873053617336c14ef0ab45e0a14e8b7db841e48b328f742cce1876bc14da9bae88da2e4dd477db845795617619d8e36a4c54d5e638ca73b996795c2c7b9538d8794cc3d953379566d85a6e5a2126265a2ecda1e46b9b71a48d378a88f0af9ba5a738bb867aa5)))))
(br 107
(br 130
(checkedBlock 7 7 11 0xf6499fc499667d27419d8e24ca559976fd093156bb368ab0ab36aedfa1fac94e94c57885c0d162950b4990b5590359d3c22c93528fd6489312d8baac45d56a55dcf45d99255879a172d10363976fd18e7d0c75d8379293dc0c3d88293609b54a42cc1216c94ea6c43956498ab0ba174aa93368b19689b2cc40d36872169306d1c419c8e2784d9b4a675489812aaad3abf)
(br 138
(checkedBlock 7 6 10 0x2ac55aecc9032a555622ef1146ab5d8599267d5fbb44d96640d3e1b45f995262da2aac65224c49aede21bc3ed360aa7551a1c3f96621d46b120645a7d8e17e511465fa464843aa8d925555ab440d1622d263f49ea555642c2b5f685a4c21cca9b6092308b5693645ed2f15d87ea4c43a6c24d62f31162147f22e422cd6248c8b2069b43ab58ea5)
(checkedBlock 8 8 11 0x9314621d36c7123558f1246ab5f8f148c78a4c3791650e46ab5d8b3156bb7e864c0c1d592a307f5293eb308b59aec329825f86723d7693272518851e42ba2d66498ef91aad5b1708f21d364f8fb498ad09d58a6c0f69d79abd9224d761374b04b0b64cd4a874d8fb45ab58e1da56a4c24d5b2d15ac712615a4b49dab9be66c955843a2c45aac2744b54b2aa3c81ca445870994ff5336a4c9692d25ab094b4b6a66d49bb57f0b)))
(br 125
(br 86
(checkedBlock 7 6 11 0x4d87f52cdc4f956438c75283ab246090e63a95363249113e59a94488d5ac9c4a096359e9a60490a96ca2ccc7ac9564f150bfa38a314aab11e9f938ab0e6a3a6c0768723f2159ce6a563c2c4d8e159823d3e5592675295821c28b21c70a4c1cce1329272a8e722aad7e156439cc4386f21c7f73a2c4788555a7d921cc21ce651d1c6494a652baa6842ede93956b3151235655652a458f09)
(checkedBlock 8 6 13 0x9ba6c1c2bfa38bf93c2c2aca321c3989b51b1ca38ab26c87b38a328e9b63cce16d50fe4d89e89321cbf4f4aa17e91b48f331eb32726daa24e162439cd8f0b0609627fb6cac304ff3d1624398e9b52c54539364985864f395587b14e8b216ab26c2a9366d528a51aa1fd4b3d1aa52a6d3e1274e9aa8725a5867e4a4d548d1d7e27c4eaac55c240da7fae839c2e5aa5139528a54fa6d8e49c2c69f39c244257e5794a5d2daae95d529f418e4dd75220c7aea6c26ebf6184a759305))
(checkedBlock 8 8 12 0x9792f648a512952cbca3a557627cb3012e6e7f63976f31765fa4c39873378732b90e31c638735fcdc960b3378af3793aad5b09043c8c478931fd4a14a7f1cd5a1cd5ec92fd562fc5bdda2955aab17e935d87694abb16a1754a8906f5dab4a3afd671718e1ccbb12f4593649b1ee626c5d88b63bce963dcad0f731ede1763054b792b6ae2b6cf2d24263b245d99221d5a9355876aecad0e15d92225ae1569b57f0b))))
(br 158
(br 113
(checkedBlock 8 7 12 0x4dc5597e17e8727c4394aab64c5c2941569593aee12fd137558f721ec6324a0d9e665eca1d6427d5e7bd8646109aea8b438bc145d8c92fc2bd22bb07eabd9645ca75da7d1a1922e91b5905dc251b4113e2bc8d0914f97576fd4a81fcaa48aac0fe9384b241f532b30718482aceb439359bbfd1765a7d5a21c9b2444d95e1ec79a4c9f3eacdaa21436ab43f55e1e44d9b55acb0ba45e82658469ec3c9fd4e11a5d22e5711a7b0574c9fd2abb073bc82b9cc7b15e6f15e874687b0aebb3fb054b15)
(br 125
(checkedBlock 8 7 12 0x1273390e2954e29c4fc9c5393ea56097e295670f1261cd6658cab23d3e5f84fd859249c96a4f4328a26e53a7e4f61919091e63cd67278fc1415e39dacb4d355a6a88b13ec1528c90a752b04b1cac2450912a5389560a951b75af87fa6e1927fdd54b219a96959c7f9ab630a38495e24c6aacca28d55153e264ab355667360dae4e24e8f24eab13e558c9388f12ce0fe9f22daeff65ab45f982d514e10aab33855b5c2ea9d16214730e62ba2d961aa398ae932ac6a8e69f60a968715)
(br 107
(checkedBlock 7 7 11 0x126bf2cc2aeae968b69bc7b2ac7f956a5baaec4b448dd52a1fccb52c5c14b538b81ed2abb0ff24c94acd4a05f19c6f599e556cb87bf43f458bc596799610aa7e87b1bcdacb5587e93a0aa3ea65e26f0fd7893a7b0f6274deab59c14599fe156ad11a3f52abb04355843a4659ac4a19faab8fb2de209b2cd624993e23446a4556ad055da596fd0fd5589aab4b4bf59640c9360a966f15)
(checkedBlock 6 6 9 0x55c243996678956117ba8879ce86ab0e6599573752c5414aab87899a3c294daab2136164c1426ea5d862e3d90e4dc82a96f72124ad4ab8c5d56fd))))
(br 152
(br 126
(checkedBlock 6 6 8 0x4d95658c3c8782ad4b4b85b5c8fa4647c9ba46b152b8c538638a74ac3dde2541ecab24d2b0f6baec2955548e3e3c52d85895093baa9429495baac61ecb)
(checkedBlock 8 7 11 0xa3bfc59cdca3c2c8b852b2e16e317e12a8f1753e5281cc5fa4e1f371765f8934dc6d32ef096c5d565f89fafca6d1ca6a5ac72962feba16695116bfa68c72fe5b0f7d90f0ab4d8ab6492146d0f5fd341d4fe26c4da1d8e1ecab21e9326d7f2d77b549a859eab0946e1608b90855556cb2ab7f9982fd2b4d96c2dae46d230bb52cb446d2d6586bb255646d4b12d6baad765fc2c1c47b9cd561222149539aad9624d7e45c935d8bf22ebb59c25deed))
(br 170
(br 119
(checkedBlock 6 6 10 0x2b58e5797e126bf9491b7692f4ae5b0b0bb2ccbf948e1294bf23679d2c1e55a76d666a1965d9572b21c1565718e2d4ae9370afe5b0f2568f838aac872fc23e579bacc948578da4ddb09)
(br 143
(checkedBlock 7 8 12 0x2cd0b0c728c959cbf40debb246ab2ce1e9f9fb050ab599e221d8f150fd848a19faab8a89f9334fd09a6c14438ab21d1b151aefd4ab8c21d0b84837abd092942bc9bae9f44cc99a1d8e8d828719bca514ac702bab4ed35c19c639cd1aa55581cd4ac743d0ca68af31d1ae18a9352463790e28c871ae955596757ce5facb)
(checkedBlock 7 6 12 0x4a4accb4bf76c3c609da7e855a5426d623c53e55ab496879a6d5aa5b49031235d9035fca51b1514e858d729c1aeab5691abf14f55d3e294c92fe161233aabdfa14a57a9c37b5d1a958a8639057ec249694d17e4f8a563a360b1b09f828c1528931fe52cbd5a132a503a875b6a7c4f8cb37a965ead4d831d5a60cbd050c12fe06639054fd0c13ec72fd5a1366f2ad835f468c77ec566ee3)))
(checkedBlock 6 7 9 0xa5bbc9090b0fecb8f89191a48d4b2114152c25deed2ea0cb7b94b296cb8fa96725949b8bb778f742d96a594bf435e6e85a3642e3f35)))))))
(br 122
(br 93
(br 70
(br 145
(br 83
(checkedBlock 6 5 9 0x12c2be429595ca29219aaac1333f2433529f45848bf1ac1acae5d0aa95e7ea29c4459962b7d161415c67f84b2ac9383592d57152b6afbfccf3d)
(br 65
(checkedBlock 6 6 11 0x10c3691c1b48e6b93c27b17198eeb727a8792b8b87d93f6bcf49f9174f4ac4f657177f95c35cb70e21cca22866b0d72d4f4ab17238a3254ae27b2b47d430e2d7279172548295f0e7438b93cceab)
(checkedBlock 7 6 11 0xce58b8cd70e322eab45afc2592b2b8a1cb4a1d153d719dc458ee2adae28c55afd2216e1dcde13d3ee308e22c9e33aad5e2fc33a2c17eab8b9ae5b93c35a7c4f9dce75b0ca1ec719dcba15c670ae77578ab0772b9743f8d6992a83d07a2922e39055d3e6b218308aad723a642b8ba15647168571c83ba7c278ceab1e9c4e695)))
(br 141
(checkedBlock 7 7 12 0x299846d0ee7314e24d3622eef3993c2bc4b53bec1b47193ca1abea3a6c8ba8e733885bd7d1777cb494a5a1dd5e4d8773993577ac4309172e8f31f69f06d2985333aad5e4e5350ee2bbec0cc5711e8e2ae2f2d39a54384ae25b4f57d56514948e7438bafc578149743939850e9b2d4e6022bc51dc62b69ad35477992d4f05)
(br 139
(br 150
(checkedBlock 7 6 9 0xa981fe5dafa0e66d7073af839add064cc258238ef5f5bd6ce2e306d1e6e125855d64e64a8f323ca99ccb1a66e30f3ada96ab7795331c5bb8c2e96e7316eab41c7c38cff2e82dcba833983b9cd623fc2aaac71a7c5289f2a9745153e2b271559cd2b2b)
(checkedBlock 7 6 11 0x38d330e7434a494d342674382d14be905a686bb8cf3157338f85fc55212fa20c95a6c9c41455dd4cf33a1a574103babc38c525505243c7a732e893b8c87cac4155f3380839c3ce203306a189bc932aa3c1be66959cce30593386d1c5221c4675788299c6b2a899a565515c50c9e5139aad073d))
(br 135
(checkedBlock 7 6 11 0xa3bcc63d0c6b8d77fcac2b6a1aa74d4f64e4d53d9585b9cc9a9e65d686c790c244cdae16e12c458da571064f17e4a8b7279cdaeaba98f31e6998934d9333cce67119e2ea0d8e53cb6d4c9eccc404505ae95398b741cadff2d)
(checkedBlock 8 6 12 0x283350f3b4cb4255e6255f616f41a1d344f8675584fa9c9579cf41e6fb9e85b9cc5bb8c93aae5649e0b2113d6b93dad86bcf4afd3e5a2bc5352a670af1e66753cf420d8e2568f437d8f3106156bf778ab3cd2b434f43ce9e133672f34d073b3da6869ecb4585fe798f32ad8e29c0e69a954fbee4e1df5319e55bee5715041d35057184192a4da3cc767890bbc773ec478e34a4ef057986b9ec7f19c4a9cc53871d4ccf7733c79839cb54682add571f)))))
(br 86
(br 88
(checkedBlock 7 6 12 0x12b12916e5d1433f9d65a22e47150de4988b55c3c28ef315651de64b62e55478ab3cc3a879a2e9195caa7f26cf2384478ee51d592b8de550599bcaa5581c9dcaf2342c948da2e4ad33287211573587bbc4985f1cd8e10f1f64a68695c8cae8524cee45c7191755cad1671)
(br 95
(checkedBlock 6 6 8 0xe3117231178da4c8093587a362644991b379b49a88d9bd8f5f9387f22e461cc49e82e348c1c47539d0e2eab)
(br 144
(checkedBlock 8 6 12 0x9b0af41936ff10648cf3246ff458790be3985f2b80c4f2f348c966d3fa644cdde9186f1747708b378fec7798fb0ae830733ca6dfea522e49df61df178d8d71aefb7fa4c2286f1c64199c732890a10a5124627914e248d0f106510ef4ae3645294da0ee39a4c578c733877398ff25a7336a0cbab71c6358750ea571150618f43283272f89322c1064f289cc499165f3888fa5691a5a8d9b56e3cd4346ca1c5c2875da0c9c9386f8ba8ddeab)
(checkedBlock 7 8 8 0x63a0c3be2e12c7f7989b20dfea504b35d1e1c479bbc2a8f309631369fcae9911e15d0615c6b9bce23cc4acae833f91711e37c9c2ba0ddeab09b6383ee13270ef96a8635e97174992725b1722e45cde0de850be833ab1d56a3))))
(br 118
(br 141
(checkedBlock 6 6 10 0x45c77a6b0f286598654da4e1dd0f5b816f2d39cac48ce7433be2eb10ef8b91729ea79194f2b34387c84938ef8b8ef5b849adc24e8695c5cef4b)
(checkedBlock 7 7 13 0xab49c4f95723054c4fd0e5aeb939599589f2ac27e872791c549ea4a958b496ed70a69cddf3306fa99562ad4a5142dea75916f3d39cae5a2561073d6baad270e22fc20cced755d0e471727a1aea1cb52b6189ec5d2603892b2d6bccc53c8c30e565f9061cdde5b8793bc96a42716b923039d64f32b5384c8e24f29ca192735e9e256a19c4e6574ad4d5625ad709ecb5af331754f64220cbaa9a9596cadff0f))
(br 54
(br 158
(checkedBlock 7 6 10 0x2ac48d6e991562ae2e47e1e2a6462649f08aab9381164eab38d6f0522e17dfe455057197421e8b9357f95ce248c2b87316bfc8e43d1748d274d4aa24c9f19e8b82ba65177187db3d177f9c4ba9504cdb65a49c3dade4620e2e45493c14538be7f11782add5616e4b63f0516ea08b791c545bc5dc648c9928291b8417c4f0c34d91d330f0b72e8e16b8b771c5dfea5)
(br 150
(br 74
(checkedBlock 7 5 9 0x7f91c154ffa68b6c84a1c6e6a570ab3d84c95cfea508790526117a9bbd564e491a7c3fa95c624e365c48ddb49caa5fe750478ef710834d49820a3d3e45c8ba7c117198b51e9938852bcc45e36931178da7dde5d)
(checkedBlock 7 7 11 0x82b0cde8f11b49e0a511063d87f20d6e49d171365f9df1b1f6ff499144d97e24c7b04726cb7829ceb61362fa3c7dbfc5e6b6b69ccfe9913e56d26778ff13246d868f077878ef1de368ba4dc224c415c6835b974a996d8d9595b62e2dcef46c7dbfc8ba37250fe778f326c79bbcf29907fa0d6e5d9091b49c55906b69232ad1b2db01258b72ed0c16da991c5f4c9071f1f68b87fa991f3ed8e8dc960aa5))
(br 166
(checkedBlock 7 6 10 0x126ff0ff17236bf0432a8ab24e49e1e1ce2e17c738da4c87a9654bfcea0829327c43d3eef2ea5449d258b8b74cc708ab938e35bd0449cc7678e331d860c7c0ccd2755cd63e2dc2de7f8123ead824ca3a7df72518654d571fc0cd43eca7adce63705)
(checkedBlock 7 7 11 0x98c3d172fc609435045bc3c419df17529413ec93a8723286266831771c84708f32dc4990155d0e4e2c32319e26d863cc919fd4a4cca9c9d571f9a871c8e7245d234cd271539aa671f1ae5ba2e22917247272dd834323e8ba46a3a6aa19435bb8e4251c4d91761927530f393a66c7117a1a7247e661e7352675393aae4b05))))
(br 46
(br 150
(checkedBlock 8 6 12 0xf31b7096e7790f1df1716e0ef258ef1dd6e2f1b3ba4c4053e45d017089327dde8f1de23c619ccff7096e8307b448792cc8b9dd261aeff458ff4183d8e33ba24835b88b8f363a372177a943b8834c8ff678731dd262be271dd3e05579a3c7b0f32aa6479a2e3cc9eab717398f32fa4c6b88dd7cee21e8f23691abe77a1b0c578aa1dce69f38852bcc798a50671deb6738ba4c3b91e7192743c93bcc2d88646d3356d2b198adbccef1739a7dde95)
(checkedBlock 8 7 11 0x22e8313e779293fd1b709e42cd9e1e65f588414f887ac49f779054543b9170f0571dd623d87761c6dc21cd1546d0f28646e4b055ba141cc775888f20d9e1cc77498799dc878ff7d943829cd3e21ef311b87a4c87a7dde951157f8e31dc835b8e30f345ceeb120a919fe9f0e60cf237192323e1ce472923e91b8ceeb7428399069911e41b3c398ee932e27da467fa7c10f03b272b9553224c9f50e2e0eefb679c52b3d))
(checkedBlock 7 9 10 0x20c791563be2e22e79b1cab13e79a2e1ed56ef1175f68219eb2e13cc941ae7b3881c5867b19e930ce1de5f3d8553c82f9ece2ab228ab0f6c1528933fc1fcae33a7c779cc3d93ec10a514aef848ef24639d4c1cd2691d162e56449c5e37251592f8772ac9f579c4ea95))))))
(br 97
(br 112
(br 141
(checkedBlock 8 5 10 0x95a020fa36c04a7ce60a47c2566b434ae1e23c8a9f44a97e6d2724e4da56cb1959de6f4d139809479193125623d2b47edb35878b11624aa3e6e4e60a9d0936389d5b84f26e6718e9b9b53624d7e56c8297f4f20b373b838ac4adadabf94867202772b2a39b49d478406634d286a7ab69b88bcdc9b8b322e9eadd1d7f69296a9a8e51e5623ec708f21ca747a788bbcd4727eb611f1727c799dcb48ef2b9bd64f32d)
(br 135
(checkedBlock 7 5 10 0x2469ca6a31cd59888a9e66f5d29e31e869b84d863cc696559e63e116951ae9b9e6574d0478c73cd766226c830854d9e495a3e6a2544a92b27a0c4aa3e729d26624621c57a187199a755622c418839b9af33b5a572d)
(checkedBlock 8 6 13 0x5344ea6f394b455a57151ae4cd234ac0ae7da68791367d9ecde2a1561b49506d4dcde7e1b4958d7a59569515622a6d4dcdc5d683013cd3406d4da5e7e0da9b3ccf4415599a9354e54b2ea9cd06da4dc438ba254f6d79ea763f0324626e9ec8ca2a82aea7b331ae9993d4fcaccdde72dad92949435c7922cca478439e48b1e680975aa2026b4ecf42eab69e506495ae494438d75b10623cd73779cb6961378acf41165d58851d63690ea23c8b20c47cdcbb593ccb65717)))
(br 91
(br 148
(checkedBlock 7 6 10 0x9bc0c9bab7230afd3e0b1b0fa46d0ab684dd0aed0fa48d0b3d358851033bcdc595029d58caca19438291727e81c7d2b4b8929f52ba586b27496a060d6998b9f43b89b51a066ef3024e7e2665aa33e8408878fa6c47e0610e82946467b4eb5c409173e95b1db2b12d8bd2c54909428db3d3589692d3ec7e0a83)
(br 82
(checkedBlock 6 5 10 0x3e902990f627a8559844c5c5b63680a6e993b89595d065d0774283ba1496a05e6b10773289b47d8e036d6cef2d8d896c7c96a732346dc705)
(br 159
(checkedBlock 8 6 11 0x47c5fa0b1b1af170d78b8bf8d84ebce3e1029995db4908a58f327eb7179684b9af172731b13a275e71f8289eb8d2b919c44f91b13a9b798af9dc6b9592315f81a2e1ee469d6bc942e85d368a3358bf13a9b0ce4dd4c26c6b79a8d0227cd717c36a6c28de66b4289b22e6b0bed7025a65366711b719364151735a7cfa46d0509619c85588d72b1172db1b908e346e0a9f11b47e0a28c6b8b91f5348ba573d42bccef37246256f38a923247217f87d26e8f97431eb66b8b9231aa63c7e0a83)
(checkedBlock 6 6 10 0x12b43cada6f1b17e991414ea7a28cb12821ad12419765af31378d83d9b44494b4197479a073d21243d3d3693a1123b9065d1066d96d063f0510f1072b46dda454bf071c254b1c7239ec14db55))))
(br 84
(br 148
(checkedBlock 6 5 12 0x12b17e2fc959af25918429aca34866f030750a3408db2520e9a9e96d1273d2663fe7f4d9b86adb65a4b443cf6471724646caba6f239c89b9558f9bde705)
(checkedBlock 7 7 11 0x5717e1ed2b2d26a25435a7672255050f64094d4e4eb0196c7c498f63b83acb57e26e671ec9b9bc379de0b1b082a07354e52d8f85f9b53d17f2d879053b443cb6375512a21cbf29a26e5f9d4879ac7e060eb9b9c7230e36389c99c3e9de6f1b07726a6f13a8da1de71f828aecc435e96908d74991f918d7116bfa3c943fc8b6b8d54fcf43a902a583ccd75bafcb62f3f))
(br 77
(br 135
(checkedBlock 7 7 12 0x991436391f2fe8e6d12b9e93d4e6a613b3505112c4f4ecc539a183ca76da7127a31e3e3fcc7a1a56831322752e14a3adb42f8a623a43436391f1539eccdae51d7e0c799879a9a750f0113253433a657e1bc9f15d99a141b4de4d4b4ab32d22b043fd3554c1d4db472381943b228966d33a642050a4ccea0ce453e88108e37893339147536d34f337)
(br 141
(checkedBlock 6 5 9 0x9307796c7c8fabe47e0ac703a8ce792c4a1a02879689d0753693a675fd1c28e752f93e8281bebe4868e792384fc14b128ebf3394d16ab106f296be13f6d36c14ef37)
(checkedBlock 7 7 11 0x1154dc4f5ae4f6b64b53fa1921033b5e7e4fcce6eff0a5abed792a663fc908d75f51e562044997e57cd66d17e102bf0ff1bca536cf6bf1514a428793a86f3e86b0abae9895867a20475b69e4db219bc0c6b98e4b89d438971dc875a8bacb443c06721470de4086543d060652c7941a744e4ea2fd021216086196c142f8ee3a9e54a6db689d4b66b1f)))
(br 161
(checkedBlock 7 7 10 0xff13927220ee329ab92b17594d1e1323159486ba26aab96876ca495d1c96a5323848d725c7721cab82c7c22cce4392d08b9baad1e5f939404ff3b4ef1b26294a8a46d45b69252473114b3ec86ba4054b48e7b170834ea6a988bf20e5a25c6d216aa2744e95c2745755b5c4990e5589345afcf25741d53b694e5310c1da66a47ea62d22c6e31ba3cb42b92b33cf51f0f)
(checkedBlock 7 7 10 0x87a36959695666647d1b57a5484a1e484aa4850f6a8f312347e7e2b31f46d1e95969742288fa567f95cb490f565699e87fa373f23eda5d4a9b447c3a95737252accae064ac55cde3616b55c7c19c5755cad1b11b8f82baae6f2187bb435e6e958d71af059192d1569bc0c2ac7bacac3058f88b106ab11e55cae1e52cb0afc8fb1cb08f34aeb2156b1b4cde369d))))))
(br 95
(br 145
(br 85
(checkedBlock 7 6 11 0xef1fceaed1b436884a2b373f90ead0459c51a1c43a836adca3254e896c5c2f839c5ce28d24a2971738a75ae21c0ea9d2c9fc455551df752ca442c8e28b137458732065f3f9b55b290592065707f929d53a24e77d044ecc48fa9f3522e12a732b89d43d0ca1cf61e3844a9c5ae21c0ae5511740c764b9b9574dc2cd17adc9c21e1e2bb7f8bd0cbe7f087459c417c4b3f810c738acdcae43bbd5a79)
(checkedBlock 7 6 11 0x1cc8d86b95a7f58932b31aa3ed5aa320a27b459493d70839ac49bc5c40e6e77a6425b5b94b855a8b0ad0e2eb3990f0555893a3bdc6ad45a1ca3877ab6aa274ad122735983eaccd61fc4ddaea30ad4388d274afb5e527375adc96955494b38a91546c46cae0af290e2e346adcd54882ab47495d72922a4a61296a7e4ab8dae46c4c9478d8996aace1e7b))
(br 139
(checkedBlock 8 8 12 0xb71aea324a35e6ea1a4c4a6868b282a5a6ea193d4a53750cbe2b487ded434391f16f37137494b1ca55a4c53787d0ce6ab073099ada86870e693458368df27282a1a028713d49d2da9a6ea1b5d56e328649c98901a2a8e9b9ccb7145ada864b68e877184ec041ccfe1c22aa2d32ad13a488fe244e6b7598458b688d1569b4339ab44e86d4884b21c5f5a9314b52939adc568ad96b85262a731296a2d6d3750ca6931a9893ab4489b480d16b611b4d56e6e2b529a19cd571b)
(br 85
(br 169
(checkedBlock 7 7 10 0xe6ad08d2dd224d85757ce715096c55d727071968954de2a22b637d84695c6d16e08e6d80a6c4e95a87087569ce071f2420aeb59cc4985739d0e5a35c39c7e6a2874126e9ea872116f2d7584d90f3d13643cd45d6869a9cc254ac9c6861b66b2181c3c47e6a9888daa84ecc45b88d1b69b2d8094347ca796f2d8786f0a68710e1c4fe122591b4e6b749d5b1b)
(checkedBlock 6 6 10 0x47d0f0a19ce3f031294e9315691b1b0027ab4e6c784bee4e4a4ad07394c5411a7f56c8606043ab68646bbc4d8915b90193acc1ac9b11a739bc0e375f))
(br 91
(checkedBlock 7 7 12 0x11f11a8a839cdc9e89996d4e1eeb1ae1f56649484ca52608e278967d4fc9d0e31fe5eb315521f43202e39785eebea9ca66e737584bce6932020ce399b6a71f4dc0c98821d233156880acc4cd565a40407d236aa913db8c4153a274278ee2f9b55a2747d4c498d549292536d3522939f8719267740c2e8fab31c6174a69f567470fa46d541b4e61dc52ca252cba6d4982ea44208a27d59ab6531b)
(checkedBlock 8 8 10 0xadd3561948b4ca61249c15d356a8e10b687a9cb61efb18e2cc38a1c94a4a1d65ac7a182f90e5d0ae739a856bed050a77da0b4d4b64e1223e95a8b0fac7079969f65770c6c45953398a99cdd61019a90fa1a2c80a6e0640c46a0226aad81c851509aa2e8e1f4ad28e8daac6dc621e731096ba1efb08b589010ff4759c6c46b8cf614b9b921a794b22b552970fa18c74dc0c1435b653096b84f66b532629ab561efb1351de93d3662414b0ada995366e1474069a7929ab0adb29a788d0db35202efaac6d272f)))))
(br 99
(br 125
(br 85
(checkedBlock 8 6 13 0x87cb44dc6d1f08558a0b270da2867110a3f8e2b109ad4e6e939274d69f054e82a9ac484aa8309ba9f358299c1cd056b9c420c6b279432b8bea34693756c082751cc358e6550e67158857ce609d0e71214b6a86a79564335071a1a36ff56ca43694f165949ff43137410ea46de687cd53a5044dd649394f5366646e86ff10613c3a94d36027ac4963d04e393896707120e1f592664cc99a0ceb212acd55a790ce2f83cc966d0aead3f86721d1aa5)
(checkedBlock 7 7 11 0x11b10e4da9443e8635d46b1166106878784590f43d0c9491507d25a9e9a1ce8f2758825cdc59c9c21c4b45a354af32424191525b1b2672508dd0d16b124e04b9ba6e3705a393726e7327e9b90fa1a2c29f33878ad50c8acfe4227f2127f3349e0a8379a7c4850f798909154848fa961e643352350ead419661d499a1c0a6753c8750727943a0c8facd36cf))
(br 141
(br 85
(checkedBlock 7 6 10 0x2751f3bd0f3915b310878f8ef17e873522e9a88d11a5f58833a3643370ad90e4dd4f52cd6f3778ff1fe36a4c90ccd360812fac4779172fa027959cb4a794f137539991f13635ccd1a14d93a9c9ba6cdb05)
(br 89
(checkedBlock 6 6 8 0x93a9e812b697a0a56d472f9bc57e0a8088fc14be1f45f29417e9e93c14fe0d6814dadc9389d1f69e2761e2972726ca514b53d012b9f65a93)
(checkedBlock 8 6 12 0xf30ad8084695b5f9ba7c29f0182a6eb713e29f2f0e3474389f90fa5bbc4bc469625721e8777d3c06d3fa94b125cdde68b075404ff2950f05f16c530b6451654aad4384bd05afb8c2783692e0a2b4aaa9a15a6bafb8e5f374f836cdca397356e5e21ebe57e6e077afc04468ee4e4db3782b8d6e9b0adce5c62343ea9e9e56d4f24e49c97d3cb6e3968ef0ef98a5b4f878a51f43bc973312d5549ca2e79db42dc961e5374d978bdd1c5b92ca6c9c535399789683892eda9f4e68e9b829b66e93)))
(br 129
(checkedBlock 8 6 12 0x2b51f24c43a0c70acc2cc835bb0424cf392820c96f322e939b8cf8f9ac28eb78f93112624d0f432a71f879054852f08d97a7c94a422349d51ade6e9b07091b33a788bc052526a988cf236430fa1841dad3509b20e6b53125aca9a53c5b563574e22746d0394e91a6741d4e6b050469cd06286a5c062e0196ea8780a6c2b64211a731e44699d0e83a9d063e565632a64e85f46a9c568a58bf770e233d8e521cc4097c242ad3f95f7092cf28303fab642484f21ac259e48dafa6e6eab)
(checkedBlock 8 9 12 0xa321d055bc7c45c5c9b87d236b62bb379384966a3be5a2c48d1de939bd6c82a8228305a796b9b94d4868727849210b397cb62a24a46b5c5347f3cd0c4cd47b594b928418e12facc52d56d7adcb45764211a5ba7f21ad9334b42dd5a56d1b21558ae883b6c84565c21b4234be2345d25a0edb2da5cde2e16d90b044b69e52cef9b8ef4bc0e75d90a5a7925a8aac487a1a2c538810e6855894b0ae1cc7121d0d0e19c3a97cb304d6bb4f5364ea724250c43d6e5aef3caae1ef3))))
(br 96
(br 91
(checkedBlock 8 6 11 0x3bcdc4ece44cd047188ba4cbb2d106799151e71f26f172ecf44188346d6611f27a7779cdd1b368a721446d667b0ba774ec1476840d239ec14db5506bc96968d91b13a8fa1d3640c35cef10ea7919ec8286d4ea4dd6414a6c6c4d93d0db0535a75e64ad231179687b91cbc12641cb4ba4b4da45c8bc8c1ac8a2ecb4fb2171cfc43855a147591f81a1dda136990c2873e92d4f4778ee24f3d53bac9e9c67b1c6832e8e302c9cdd6798851fd57211d64da36206831fc79a0691a7aa755c14daa5)
(br 77
(checkedBlock 7 6 13 0x9306d55a9467823ca33746d3e4995623c49aad4a33c28a4cab4ec14678cf4b8cf3cc930933fcda9f13e23c4536aae6e6b09bbcd4a35c6b8f6ff03691cde0db4725bcd3235d26454958ad9bc844dde647678ff3551b09340cf337cdd3e06a6d0e445559e438d1579879c566627a2ae87211af258195340cf327b3313a7f95743878ab19e3549d799de3e4ce3687)
(br 119
(checkedBlock 7 7 11 0x13341a468729c4395ee307d4c9355281ee972d24645b8c0bb2d71a942965ad557bcc968484fa0df1b969e532b324622ed54191b45d233988bb5445ce7230e65364e514acd0e2f1b5982571796b549a821cba52d65559689b9cc870f25da6c6de69f2468b8a08a08adacaba79a1c5c584505e691d74f327908f347c79c6ca5a871754ca0a972748d0eab)
(br 147
(checkedBlock 8 7 13 0x1aaf312a3594a46d0ee314a38c82a1e91bad0e0b0c1646eb12f7d93d91b8c264da52bccf6a71d60ba951e6829b54e9312b6a92d14e9bd363620aa702ec154e7325a45e7a24e0a8f758f31e61c47f0a22ea9e0a731712ea1227a296baa2c8e422942ea9e0a4151e8325e1ccea35453a6e737985511e6d82a4df69f282414d5a6a7a25a4169a9f0499333d2ab54f2b313d2f90941506154829b51e1062793d1e75d20c154a106ad0ea568aa9f041a94fe2a9b4f2ab)
(checkedBlock 8 7 11 0x11543df6931aa1cdd62b4a57da7c6a9238d90f45d1b49acc123294db050be15d4b219b852a47050b320e46798b8e343aac242fb498ff1cd3e414114ce2146d2b9e47695a1d51e87559c435441a6e27412d4a6d53aae4647d2371855cb44591f5593b05052b8cab13e55cde47091aa06da7a9d5613eab9bc3de64dcb310a4e89f36a9e360ea4385d82a7c4ea868fa56cf10ee315e27449cdd9e21ed526f1b4fbcc8291b43843eb2852b46d3caace335)))))
(br 103
(br 89
(checkedBlock 7 7 9 0x16e20dc25a46ab84f32d0f24d54d26ea70f11f49e0a8788f94b93c14a1a4f0f6a893a3f2d2962b72d8f94b93c1652f32969591f297171aa1f6524eadc9624c8bb846aa5245cfa0b7a5c7d3b052870f2fc0c51cbe0ce53d474ece52d70884c9536fb)
(br 125
(checkedBlock 6 6 10 0x27c19cbe17c3b43a4c253034e52d2e9294b539408ff4b61e49b8451d378a8ab12e9b9988793e8b2ae0621e4a62a8b04b4793a1c52540a6de6b1)
(checkedBlock 8 6 12 0x12726c4de2a87d0ca3081479262525365a8122e8f26f0541ad487a8621e43c9b3690f3ba4ca39ba56b725214f270f71f82a1e49c8b9b89751c0fa96a063f0543c1dc960aa3c8539693b3340cdd364ac2760a053a060b4d9b8a714f3794c9d6a23f0543c8493d274ee959091061b537059fcdc4266e25b5b8f875db54b95ca56ef308b3b843c7d254787d1fe559170f5392b2868fa56e15a83d83693a5f55c7c8795641cad6f03)))
(br 141
(checkedBlock 7 7 10 0xee49c3c49d2c5366e5e443d554d988a9ce65a94cbc15737aa89343dda136499dc26d5e7d06b288731ea355a4a44395a4dcef46d565b210e324cfa29ca7acc96a524068a244a7859d7eb65917672774e84dd5b4dce4adadaaaca51b05)
(checkedBlock 8 7 12 0x4b42c73d52c3c4ac959ae2e1f52d2760a12db1a571714e82c3d5723083829232829fc84ada572d8bb8c2444fd4e4e53f9bb8e46246969cca31234b5de9e8a31ae6ee320a96acc35cae2e07390bbc82a42a70854b54ab387bac498e609ec7d0729828e314595acc7188326e6e8fc149792f718ab26e3e4a4aaa8eafc8657753392b1663b90539c7ca1a562db411469ec8d4b8f8a326e6f294e8831072308717d4611a2ec1487419054dc7e7f03))))))))
(br 128
(br 130
(br 147
(br 158
(checkedBlock 6 5 9 0xe102d36d649d16645cdaa51595ad5f758ab7d9e7370eb1562cce64fbeeb23ac52bed43b8d140fab3799f6d5)
(br 150
(checkedBlock 6 7 9 0xadc2cef5d2cb4113a504bb71143b881876b5fc2ef34507d8dac70caa7d16f2306e2a52baa2871b8859d4d3f1669b90b63d76727d)
(checkedBlock 8 7 12 0x53e175949430ebe31cb32feb624cc342e9f4526aa28a9d0cafa174f0ab2ce3653e17599cdf45782169392afdc23ac6aa45450565f6914f8fb3bb0448ab6a183992343a2aec4dea6515f63554585afd1a18eab30c85afc651ab411e67d85b9874f85ce435e16758f31665fa4c2fc5322aac638c79a82fcbb5938b0c59abeb748c953a24ca32cc59b0c75953356863ac7dd0d3f9289d3ed0ba28b321679adc4eb0c3ed0b4eb1e73731e6858c77dd3cfb5d)))
(br 112
(br 141
(checkedBlock 7 7 12 0x1450b759adb4107759a9e2dc2dcc3afab33753efb3918653c67acc46afe8e09d1b5365fd6c6195643c7c499874f638772756e2fcc31153e85b9dd3ab39bd34a996628f5b50d37b18c319775a788f8c3a1a9f755b4b985f98e93126c3a78c324c8d18e43a96db530fba38558a5176db538f85bacc2cc9a2e8c32ceee99ad85f98f5313ac3a7e1682234a29742e8a3afcbb46d36e32d)
(checkedBlock 7 7 11 0xab8c7a3855d76662fc54cc7a0a965b0b0bf75863b2e6651c51d7f534cd4f1d73705d5d9974396c3c9ca8a496164f6671726a3ecc35b6824d5151761366721d565b98733a685f9768d0ab5989d6190b6381946d52aac274bac3a9d065b1f))
(br 117
(br 141
(checkedBlock 7 5 11 0x11e3cd3671a7c67986770cf9f85f9c68daf8ab2b2cfa1a9c235c60777194d505672f0931ddc73fad871cfc7193659d7e86b7143659661439686f92b2eda0b327edafb12659d6c3050e5bd0d3627cc92ddc61ec87166b75fd1c33cc329e9a30c1de9a536b2cfa18b333c45b0ebe13671d34b3282aaa8a28a9dac9450aa228ba9da69dd6f37)
(checkedBlock 6 6 9 0xbb50c5599f374bcaf8e7159a1b3e6e4dc1cebba1d14b6b8e5f2125e4bd3f5f92d17f2f08d5f96f3f718a9a6ca3afe4b0b0b79b8add4d2f16655d0d379095b28e166a59edb421d3743171a1cde5b0f))
(br 107
(checkedBlock 7 6 9 0x11f2731708d8baac4f45bd35394862ee318e9082de7f370de2746d9faae3ef30a529ab6cbe42fb0c72c65d89d55d4e6a1c7592964238ca523430e4a9d9c8c92dca52a6718a1aa7210c754e4b4152db65b0b)
(br 97
(br 162
(checkedBlock 7 5 9 0xb68e3abc2c9b8e3a18a915b5b89da1b8c59c65d7efa564a5dc6873d99c5c16e1f49d4dd7eb638c7714a9b07799c5e864e414b5f2de832da794d09f29a77bba2f431c65f91e274378ce7d4d9715347d3bd7e6f1b)
(checkedBlock 7 7 10 0x47c4f8ee5bc6c9eb548f85d2ea9d8da729124a2de2a9692d1c66ad7471a366257199d36429c9f443e7a22cc71dc57e369f236b796a9487895998e322e454d5256673d2e885a5487a94da26ca78e3a6a6f210d546e8699c948794338e2e85a373908badc6aa6e673d3e82ae671710ba0a6a99c7c54e4a9cc6d3b59))
(checkedBlock 6 6 9 0x2be0fa46cde42fb15f46c5c2dc2de5e8d7185b84f99cb746b8e9f0b0e39781bc9f0aa7797b8d1a51cb717157d373313e5bb8e9e1569d234719661f48d33d375f08d3bade6f1b))))))
(br 106
(br 158
(checkedBlock 7 6 12 0xafd144dc57e6e8b7182ce4f41798e10afa2c791f53658dc33781859c9df71515e6185bbfc55c9c3595645cc5c630d31384a18b330c52aae5727a08c310330ebf4526651656e19b8c33fc4ad665fb841ad861f4e12956727a5c5c3ca063fc3053255967277d89aafc5fcad870f)
(br 166
(checkedBlock 8 7 12 0x55a160f6a35996e99c7c2fe572109f2ac4ea4d8e274855b8a0b1ca090ab74386f24c872dd7f1b22e2fc5f96ee326e77ace3685abc4d5315f89ca671f10e26e675fc6d3628c40afc0af1b5f9e56e0a39ba6c3cadcfac312a6186196ee38b89b93797b8cfb8a8a726c6394e31d36fb8d89b1872b38e42ff15916e61ccc5996e3ed0e30d2b398f85990351cde2a31c95bec30d2a454f3378d88d8f2b730e1e43c49bed0b0b324caa24d2246c6d7ee1)
(br 86
(checkedBlock 7 7 13 0x38cfb0e397d0443eb20fb2ad0e2ccf2a523691a0c9c798fb438f30f321cabafc6c9987731e970b4d86f2167da1c858877d9e6930f20a64528cbf1ac7948aac1e54ab3938a324c8dacc3de36b71f68594124cb38dafdc32508d1e685a1eb2194c71741fd56795289302991f2b9e556c7488931157db1dfe3ec59bcd0b0aea2e172117e50ca1a96b1aeafb43c3e6219efb3cc5facc498935fc3dc335)
(br 78
(checkedBlock 8 7 14 0xbf97bec2ac9b2c8ee2e8af2ac9badcd630d2a18e9be046e2bc3da6c71936b716ee116e87089379415baac9a2b6ff0b75fdad2f54c5f9fe0e6bf3255638c9b13649cdebf6187b97f5317e775bd7e631b1662ac61acd1216eff0ab2ddeec3718b352e5630d7f170bf17eab7d95d1c22fc7955cae1e30c4d95e61bcc4acbf30d2227f7598aac61b863f351567985596f5f8d8accce162ac22556c72dcbf938a0ab259c6cacbcc5fc2d5e2b279236858a0ab31b42d5e49c3992b56cde5b9371bafafd8725)
(checkedBlock 7 7 10 0xfb1c23848bb0e96b512b3ee73151ee28e87257172622d4c32ccbb1ba588bacc38e2ec909b8dbee5f450b326ee38b9378a87ba6c57d2c60bec798a37dcfc85a2e4dc70beeb279928af087d66862dc9b9b8b338e4e7990d74ae8fb1f76d9c85293eb712270afe8217e17e91aec9e6a28c558ab718957db0438d1b438e3257171571ba091b14a4d95f2128e6eb7093708adc2c55a16e357afe8a8d)))))
(br 138
(br 86
(checkedBlock 8 6 12 0xe711e4d8eacf1de9317eab1ce39d4a49956b305fcddce4986597f1b4385fcdd568b12f7192f51e369f1c659adc29f1b38cc7ac89f0ea2eaccc73e9352345988dadd8e5d488b30de3988336aec4792d39b1c38cab5d9e41e6a1a66ab63a1d4b272820ab39dc67a1d68614a49df6bb25ecb9a8a50aa75145361f6718874d9547db04a395b9a92fa1b2d3e242fb38c97d0c54caa50ca3288e31975350d0e9b0fb5d89921d973545843ccd430a3a1b2c9f94d998ab51bed8eff)
(br 82
(br 158
(checkedBlock 7 7 10 0xab2644285711532609f426c65b85561fe71aec4db0d326d0fe3cc79957273864a07dbfcda3fce32aaed322e32709b95c6f71c5c1fd273d8d749cdef360a542ac9a42871a2d9640c8bb2c45a5ae360a1c3ad863fce35d8ff38cf30e34593ec1468f32cd6e1337faedc25d)
(checkedBlock 7 7 12 0x1964d9f671a3739125306860c14dbee7e287179cc8459881a573987cbc0e632879cbeda29efb4aaee723cd211e69f13626c90994e345a1c3ce9e45d3571a55828d0ff38d825d8938cebb55879aec4c9c246d0ecb0b34c91bba8b3196879ca242e9321aec7798991164f98e4bb847fa368765d3cb48cb1fec131d0e9b18224c9f2e89b49de616f3929eaa96754e72c143b8e5f2d))
(checkedBlock 7 7 10 0xc39b8599372f1864bea630d539595f54c6189359d1e36bf96b84928b325672272930b74e4d69f2886792b46dc3650515b94f4adc3394089f0ce812b25188d94c9b4f86199c70a8d0325304ea075ab2f340adcac8819c8b396b84ba7d)))
(br 146
(br 86
(br 112
(checkedBlock 6 6 8 0x216872ec42d26bf1f6758eb5fcdc3dd223dcda2fc5fc9e16ab126039a96a68b658b37b8ab1562cd6e732a6a3a4d7f1b)
(br 117
(checkedBlock 6 6 8 0x39c39cee872dc5b99e1973343d4c2dde65355967cdca39f69b947504a394367bed0e2dd7f1b17e458c94f8a52fcdaab)
(checkedBlock 7 7 11 0x8ba36bb1667d90ec70775d8851e556b722e1f6c707a1caacf211f32e5a51d4b4cdf6c743c2c97a9a2aea63cc4798ecf09d196a640cfb63a1ca9879598c736aae3e23f4b27443aac55a66c7858a7a6ea0bccaca970b15643d4c678f779859914639b5575f8da6c5663618e5d966b726e33cbf8da4c859661acbf36829906870dabf22aad2224cb317659c5c5d98ef323663a1c268ca072b31066d3caad4b27)))
(br 78
(checkedBlock 5 6 8 0x408bab721657d365b815682bf0ab354084790ebf08ba04875f954ba023a3cdb0b20659a6ceac3)
(checkedBlock 8 7 12 0xeb26c4d89bc5d87311367b90b5fb8430c3ad6e49986659b88ba174527e7bb85024fc21ccf8592b8bd14a384990ecb16657b3c27c7726dee4389f1dcf2c3a5c6eda7d1d63ad5da385fa82e1a98439461b57ee11c25b9022fd473a8cb5284fa943b97e8725ecf0ee5fa8e2fe82e12ed161610e174b77087bb85e62942eadebf411666197e126cf24ec3438bf5bd4c52cbf6184fa1cbf179619768a48461bdcf313e87528b33dcbf70d1e372d)))
(br 141
(br 82
(checkedBlock 5 8 9 0x26e97710ca30cee9909b65bdc65a1c1de4fb8c33995264790e38c2a932c32ecee5d)
(checkedBlock 8 8 11 0x9916e5d1535565eeb0c32dd3230dee23ca78cf3ba4cba1dccb43bfc51d4f5b8932cc9f3c8609d6aa7d061d2e82a98c32debe0fa61849ab50f536781dc73a9bfc619fe954ccc4678bf32d0e21d861d661a04875b89f242b71262e92acf1864f9267509b2dcee4fa1d8230c9f2cc438870b677618e623cbf2a975334513230d0e2042eb0dee0babb9792f25f4508f6192624d6f4111e24d6747051cda8f6196e49d4749d4d7ee1))
(checkedBlock 8 8 11 0x294e62563b9cd334519e32c9b1dd32aa8659064dd1e56ff1c65f8077bca668abf186e3ad8c32fe57271c242d8619efb12697bac75a56c39b8498bf5bbac9597ec30c326d324bcba43a940962ba4c5d05d61927415fb86a61f654e57211f665cbdff0f1c22cd861c228dd6cf14a70bcc5c5c29ab0e6e090c2cb74c8cb43a946081ec831ddeea54c532c3099176da2ecc3a087da1c36a64599765d5865db8b86a71f))))))
(br 146
(br 107
(br 86
(br 133
(checkedBlock 8 7 10 0xbb58bec4393e648b15dd2c458a99b526bf08b0de9b6489b5b9331934b3eca1a96159a5944dabf49a745d88724c49a672f7d88b296554a1d2cda935fca445879a2c4d8f3459e54a2668f588fb26ca19e68b4f9230e6fb0b6b10f21f7334d916a543b1c1bd0a1d46f21c42a7ce60de504ea5927cf249c1cc1e54a8763917532b81d8f26f0a6870f7428f29f9985295c6f126214deb111e4592d49afc96c9c93becdaab)
(br 139
(checkedBlock 8 5 12 0x79db58e871221bc573f85717e589fe56b3146438919cd3e5bbac7981fb4b63b250e40cb307f63bcd4a3cd034fa2c14b534588b4f8c70a39195d0ecb0e622d4a2c64648c2e9cd6ebb1d665953969e25f8f31465bbaca1b2e6e32c518da3acfe2fccb459750bf45d8e5265052994fe2fcbb2a8da8f1e675a745dbc696930f37e96e1934b2b8919bc2deb2730de3f4e6911e652d963be46878f8a3256a19cc2dd0b235d8ef2dcf332d26ab)
(br 132
(checkedBlock 7 7 12 0x324eb0aefb0cb14739bed039b94340d8e9f1d64a606b71d68183266f4709d3a86d94cbdf6931662ccbb5b93e18ea318ecb43c8c4d83a92332a8cee10e2ea7437cdd1621c9793e8b63bcc9582ba6e958649644b0e257a19cdf60df370872c92b45b25e64ac39c7c4dce649beea608a6f0ea50cae338b13dcde8511f63a1e46ab)
(checkedBlock 7 6 12 0x136afadc24c4ea6c8b08b9ba7ea364bcc21d972309b819334ac4990e9bbac31e861d487398519d4874a526fba3865ccc5bcac24e6eeb978b70ea9f0c751858d46ef65a1e4610e45b1de60c939bec9988722d92f30a34f4aa19c7916e28dde5543851087338f23948c8d5715))))
(br 118
(checkedBlock 8 7 12 0x1773317655cac5b89b2dd3716ebf97bac4f9564a4ab77c8c2ec2ac9fd8592a925a9b937b19374b6a61dcb324e96b77593d2969fd86462eb4b052a2e976126ea597596d6657172ae99849afc2fe5b17a98a5c5c3a90ec313652c93a3c8b21d8645c6d49afd3a266951ef2313e4845666769a795305727c87a7ccec34b2d254e624aeb32d143968a7d0e4250cac9ef4fb492d0f34b16da7c86a61ee532cf534ae4f4115e4b4a5d0ca7a46a589ba9a873136afd570b)
(br 126
(br 133
(checkedBlock 7 6 12 0x6198ea9cb4a7a8655cb0d1c57d4cde2eca1aae2de9f290a5b1a4e49d4f9ca82a3d85070509d5b84db1c5054f52ca447a521052589e9b20a534ed858625424ec220507055dd2c4ae82257417b941127a09279cd4d438295b0be438752046f21caa204c94288722c795294c54e3e9ba5aac618a9a4d355585ba6cab14351cb28ba26c8f3ad2cdac32961d4a5ad25136a4d3abf)
(checkedBlock 8 6 11 0x2ac5dccc156f784cac618b0cfc37d8d3627f634a5561614ae8e97bc44aa5f418a94316e4d5574b1932f1932b84bcc5fa9626ea5ca5417992baf8bf0f61bd374b26e4a696b7a9c0c94956a58a08a59eaac94895156750fe458f2a5b082e8ab23d4ac326e5593ab79ed2de627acb1299c865a3f6db08a0a967a116499757f4b819432bf392b6a38a5a9cb454ed21573d2fec3272a614abb17ec317eaba0d8c798b707f22d2a15cf2a55989d28e791767710251d532e94a8b61d2e5717))
(br 130
(br 78
(checkedBlock 7 6 11 0x42c24df624e16bf1e6918f393a163ed2314336c2d7eab16179926595615587b1f679a3cfe25efb12f84a725867ef340d36212aca3e16c914b8187b91841aae8614b37aae4e1bcafcfc3d90e37c7d364b5392df4352d572734f1072785b0cac89fa6de64f55f13f58d4b8fa6e0648d81758a5a4e16b7)
(br 82
(checkedBlock 8 8 14 0x42c9f8618b6429b0e140842d868b328459364109b2588279638f348c7993f91adc32cbb2ae46e128e0f6459272fa595355cb1d1e730b0f342e6a3cc63a4e8e1270ba9c9c2dde6818c324c8118261a3c6196eab85d3ca987b8b66e3cc7986fa9c0e3e25255d3d4318f472c263a534b2963069e4e68f5385a6cdb5d093a17539c885b1e822b2f3a78ae8c7b6cbc79c7c58d8e20d47a9c2d372d25a22eba2535d4b6be136459bc9327329368eb30ccb478579166f1843da44a0a1448d17659b5573d)
(checkedBlock 7 6 10 0x30c7590278afc1ed9661956174ee0e451a042ecee21cc324d7e5d2a92718642dc28f093858e12870b5faacdb4d1861753e1e66f5587d175261268f13991bc4fe212fb272c321248e72cb70cf4b689f24cfe2bf092a655d664e2fca1aae172d)))
(checkedBlock 7 8 10 0x91a5f3f0937d93748dc34720679a164dd2370d3c979474be6e2c5f69b2165b8f342d23708f32073721670c8e9e4bca3a5f373ed3645d2b27e31cc1a3bec7089330e529792b8bcdeda7d2667994785a5e157232469783a8ba22cdac7acbce9e2ccab2d2b1566572d1c2384f326f174789516e709e4438e14a9345b8e1919b5573d)))))
(br 125
(br 86
(br 132
(br 67
(checkedBlock 7 5 10 0x12f57d4745afc85a3ecb24e9f94d4f4a6a972f20691cfc49ce64fd1ec22bc9b23c9fa3eaba989fa8f6156432cd43a90a2ad3636c924647c859e727a69272475fa18cf2a691c7ca9abe20c559ad6e7e1fc29a8c51a6c67a0e8ec7)
(br 85
(checkedBlock 7 5 9 0x23f5350c489373f11fa9a8617ee126d359fb9c4da9a14a294e64dd4e42384a519735136c99e86b1e43c95c7089b3a90448873bac9b27914b7852a46c655accdc4f66a50eb20aa279cc19c57d7e6f22a469b27)
(checkedBlock 8 6 13 0x8b1cc57936cf083578c74d891cdcc75188323c7f2bce126d9e751464584b47831cdea317e3cd8e8b3e8a3b1c28f0b639bc2ecc77995ce61fc771ce679bd36b1252638155621471daecc73cca458b84de0c75d9fc9b385ce0fe378653baec478de2c4fec779a9491a8e649352865b66f591e74d05759d1e3626d1e22c832949b83a8baf3a1a8e730ea9b63a7c6792f2b69492997cfc386b61d66f4d09b978cf9bd4f1a4fc0e7293bcbc5dc9c64cdde609f3889f3f9361bc7f0da8f70b9c670bf7095e8e93)))
(checkedBlock 7 7 12 0x246a9b1c5585590f5363a6c678ab9b9ce1531f43bac5589f33e8e1d5ce47c5f84fb5536355df474395f12218e8752aac3269a2951b354c7acbcc1e643a96c21764993e59c6c4fb544f90e79b1eb34793c54486a60ae732969b2a6b1a968763a5e31c63bcc5f852cb53363a1e8e4b42a7599684bd534ceb32db3a1c19c879c843afcd596d1dc209fa38a527e968f146d51675d97e4faac518a555b1e4f0b))
(br 78
(checkedBlock 6 6 8 0xab64bac52d2f17e63d1e622acbf2be4f0b143a39921929c9f4a0a464f050b324e10eab9fb1de62fc59b3c6389b3aac68e1543a8b23289a9b2be1644d4fd361373f2ad859309)
(br 106
(checkedBlock 7 7 11 0x38463a942949b609055989b63821e8ee15f82ac9f6091564bac60a945fb867a4d0b37098e12643d1d7e1c2bf9e9745f8b3305d62cc1d6c282a4d2f166f317e51c2e4e14733a7e8dad49fa5642d1ba3afdc27d)
(br 90
(checkedBlock 7 6 9 0xbb27c1445f9d4da9304fd34aa2164da7e8aaf1364bd4728f4d1524dc153e46d9eeb1273f87919d3608785b2cfa42c873cc28f5993c165aa511b10e49afe8e14796ac2811ce4f92751d271b5d89f24c96a04cf9c96751d3949c4385710e1b526bfa38c2d1c1cceb59a2cb616e1)
(checkedBlock 8 7 12 0x4246087d648758938497576770648e68724caba686f1769324eab36855aee5abf1565664e2c4c90f34985d4f993372ae12156a3c253970cf41de3f9376d3e90b1262c5594fd1c5daac5664e63bccb3aa6a392763a1e5a136c93cc1b53693aae7a1564fb0497aec609769b03688726d741bc9a2eebe36cf4fe18e6d0675d98e4d4dc245592d6384f9673d18e7d13d5d9b4fe16363d04559675dcf4ab2706f27c6d9c89f2ce8e0b6ab29327e8f1b10209320c82671674fc47ccf537394cdaab5db860aa5)))))
(br 101
(br 86
(br 132
(checkedBlock 7 7 11 0x10f2326aaf9de386471b0ef47c54e5b0b29f23438aca6b2b7baac47d5697851aa6a1cb6162949f07f48aac8589ad3d433fa1e46c714a7092648d3e0ff1b0753993d4dc0c114fe27c672d21b459aa9ff06acc8c3a8ce136753f8154f2a5206732069b3787f1ccaf535589abdc59c6d9f37)
(checkedBlock 7 7 10 0xab21c21d8e24cab2ce87a9c2c54c43a6e31c87242678faae061eeab10e21d56c785a6c4f89367923039d0e8f1b4384f93749bbe2eeb0672728d8a3968ab4fa1e1648d4b4e44192624eb32d07317e9327287a9c6e2ee1))
(br 118
(checkedBlock 7 5 11 0x4f90e15627d4743c6d367e92377c544f90e11f43b0dfa21c9f2c6ab23e7b87b9bc1b556a98f74843ad16be679bb0d370313177c5c27d0e3dd1711287528082a3b08a354e828125e9f3a91717e8709f3dd36ab988a39ee752aea7946872ce27eae7baad870b)
(br 126
(br 82
(checkedBlock 7 6 10 0x2acf728ea9c7c61c0c4c43393e8290f4f81c8c48d0e31c96a1ece256ab7b87bd0c4e50e4e58f5727250d6184d4c2bd0f4728213f6351ec257d3e0b0b09ca4c9ca1ea64acb6ce67a3dc52e47612c2586733d10622c2ba0d8626e5855b919555357cae8b17)
(checkedBlock 7 7 9 0xab2ae8b8672168fa1ec651deec3246504a998f478286190f458bb84a98ab3de56021d5779a1c161621e470912321c48ceaab85855c8c27cbb2b8b95320a5566b0b15343c8e122168726685bdc9185f9d68e1d4a09ce57176182b90f532c215e75a294b14148d5f4595840a46af9cc5dc295))
(br 90
(checkedBlock 7 8 9 0x1b477a2e1ec871d45f87395a0616af25646dd6cf10e25b5351441cae2e25e829b536083a2c5c06f41904fa811b616a512b1d6360ea6f3de060a3379ef0310619c36ce527175494f29eab9578bce54714710717a2cae16c3)
(br 82
(br 158
(checkedBlock 5 5 8 0x2ac4393e40c61bdcdb052464dcaccb54512daccac21c8b328fa2bc8f36ce62ee1)
(checkedBlock 8 6 11 0x414ef1569b819e168b94e0ae128e978c707b26937217472099e0a9b15d82827cce5162f37778908872166731ebb054d8419232ba9cc14cf53709f45591b4391f46ca3a3f538292f28f1724697aa6a3a1cab7792f18f232571725e24cab82857162674e62e11b45c47ca72333b1c418a60b34744abd0f53708f745d472ce4e62e95aad45112414872ad36c728218e47b86b2272c745d47828c107aaf0e657ce42055e8343d4e172d))
(checkedBlock 6 7 8 0x11753c32aa44393e1b4379547d54bac1ec7d21d924f8bf10f4d2a72d85c242670b46e9a27c0da8f8bce67ae1))))))
(br 133
(br 95
(checkedBlock 5 6 8 0x28e4b4ad70a4c558ab07596d4c56c24568a9ab65ae1499b45591751d46af)
(checkedBlock 8 7 12 0x2448328c20e969b0f71372d41923310a34887324cab266a5a1d5aeb246438734f94a21c4b4e6144d541a6d6e3b4ad0f24ad4b2d1da5692b2b490a965a26cada5a0c7bc8d56c10ab0a326e5a55b85aa2ac2ade72d52879a94ab56b1c27cb77588f70a3616eeb126e10a99fcb7558a370ab420d4aeda08af039974b77589370ad48485bbad562adc2ad077a28a99ccb1aa6838b94718f4b798a2cbdc220d2125556a596aec5d849906eb106af8b831e862de96a3a5f09798952741d55eed2b556c9))
(br 132
(checkedBlock 6 7 9 0xbb324ab1474f9532a7475b92f28b474a41cd6f535d8b725b5355cac0bfa1ab55610eaba9c6c15b5955a3615b5914b2f5d8b14bca3ab592f3)
(br 139
(br 117
(checkedBlock 7 7 10 0x2561cea72d16e51d3e58c4bc49a0ec6f113e5bd2c519261bd062dc93a9cb576b51565992b0ef4b51d0620c0ef4b41abd9216651d1c958a3b1a4628e966b5bb540fe7324c55a0d9228e9f2a6a5841d2e3eab60841a4ca9883a5aad76ad)
(checkedBlock 7 8 11 0x1532cc598bf55c8c5283dd06102f739d8d5355cac2ce36325562a71b5dcc458d5629779a98a0a9b63127532963b4adacd0c506c625b872fea6a5aec2b3638aace360abb1a82a5aede72711b5994746d2b236ad5f92d05fc6d2b96ad49c88fa59e24ae5a2fc294ff4b8dab576e1))
(checkedBlock 7 7 11 0x17e59aa654cab958b316e4ad7eab9191b236a9a82bb256ab095d1eb215a91a0bce4e4bca312d558968a391aade614facbce36c71568da56bf0b7a08bf4bcda2dd1b968a9cb54abb7092b48c95cbc4b495bc68e50d531be5e55aec2b56e2dc7f21d2355afdd715)))))))
(br 152
(br 126
(br 143
(br 101
(checkedBlock 7 6 11 0x2fc63c8c31dc231e161c6214aaaea7563c8d0eb12aa38d0f428a9a96bf4b52ac3123ab94b2fc6b8792fddb5318643c8c58eaa3dea7353a96b1ae84d4c6190f2325642d53b185de1f639e9ef354295348c9e90f48d53abcd52aab25a9495d4b6164f54b0f733a5b535588712e5598f4b15643cf646a5)
(checkedBlock 7 7 9 0x31c1ccab4a90f0835b9574b52aec2ae1614b0b146b71534aaad7612a94d2c54d4a2ad534acb586d7052d4ca3a9b0b9695727b533be4625eb72ae6ee31da20631e16713a84d90355cdca79a9aa42c3990ec32a685aad2abf))
(checkedBlock 8 7 11 0x31e6af30a08a5a5aede6ef2829b87baac55cde6ae30775297e2dc992acc37bc8c49de25365a246c7979454b44590f2332d7e1ee4ac9c274c3a5aaa2ad2abf05597f534acb5af0b1e631c5d9dd2b26695a6d6216ebb2acb30c72dc7f598b7a948755c8c5d84b63bce9651c55c8d7e1fe55926751262fd562fc85b0d3b3526a2dcff9e8bb2ce5e8507fcaccb2fd561746f2661333d95bfd86951764cd562ad865bcaeca49498f0b0619967994dd69612b61ca42ad964cd4b06715ebf2b61bfe7a2ecb397a95af0f))
(br 118
(br 119
(checkedBlock 7 6 10 0x2a65152954d7657c7bd4d572b26e5d89b57cafaa6ab64c6c46d435597646e8a5153328b1b9b8bb1771b2f23dee2296b32b968484f7a1d7452d16471709911e8da6d6a558399362428529690d85aeab648ab07355a1428c7ba0e9610e41a6e5ad55b84ace7172a6b18e64da971b07352a2e4b5aeab5d88726d7f0b)
(checkedBlock 7 7 11 0xda30c7baad37352c6aaa42504b3d56128d8a3aa695d365b0b12954c9aaacb2abeff959d62b44aa641fe55d0ecaaa9c46597632d5a2ed324a4ab157b2bfce335918bb1c455895d4d235dc9c41ade2e49c4a8955d8955fcb48b89b22e935f843d8493d35869d0bba58b2c8e422644ad365aff266a593590a5a246aaccca7c84aad2ec224e659765f9d48512b93a5a1b57e95a6aae16d7))
(br 106
(br 125
(checkedBlock 7 5 9 0x29cc71565a845ab4f3127568752b65b590fa77a8d8e21d472c7454fca2aba28c9da6c9c22d5aa39372d5fc2c4592659893cf4b34a83895f9eaac27d061dd26b521641956c7438ab156732cc22d2d70a4d7f0f)
(br 119
(checkedBlock 7 7 13 0xb32ac5b92a3ac3bbcd0f4d0f32ad4a294734a8f343cb459896aae46bf091abe598e651bad6e5f8ab4dc5b957234e8518b313e2bf2f37b8ca33eade9a2fc7196eeb1661fd56a596c5c1074b48d6e3c5295f82cbc4519064a4ab91d153a2ac9b21e2969b21cb243cfab710f3eafe9a54cf70ab438872a6ab4db1c448ab5284eaad364cca1a0d0eb72aa4dafe5b0b)
(checkedBlock 7 7 14 0x3fe6e26e9193f22d239eb0ce2157234b64e21c488711350eab29a968919927112342a0e7ac35481ccde3f90e2fcf717bb0afa51eeb3d9181de7f3d19345afa5b5b0a33e91ba6a5b37121a693f50461abf239e8c32965a835bc5c0fb21419212fe461c447c5bd1c4dcfd4661c4d9873f90a0e5b0b)))
(checkedBlock 7 7 11 0x14733d170a5a9c2c20c9370937a392729b0f7f83993647d0e32cbfa3d4c93a8e51e9b4529a2ee96ff85bec2fc3ee6e93a38b332e4646c95b2c09339dd68a126bf7094abb8b89f2dc870bf498eb2567326d3e2fc28a6d6f4d1762ec49afc49a6e369985bbc27cc31964f96e51d874d858cb10b5896eeb0bb2ea94a695224c9f0fa3b974835bb0e2ee3))))
(br 158
(br 125
(br 138
(br 147
(checkedBlock 7 7 10 0xaf14aab1ce3d8b0d1d2621248ab556bf0b12641074d2aaad5a3fc3caad4abb1321d655245566a8e352acc5695e0e2ad558ab1569bab453b5420c7382a958229c53a95769f2d2a3855d8e8221cab182f3ac811457559febb20a79b06d62ae9a95)
(br 70
(br 161
(checkedBlock 6 5 8 0x8f3fc7f95c27c52a2d923fd9627e8b5fa1c67956295162733f22dfe2ae12a709f918c179827f2364a1dfe48ccb0da3989533aed56d7)
(checkedBlock 7 6 11 0x47c8fa5633e6f4d0bf2ec8f9cdce39cab33e6f53047aecbf368c12ed3f4714fbaab21564dd96a5b082ed4a58e837508752d85fe84cd4304c99b9590d541b3c1cd5679b5cbaac30995833b2420cd72a8ff1568333aec23c20d4a73648671bc738de55a0c6b9cd76af1ae35d2ac1998c1116bf1fe4e5611c655d65af3f14e2adaebb05d9566721d0627cbb2adae22c7b19cbb53a96475f))
(checkedBlock 7 7 11 0xa3a7cab2b2a3a1c95c2456bfc48a13350bb528e34dd5a0296bebb91dd4b0d8dfe8487fb54758577f8c92fccb43865a1daead14e21d562ac1cc9a9f6087192c572ad76a5a19fc6a9fe558870d771956a5356be3248f9f41e53e3690910e589544b90ed538ab43e8da2f8c121c9aa5b68c12cc649095866a324cfa6ab45589f60a966e9b)))
(br 130
(br 145
(checkedBlock 8 6 12 0x53d84a92722c2874dc27e8a2ecc19ca9ebe09f2ad3953cfc9c8a74fd1e86eb25a9c8ac8c1b88e32eca7b0cfd2d04fb04bbafce51ad71452ac1561753ec148b56b214b5d0ac9b48d55aec6a86aa44a5aeb0672192710ab4e8ab468bb29c9b94e9f2ad4ac114a4e89f2ac5393e55a9582032d6cdea513f4504b46aad7739b88324f69d17e29d768d07b27d927d0a727d8207325a9d76a5b0c9c4e5564b435d573f5f8418a746aad76e1)
(checkedBlock 7 7 9 0x5f853a7d768d1760e76146ca409f39b05e7371ce1c52624d8208724cb36164a745d8b31826d08a25a35e6ab176a38cf10613b094b56747053a3556bb7082ad76e715e0db59558955d8911762bca739956a560bce4f1f))
(checkedBlock 5 7 7 0xb58b3a3db41e467b1b842aca7609667f855b0449afc5592652ace4f0f)))
(br 113
(br 138
(br 82
(br 130
(checkedBlock 6 6 8 0x8507ec8c9f57b2c3ae460de3dc8dae1fc2e9be2ebb10a1af1f7eb0c1bc91268134de550de611172b6acc8d765d4f91727c27ec24d20c8b92375aecdab7)
(checkedBlock 7 6 12 0xa0a64f32b28b95f13eb745d27b8a462645b8fd5389b65aae8220c2dd5a9916e7e85b8653fab4659aefda08b7b889322c4d96432cb725a0ec2ab9b9e4234ba1bc7f0df276085d0fec122e93cb4304f693c8de628291bf5562ec478bb2b8c13795415d767f4ca5411695608a71829b0c23289aab6491f3fc11d164f845ab5372f45c4f8ad458ff2e34f7ec8d9687))
(br 106
(checkedBlock 7 6 8 0x2bc568ad3cbac25c9ba148bbcc9ac312724f234c89956923799f42add648d17618c37fa2c7f8ad9374dbfc9792d8b96d0ba26c14f2eb5b848d0ab725691a2e45d6e83033a1426e7e7d22e795bcdd869f)
(checkedBlock 8 8 11 0x246bb2dc9385bdc60a58416e7d2edc646c313e0dad75f96e47c759af230b77585ba0daf175d89f093c8d4148aec938b76bafdfa8d17e42592176990dac93f833afc27caabb4687994591abc55b5c246ab5dbfc4394148cae08712e439f6e32324693d04bac37ea549ba4e1f4938cb7f955321b59227c4c883289b56e2646bb244c9544cc266a1324389aa12cb4f9c475a12579222ccf2122835dadcba324489ae3ac715f92343aac09bd85fe5565a7d1aad)))
(br 130
(br 145
(checkedBlock 7 6 10 0xb888d2dec33f13f4a8af152c313eb73e89fadd4b391ae9f93f3f6e34f0bb2dc25686c3286eb9fa5a0e2ab2ecc317661aa43e80e69f489754a4eade73590b0d6d6e1ef5b32e867e8b727c3f6e2915793905b9f6737113e5d93fa193727ea75bd85d745)
(checkedBlock 7 7 11 0x16b16f635044b9069984ba94b77edc4418bb16ef3968ab25667591865ed6e1bd562ec9f85dd4c37d8dfac30779fa06b7418c3186bb09e3386f7eaad2ad71761b5920b1a542eb5cde2ed4afd11e32d2e254ee43d0d86207472076b5bc2499a5a1f455a7672065d0e6771a293916eb6cb5ae17137a5abb08727e669caa49ca5a2e2712b29ccde66b7758658cb55d0ca1ade1317))
(checkedBlock 7 8 11 0x2ac7fc844ae4606755cfd524ad6e152c3256b77f8c113e43992a925a0d75f9195f4b6b64b6da57c37db66eb77592d48c95922ab14a2cc43b0dd648cc9244a555a5491a5b5b93c5c56d37166294955d96114b6595d04a3953968a59bc7e12fd)))
(br 107
(br 143
(br 130
(checkedBlock 7 6 10 0x2cc9bb0c2d6c3106b7819e67b137369861e23053b5d0c34ecfcb58b79f8671bec73779a6c78aec1b5925b86f598a1ab2852c6a582aa346d9fd8646ab0b34c92309b37b0cda50c3790f531faa1b0ce648de21fa950732a8da8d0872c6671fb09a1a1556cb)
(checkedBlock 7 6 10 0x25259c8c2a646ab25221556c316e2158632c6596e8525557091d6659092a4b755c5c26ccb2ad1a428e15866a32c3d97699070974f6c32121970976a6aab4a8cb1065d88365ca45c6a650c96d4c438f34b8baad4afd0c370857bf4eb8b8e13cde24d4234da17e394ad344891a48e6e2466d65ab420c488da7b4a90e3f4f245d4321c7942a955715))
(br 138
(checkedBlock 5 7 9 0x4a93f46c8c57d3e1d6735b98648cc37084f96e529876d8b846a9b1755cdc56523559e6f1)
(checkedBlock 8 8 12 0x4a459c8c45aea96bfc5d88539966b7252c314d3692142a5a2544d96ea512b6dbaaac2957596c5c5585dbfd1717659a6446aacc3328cb2ecb32ac994a8b730c5d966991965d96717196468a75baad0b0913779852acc29576ff17659adc6585701385e1d95d16ff4ab0cb68850ff65a94f214a7b1bc7fb2c848afc266a2edfe734aaae1e08b1664f86f12d52eda5745b2cf2a50736589f295665d8848795295c469cc295966f558a50ee13c2969657458e621ea5a2dfe5d61a562efd)))
(checkedBlock 7 8 11 0x2ac14a97878a50da14a6d55d65930526aed087a14a594bf494a2e19e43d0e2aeb05288776b0c5555a5291776aae8614b2912d55d4c14b4b95c5dfb0905390e4a4ae29c6721d57639193726e91a9643a962e2f33715eb0ac7231232ce6e55a9478a6e3c6465581bce6b310e3c4de4dcf12eabcab4188726ea50de43aad22958a8c33c4818afa5a3cab2ee0ae1))))
(br 170
(br 119
(br 138
(br 95
(checkedBlock 6 8 8 0x871da4ac9bc8d1aab16e4c84de46ab10e234e6b756bac5b92985871adcafaae5709040c2d2ba6932e1)
(br 149
(checkedBlock 6 5 10 0x4bcb725a0ce9546bccab07093e304990de2bab54b2f3c857a6411a7b60a9420d5e9f106398732baad2a51c578af35d572358b2c566162c68e1c34d2965e2ac97d1c97adea654c55cb51abb)
(checkedBlock 7 6 13 0x46d0b0932ddae708ed4b54abb0a3ccd292ba76c8d62132a5908499d465a1c52bcca7ca432e5ae111aeb979942ecb775b8c968ab0e391a1cb775890aac58a430b18e78cbc21d8e18e8755c8daead1c28d9c628cacd4d56385e6197333cc5d8f11e2ad38d0eeb0bba9b865e15aab25ae13ae471f1d64f875d4d563ad1b5b86baac56b2c469ae75c864648c1cd96e11c649bae5f37)))
(checkedBlock 7 6 12 0x4852d4a5761534acad5691894bcc7992b14355c8d7f2d7083e88d1667d5bc8424d6e9b82fce6b724ea62ccb76acb5d70f04f9d48723699758a32fdc213615f455b857d157f2903e91a2b50eb775c842ac468ad43addd60ca8726c28c63a8ebba4e86bf70cb5aa43c536b2a2cb5db0b0b72a6ab95a3e23f0b16e17e99858950a725a573897e7355cac294735590b439295b81c6beab9bc6ddb09))
(br 143
(br 107
(br 126
(checkedBlock 5 5 7 0x1330ab4aa0b61052ceb6db8cb43860b351564ac71c2e5f39)
(checkedBlock 8 7 12 0x26c91a1c96bcc4b6b2e12723065a6118e798c743863a1d568d0cb438b37988d5589b2cd6ead061c2dc65592942cb08bb3fcd4304619574f90d0d4a3845b861a6c61b2e8685c840f25ba1699aeca4fa2ea42e132918e2ecb73985b94385ca6129920626de6c1032b068248c5b8cb60c0e522ac0da26c0d6e85ca6135d2069f8e33cd038a881a7f819ad351b05129918675592b2572d6192330c87534a1a9a4ad332569fd0eb258446dd646ab8a8c318615c8755d0cb784825557092a6accb616ed))
(br 101
(checkedBlock 8 6 14 0x25afd484a991ebf12a1d5fa4b515096a54eafd41476a0b293e90520a9b52a5c205053e89ac0d0b7692d26a96d4dfa8709b9f60a0c13aa6a4ad3985ad65a1b495cb51576d64768cf10e2434726f2f1e35967d0e2aeb0872551a25f3996899899b1e2a8d8294712318f473acb5352161624ad2b6391ce5fae11c20964394aab15631d0f23a189b187410cf9b9f60a5042b8539cc3a9fc254e63f95d5643d0c534ab21e830b769fb09)
(checkedBlock 7 8 11 0x4aa0e9a4fd631471d4e6956acb44feb2564a55bc544a937216953ec1402b9ecea9721d2afd15685843b541593ab0daa9596819d5643d0e2aeb0c326eaba194117f375b89b12b0b106b71298596e7d18e2ad7610363a0d6e8d829fb09)))
(br 113
(br 155
(checkedBlock 8 7 11 0x1452fc5b9092a41227775adcfa3ad4518f09469fb0507d3adaa0af5bada7d10a246c7136b74c95e15f232ddd68d82c846a86f1d69330c6196e13345b69f47992631d3e35490839d7e0709133455ba360b1b0d74f85fbad5654dfe15aab46c2654a35d5a46d3f2f13e3054a50d530eb2128d5aff4d87d046c967d82a94528ff9090907f4cbad7ead5b8a515e9f1d652aac55905156bfafc8c9097e5284d9d70313f1b82adc27d5a6496e4849560bfd1a3fdfb15)
(checkedBlock 7 7 10 0x1fe535870b1fe8d82de5f391865155f210bf578a2a0c1d52e086753ba55872d85b544bd3e558bf17eababc5369eabb0c4ab5e160a21469a7d2945f906ad5b86594f2f2546bafd1b151864bdfe55d454d4a3afe124bc5bafe2afd))
(checkedBlock 8 8 11 0x2ac5f92abb1764a4e23fcff434d4aba5b0b09921655afc4ab0c4c8995897f099a8c30c352adc2de122acb730edabf94830d2b710c39b8b5cdca6aea9555d665b0f25a0e6bb0735daac0ae37ccea6c34a8c3212ab2dc859860af6355cd57efd13e1cd6e25e9b42cfd3a8f1799391865bbb6520619bcab2069a951295b93e559292acf358879ac4ab27ceaad25a1e69b2dd5aa5b48c12ecf3176ab057c8c94c2d96247295d90b02b9c4e723559e6b10f622e061d6b726f233992355afd1b15))))
(br 138
(br 125
(br 82
(checkedBlock 7 7 10 0x9f0aa196ff209bc4fd436b8b320e4e9b92c41956156ef5d89ad3d434dd965729e3fd3e51d23458338a614c827524e552724d246a1a6650d1626c26a2e7f2163a1c378ae2cc7322d8e1d4398f245a1d96b1)
(br 132
(checkedBlock 5 7 8 0x2684d20caa0ca15c6f2ab1d460e2ab5fa3449d3f638ab32c55b1d4675)
(checkedBlock 8 8 13 0x4c90f4712906543cd53758826ceb3790bfc3c8d7588794380a6cb4fb5ceb590398deb1a681cc6f24d5627d5e43d364e11b21535fe27c4991a29b2755899d350eebac9394dc2fd3243d1c5f8939089327f352534758b5c1cc4ca4ca1ca421cd731e87354dd6212624e7ea9cde42ffb69549ba862341558e759f88d9fc63a42991aa32c7fb1d1a870831464f27e53639d67231c639672724232c45b1d62ff94899bfc63c9ca190b99b2c24ccf58cde9a7d)))
(br 119
(checkedBlock 7 7 11 0x11749cdc21cf23689f1964fe46d73ad644393e146ab136458e651a3495851926cb9b93f91ac5ae24c39a342de6e990b748e862de6eab0bf2dd23a1a1dd65526695a8622c55a4f3514346a4f21918659d491832b2dd62ae4e87a08eb11627c8b24d96b10ab93c866ea517e2ae4e2365e8f81bc8b95d4a51cbc224571bd66498af25215d567346afe6f09)
(checkedBlock 8 7 12 0x4cadc0ae794c89f3abfc6b8c109f3a9354cb2dfe13246adc2362ed71534c88d1d642ffb6954468af1e46396f211d6bf4c890a7cea7d05b98d91a357f091965ba945b9373ae422ac84add7e1e6559974d14a5b93e215562949f2ad9646c8c5b89f3a94d8b957376bcac4696ea0a4629484adc4d94aab9b8559d479a95411765593538c8c5b8a32148d55cddae50c3ad9e425573715621d4b411ae439fa9ac8d971f)))
(checkedBlock 7 8 11 0x10b216e1095baddf2125629421c43aadde2948714aab659d63e35c32e3e295df0994909294559968590b958a59bb5c52a1652d3784bbe42ed2465d6561ee8b83dd97178fa96721fe5bd94425de3bc588426971f43b2e462c42c62ecb9ba9652fd1ae15643b2dc28d92b47c7f9af230a593bee1735))))))))))
(br 131
(br 157
(br 122
(br 95
(br 73
(checkedBlock 8 8 13 0x7328e70c94518e7272525d929568aacde1e2ec60d4423412cfac745ea2b196b2c1b4b51ae80a764a2c4a5a74b58e91d4a6864a44e8a71c55a08b1cea67158c76a303176174404f29d598164e3294b41c6a3315685463a810735d85c6daa8aee5a951294953148898d95690e3518ea745469a5465a0f2aad3522263655e496aab711df6919638d463a7d08b1de91378ef3e8a1a2ce219659cb416597553f838d0d2739ab413faad463a45e5a584a3d56528d5888d2527d2b4488fa494b58e92556acdc31b)
(checkedBlock 7 7 11 0x28f2d40c4b546cb12a4c86acb51abb1961cc9523c51cea4b55a8b26566385463bc9516251d6670a2c70a8e466f236948b8ac32946d322ccbb15f5555b96ca4255671b588bb0813852ab36a9ec31943458e6162955d99611b77b2c1cc254e68b2526358aee4615aa72521fca5a750192a6e0687))
(br 90
(br 101
(checkedBlock 6 7 9 0xa3146cf2524a51b59a4c8d873958bb23a95a2e81a8a3446d0e46d3752c4a6c6a5d9d269b1663d94628c48cce5d9ec519bd6225ab10ce23432c75635149aa44d96624a91ccd2d46d0e13187ac526ef)
(checkedBlock 7 7 10 0x4951d296495f6cf10e3ed263ed3e27d9a9b2024f99ea31c24d87920a4aa3c2b8de3fc6d264b41cc6f47c153e51448d4f1b6695128b01047cc4b0a052a1268f25a81809fc4052547696e167acc24e8a7f9013fe5a13f235185983facc8da6d3e731268f82815d669312687136ff23e960b29321c134f29f0ed988930ca8796a5562bb))
(br 125
(checkedBlock 8 8 13 0x1469f13e33c9f4d85064a9f51896c8c70c9422dc32965ab44b55a4d89faa3315388d26613f634cd0f4b4e69b6796924a49ce68793ea724a494ff51ab58e4cc84c9499ca427c93a8cb596b125a2b64a9184fc9445c8d964dc9e95b2514f2749852cf49bcb51f162206999e53e2b45693a52cf36d49c9536c123e12a4eb0433cb14e99451e5a7919f5f9286699c32a4c8789d9ca5a43d2d589bd520953cb3c6acb51fa883e929569052553b397092d1264fcf5451272515f58e7a5454d4f5613ca9e4eb3)
(br 75
(checkedBlock 6 5 9 0x3849b126c70d59692b4f92623a9eb846abbc3bd623bd3ecd91acc5992d3364648c9f0c152877cb63a15b2d8ba4e6e24c182a8a95271d049d465a99c5d8e2a32d14659c8e52cb)
(br 70
(checkedBlock 8 6 11 0xa321e9b33c2c606c713e4989f5192923b0f0e280cb55a0a8aaa938ec6c94a372313d123b488dde5275515531d27518ec3c31d4647463b5eda53449ab44994628c338be93459c6a32d58b2c5389523d62474aaa871b4f853b1c26ca7aaa871b528952028f49823d3f0519647ac48094ed50aacb6a220a32d635549856602872c4b69713075196a56871b8787f82c6524a4ff96a1ce2ad1ae950c64fb2c246be246f28fa9e46bb)
(br 130
(checkedBlock 8 7 13 0x25a4f4a8ca457ed21f4499c6a32d58b2c2d2b0c8cfe384f628e80a3c92a027f080cb4c7aff518dc3d262c2d525a49ec225ac1b48bfae6306db2da8c6d3eb32a24d89b4789925a9513e49a6daa589514f4a889b9498f2d52aec26611bb6965269b006b2788751519f53e49aa44d8aac6c49d463a236951af519695123694a6d9a46d2d236e1252968aa88da16f2938ed44fab1658c113ae11625299a2da95275831b061d7f3ea4d6219a3eac552474b6a3b1b70b2d666f)
(checkedBlock 7 7 10 0xad063d463a31e62a711d6098e9b27a27c49a6c6793ead099a6c93a8ac65a1271b31e62cb1262b48f58955544aaa872d12dac8b125aa5bacc63625a876aaec2aab15463a163694044ac6adb6b351968cf29aacaca2c4a5bac6e62282a892b80b567ab3)))))))
(br 146
(br 95
(br 73
(checkedBlock 8 7 12 0xbb324324fad50c93e8c981bb43a90127ebb1d4dab506b983a3d2df62d413cfa388a452c71258c9279e4a2a966581a745a894c255a2ccaab1e2ed55bfd8c0adbaca6fe9fd4e36ef0ad405662e6adcfc378e7677dc9c59e962741aec6b9953556feaf8d85db54c71aa63d732ab7f8dabcd79695315a4e9222b49d43d9e4f0b2026b8aa9f5aa46d010fb1d5a9450573cd2c355226bbec51c9159c6d7a0df3f26e6a89fbede34b01c4656abeeab0924e2f24fcaf4ba9c6d5ae1)
(br 67
(checkedBlock 5 7 8 0x32c56a4e7311b5d94777c8c2a4a5a829d2d47f29d3703)
(checkedBlock 8 6 12 0x2eca36480e6955dabd627098c818b5206ed58859a5419c8b59ab422d6651af5c2e70155c2ad1ae15a7f3ea747087d3f856b84e6955989d0ea48a5442d223c5c2ad4586b922952d48596681bb53612d40dda1cd034ea6c4e88f5689110b4ea6d2aa364870c8c6bc0c4a8d74eacc4c4fa31c714892370a8d7a6f27e8da5a0e67d24448cdb615887d2c278a544593635d2ab17689b0e65da556a136b5255aa1c3231ae7092946d22b312a0e2c748a8d7a7b)))
(br 100
(br 77
(br 86
(checkedBlock 8 7 14 0x1634cce30de40cc63546a8c6fb0fb999334b5c73d4f9e41e4734f87f19d260fe4ea4c164fe0aa268c120d64f2e30b273378399bc11d3e8508db047190d3e793196d67a544c59e23cc6504318471552b013c4dea30ea18c08e1ccdf692ca74fa18c9f3c8cf206399bc9305a3c4732aa7cfeb10a3b3abe1545b66279a595f2be596cf4b3560652c81d7e362c6bdd64a309e3f9460c7cb6ea5923d7dc628d0309f40ec6e3272354f19fdb5f687)
(br 126
(checkedBlock 5 5 7 0x554a9d9c29576f110a4dd4b3e837a053a3c54b610789615a5639bb2cfab1)
(checkedBlock 8 6 14 0x27c48871cb5aa41499cf4b38de2c427c6fb1a54e65d42c49539db5c72d5289f2633316298b8d6a4d1aa3042a6f232ce3b6cb54a25b554e421c39a7c8e966aa27e9b692db6109365d9c24d974b2723c501b4ac238c71cb6db055a9f454d1b4cd2d146a987bb398725b6737d2e1635e064dc4cd035ed5f58895519bdc654c9f9030fb619ca964267b5f0b51314ad967e9cdb5f69d266187a99be9615e21c6f153a5abe63589f47884399c6f1cc4898d629565885d4c4c6c72d296afc6c1bc87a5ccddeed)))
(br 101
(checkedBlock 7 6 9 0x1da28d5b391db1b0a54f89f71cb4578935a8789c69f0b21f56293568439271b13e3050ee312a182ad1c72d439cd4aef0855689113e3d8c67d53aa42bcfa162ad0b1b09f66e28c5a4b29315a585693eabde2fd)
(checkedBlock 8 7 11 0x58856d2daefd15a54c3eb1c4f8b39ad8e2726fa9d2daf0b1534ce161f45e93a9f15ead27ea793bec3d8734f92639d2353aec4a8b52745a8875e93afb538d72be9b9ac4dd413c64efb037b1d4b0b56a8c18d5a2a439a960a2a4414fab1498ad07352c145065a1ad52d74f843a942a53e8f0f64f92743a55761c45aa245e87f3d93e2f4de9511e3f86b1cd3e216a5378a943ab546236ef1277da4c2662c6372377a7c266ef919277da1d4ee3)))
(br 90
(checkedBlock 8 6 13 0x7d9c633c37a9693598931264fb8c3e8b14ab2e1602e9029559a7c9377abc5d94628d1e38c49976ef538165de54a247d88724e5a25a93779527d658ef152112bb3fa8c17b6193c1566a508f5680b28fa58e6ad7d8ad5187d20a51a3c11b3e9e6969315a46c9ca36ad2374d6793946d7a9559b841ec659bd62254d54388dacce33ed3e2be8712a3ea7e22155516031d0416f238eda4d308f22c8592cd132d25a43887609f54a1967d2a6ad0ad7087d15a4a8fab3b682b51db3d4d966f0fa56bed269b)
(br 115
(checkedBlock 7 7 10 0x30451af4bb2a68193614a2951e4a5c2bd5191b14af15dab4568675284b4dead678712948f9293ca44cf17a28a6752aedfa12251ab422c1d42a9bd628f56b042447922dfa23e962448f9c89128e95a2af5c2b3)
(br 125
(br 94
(checkedBlock 6 6 9 0x8187149b5c6b99451844498d1d3f637186b153bf8d7b3a4e670b2b258ca7598a0ac29f5196956427ec2d749c9c28c51e8ab34788f13ea709fb1a4eb33c845a4c45acccae1)
(checkedBlock 8 7 12 0x27296ac49cb849ca5aa50a36b86b9f53e5b54ac712d1229d378969bd4a1c223cde951669d49896a553ec10a76093d13652cb4498e14f9e566d514625ab3678cb438e12164e54b70b2d2628c8706b9375928226edaa5638a549c18c9bac89b52b1d829f3c90b084d8d339484fccc49d2de2e11ae2169158822d630b52b1c94849d63aca97374f89f22c9b0652089b2ca554a0e396d6459927272b2af85509232a96da9b2c6a5a52e158b0425a954d81cc9d4b4feb1272a5b85664b49bd2c99a96e149b3cdead))
(br 120
(checkedBlock 8 7 12 0x15a25a27eda7d04d9e546ad52b1c6b8ed588915686b9f41fcdead52891274b11c23b5224acde9567acc22c957e96112221d36ed10e498877689e9f4e112d2cdb449bb41f6d22bec25b457d85692cbf4de955888b28c870e1448a32c9313ca7c7e93d7082c9524f5fad7163297755e67ae137a4d5acb0afa1d5a25a9510ead528d51dab109b438b3a6d26ad09b9689526cd712ab37e893136870f2a356a94cabb)
(checkedBlock 8 9 12 0xbb0bda998e91b5c6b896a957614a8e82ca8d2227daefd5eb8c2053e5893d09bb68c1accb41653e6bbf54acb0c14f91d12753708b129452d7e5a5043d9264fd2dfa159b2a7e4eb313a0fab1638d712a14a1c522a3478956baf5c61aeb1252a525a49d3ac10e21c5ae5296593af56638470aa4b08fd0593eda41af6d384da28f1b4e4fa0579f4b39c9cdfb614aac44e63a9e97515379282306b30b0d7a08e380db65a073b1d84592b2b0c7cd713db1a3eb37ea95966f)))))))
(br 128
(br 130
(checkedBlock 8 6 14 0x2bca59eb2c659669f865db4d5a8c7ca2a7b2726e71cb45568a28a26485a8a94bb0b59684dad6a2c971c740b6a94aa8a514a8d23a6d3f5f5d8bb5382648d579bc8716a930bb1f449d551a9f25a4b561b6a3e33424cdf1d10a9c9828daaa9596176a9a1c54d1e476aa935f87f13a8ea5a1ac5a5610bb6d29a3c2c8fa7f26e675a8e126c709367f5fa4c529363e9c212d9bd448eda48e9655a65b273ca7c498c13353e47c9323ecd529bd671b)
(br 142
(checkedBlock 7 6 10 0xe7126bf13ec90ad5997e2aaa364b34136e3658bb7389e8ad12d56cc6ca1733ebdd4ba887186551c4471b06aa6364a9438e7e8d871cfd1b52eda53c4fb8c50e3626c56a7dc7659694b1962634b498bf52d671b13ee3a885f9370338c6697f1baa97959d430cf27dee7d2ce24d7e66d568ab5)
(checkedBlock 7 6 11 0xc91961273ca7ca559c3c8d8cb2ce225fd142369b2cc4da4d7e2ed92166cd2fe8a24ebb20693afc50c2354ea55d8959e449cf27b256a559c3e7ad5165554bf8d8bf518ad15aa56588d9e446d2acf598bf0736697e9b17ea32222fe3652dfebb2aab39677f81cd4a8729e938db2c4d8f75293ee31de27c934d91b0549ee36cf6691b28ccd52acd6b2d)))
(br 152
(br 74
(br 150
(checkedBlock 7 6 10 0x28ea8acc8899e8bb2c21c935f8bf5d94b137471375107b66936bf0cd4fa5d66d50b3ac852acd0bb690bba8b9d65650b32ed4b7591bc4216bd7d8a513d27b5f91ab5761e454ad4568de6487f1bd6aa32bea8c8d96ff0935f852ddea51264f8cf5697e9b5d84c90e55526b5136cf2662b26f2fd277f6586f3343353e1e4569bd9e9b0792fe6f4dd45671b)
(br 126
(checkedBlock 6 5 9 0x4f4738cb051dd54abb17a678793d94a33cdeb378c7c1aa565e2aac7d3d5982cde37514b3d5d84fbc59723)
(checkedBlock 8 7 11 0x2cc18526bf1365db245557e64a46554e7222fb326a621e99dd443d7f511264397ebb14a43d2378acdab3d26e2171fa091f1965d9372a34b4dc6d924dc8dbfca5a6e4dc49d2e369b5a94b58491d44f19e824d5a2b5665dbc456976b50a76597661d3757d36c90ffc2878a36bb2ce86272b377c8eca2fc9c89fa8e171f0a3bd8b377c8c53856b24b54d8e72d4afbbd7624c56962c90ae3790e49ad5961366f136b559c6eaaed)))
(br 86
(br 101
(checkedBlock 7 6 10 0x6b8f12c4711e4ff2d0a34fa164b449afe3a28c6790f4f9e4086594fa5dfa3244391f51bc4bf76d541c29323a38dfa9f4b8fd3b4f227ced7887baa28dc75928525a3841a4ba965fb414b52e215923b52d25b0b1759193d87bf4f2a5216335521326f21c7ba4d36b5)
(br 83
(checkedBlock 7 6 12 0x5d481a4ced2469ebf44d90ecd136518a340d1606951af470a4d2e212a3146b11da7ea1c21f3d3f4e15ea4cca3b48edd443bf44fa6cf28518e668f717b3d0874db34ca19a9b648336064f116fd19a719767d98c4f88793d0e4f49ec3cfb31a6cf2a50934b88b18c935f91b24c8da6d92d510e47552334931da874d88ea4dc2b5)
(br 155
(checkedBlock 5 7 8 0x46c499552fd6633d36ed163aabf4aba96287658dc744d917719f72d)
(br 56
(br 182
(checkedBlock 7 5 11 0x2cc4b8a32fd1663166518a3459bc4d8bf458b12fd66990a3968bb26ca376a1c47546324fb588ed2371d5fa4c2cc6690e9b10ea310e6684b21d7e8b1f65fa4eaa64849c6ce33ec7f9c6a3969d42cc935f9f624c9b6485d9665f8972fd262fd0eed7893d166cd26e5ad5)
(checkedBlock 7 6 12 0x2371d123769291665fc6e3a28c63a375142e5b650f148dfa2a31b8e91b12e2cca3378a364b1c116bf49885bb52d51bc43f52d51bfcea21c5d8635fa2c2ecc681a6c5f89726c1fd16bf334de26d9eb30ae3189126c8b379233b50e3b652a306f3ed4625d0f3ed62167513857e9332d545f859b3459926bf968bf09b96ace7ad5))
(checkedBlock 6 6 10 0x12d3557e9317e10ebf39c9ec3e8627b4b2d48dafd26bb1362d4c9236bf49c0c3c52d9eb8c9692976871a4e3a2f449afc96b24ea216c71121db0b216bd2ecf2f11c626d0b96b254a4756aa3)))))
(br 62
(br 90
(checkedBlock 6 5 8 0x24c66acc556369b146126bf4d94b598f7719395451b0ef49bdd971d0e32a288ace6e08db353e49acdde2a44b936c91261ff114dac4778b14453654a95972d)
(checkedBlock 8 7 13 0x32429c3cb2d620379fd632d59b34538b328e5abd0cb378cb39d621922cc4b6229b5fac5da04f9466f659d42a59228d32bf0a8bed4e31c7965ac43a93e2143290f37bed62b3668a30715492640d3f4b546bf27243d2d13e49c6ddeb313966887bbce142a9d7b5523a27cb3518fb5884db8d922cc51c74598499167953cf45183c9fd672d5e8ed12f2d10f7e9e4c965a945390909387d453f5f8cd246f11324eafd66d5))
(br 90
(checkedBlock 7 6 9 0x21cbf8da6c43966cd16625c9385843926cb236b377865d2ca599b390a5a4d9659c6d36ed0a371837b35661464c9fca9658b317633566a577843963499671b07fb2ebe24ddf114dcb432dee38ccb5184dd9e3bc7b52acccb6691b1ee5fa4d371d)
(checkedBlock 8 8 12 0x13d1f64f8a72cd7a64b344b40ea798782161e794facd9a12343dde850e112ecd598cd539957b65126379da1964d9d464932bf11b878fb3a93eb3668e317ea91c2b317e4386507b32acd9aa75ed5438d7a598fd3ec146f17eaec5daf46394e4b566cd32887996fd047e37753f61ecd14e77aec719653bd66475553f4879ff3d53af4f20e35ecb4639c61c6ef5ec7592a517a06566becc95397625c96825a7d2ecd5984390f2ecc649a9c3d89b49acd7ed5)))))
(br 158
(br 74
(br 150
(br 136
(checkedBlock 7 7 10 0x5dafd8519671967751ae334a5658bd7183553e9b59dc42f5c63c4e35d89317ebb0bd3ca7d66ef0ff38f0a27c49afc95e26d62cc2fc5faecb36a8c9669c414a4facd9a59b8d443ed461e5663ecb338d7a3ec5db8c4b8f21ec9f66879528930c69f4dacdab6d)
(checkedBlock 7 6 12 0xb313e5a55afb38c598b338eda06f59da5825a41febb38eaf752b6a5db682354ff26e7fb2ca5acce3b88e306a94b6dab97f12ee3b5acea31705c54a93658c119f5914b5128f71598a52ec52acdab0f2b20efbfd06ca58eea32d2b2ec5999ad517a1e438a353e27cbd3782ccde31b05aee3b48b32ec35d7665bfc5d8b32bc2bc8746aed7ae3059aedfa0ef57eea595ebc6e323))
(br 130
(checkedBlock 7 6 11 0x54f1b6d5869630638ef7599997f0cb38cb3bfd8c8785db8d4a3c4e364db432cb338e2f6ba8c7c5dc9cb18e30f19386fa2acef657ea2554598bb48b5435ea2e31966b89f1bd66f11aee1b487b2a293a7c15efd5da4f7f16614afd0e7275ddeec323)
(checkedBlock 7 7 11 0x2ec31acc565670f1517d9962ec65b26c271c7c7f966718e17dc9c81a1e2aacb2ce6e48c5da6648ea2d7788bd2fc295662cc9f4d9e448d33baaa2c917e48d0f65937514ff7da359a2ecb305d89f59c8e963ecbb2ce1e99dd45545da3647450c9718fb2569b5f8bf5d8cf09b3ca7d0f13ef159d45ab11)))
(br 86
(br 106
(checkedBlock 5 5 9 0x24727049becbb439e30f1e208724d7627c935999a4dd44e32d)
(checkedBlock 8 7 13 0x1c71f0cd878ed84ca42c526336472d129708cb26c9387858dde9317e49b8612326a31d21e3c4fb939292a31f1667f9518f8769270f1de65d06537584887dd409327ce27364de471865851195670f778c993871a3464c9d836926e93dc44999227c658714fb25c7518ea14958c98e83065afb14629cc64b52647496c5ce6cb1124b5621165724c7f3284895c7f3cace6e1f7270bb32ee32d7f89395f2bf23a8c744b89360cb5c62ecfb1661829b2ed0e2ec32ac4c149c3c5d99660cb652a5))
(checkedBlock 7 7 11 0x12714acd0426c691926a77daf4a28935e927829276a8cd22249af42f493a2c74d581afc5151a2360a1df3324cff5e8ff529aabb1922bdda09f70a360a0cabf6689b9f6732463f51196bfd4acb0f17691d498cf4e90f0f29f668511de389e46b99a515c2652c3055e8cb3345db9c47e0a6f09f18c87891b84ce7b538ef3841d9fccd21e969facb9b9e54a1c30519a1de7952cb5aab3)))
(br 142
(checkedBlock 7 7 9 0x4dc0cb34dc31c9bb9d2248cb570a8c6499e0c6a5488b340d23084ace6e6f70b349ba3640c84cdc40d171b738ef0e28dd4484b8526bf26e2ce3671871a5c519c6c94f8b3146c96783eb24196632a8b28d0cb468e3236cb64a14425c2718bb16632ea67f8d99526b1)
(checkedBlock 8 8 12 0x47c8da3e11b7554646ed15991bf412a5b50e2bd46f18f8e30b123451858e0d1acbb1bfe47391e248d2248ce21f40e643d44e3095fca46a8fa146c910ed5668bf3fca50b3578fa52d4b1b7884aaf4579d443d643a97a32d0e32cbf1c52638ccb469367d42477a958212a1cca33adb48d9ae551664984994638ca33adb4cb7f9f42cccb3ac2425d661c54618d3626c9728c4d9235192359848cb27913665659fceacd1463f8fb2a2593ca95632d)))))))
(br 122
(br 145
(br 93
(br 147
(checkedBlock 6 6 12 0x2342ba0c4e4163655a69eada872956a1c25b5751441d2e6257d4b9ea866325a2944ab567ab327a234a2c143ccf54e9f)
(checkedBlock 8 6 12 0x425452731b5849e9451ff3d7d8ad21c418ff0c24b4b2876584b21c6353a96ab2104b55a8712996b5ce235c8727aa29dd964b4439454b4e73d4aac40e3557688d186659e95a585295153108398cf44688d57c85aa12146d15fe27c3568ea2842944529947f90e8d9e88d21c2367aff9c99c35dfe16652ef2836a8d59885a91a1ecca4aa647158cb429eaa7d96613e15cfe3b8f629d0eb52fe631bafaa4969879e8c327daa27cb2a1c778d82fc38ab6522aa2367296ab6368727eb743))
(br 101
(br 112
(checkedBlock 7 6 10 0x439fe5155f5504cd5283aaca4a0838ce52108d518a32de8b15e56ca0dbd168d90bfeaaad2d24deab1d1632a51a58d4a11a4a586a92665c5795d6422468ab118230672baa94ca35c29672554b0aab3946abdff3d)
(checkedBlock 8 7 12 0x61c0c92a529890f9e929a284c68a30eaacd2633d9cd8c599864fc6c15a9f29427cd7b8971aa8ffbca66423fe6227c27cf635cfe2fcfa9958cb4237294e6c225c4b4aea327e4218c0f67d2196346cc6a709098e7aa28d796a8d628d2624a5318d94b1673d19a5195e43d567252d299682be433716a46d145566ea2879246631b2360af99d551b29588969bc3392d5790f4716337825a814195b5543cccb18bad3d6399a965995d4a24a4de4296a72a092d13243c84b1ce6aa4cc8da2a053eef))
(br 97
(checkedBlock 7 6 12 0x8d8adac516bf2564144b87b37a5419a5ed5f0d62bd8e7b3148656835992d25a7b24a9ea8a90a5a1bc4b68e7594a2c51d162c2aad1cf71b5faa49ca6e51e3614645ac44e652a90b34c952d518220d1612b6ac84f2959e92b28a9ca7a41acd3ae1)
(checkedBlock 8 8 13 0x40a7c2426f56b84cd578e1162cd5389ea8ae150c15b298da5b475fbec4f894a34a712ead589275143ecde3da657ea312e3555e4b65651e364acb1a364f6972713a4f656a59452c6354d7a5a573d4a8a5a8f1b92b84a2aa61ac52d1e96ef3793124e950de41aa41e54eb1152488a2a8f2d4f4a3a4ed54a8d524e952a615f3d4b696a3bbd32bf3d8a0a8a12a53d7c6ad8e7afb145af9310f2efa7a86a3c6d3eb3))))
(br 125
(br 103
(br 144
(checkedBlock 7 6 10 0x286b10f29512aa19372d14e2a620d02af07332ac536cd0af24ca75a8bb29ca18af0a68ba98ff3a9762ece69b58a344d93729cb69bce6171aa89bb2ada4f4988d13354d366f0b2adb539ba8693949551060c1aa944aaaca794d8c107560a675549d4dfead)
(checkedBlock 7 7 10 0x54c2052a4dd6215a9b136b1a196d166d50734f93737a3cb4254e651d53565062bd4e26299a729ea9c4ea529cacdc22536312dac9314b6d74b0c7b18d531eb33325259d1c4c460cf61212b3199d4d371f13a58a722c658d6347968c12b454ce6b1105609054ece6be07324d5ab509f51c9b5896a54d59126b556ccdc325))
(br 127
(checkedBlock 7 6 9 0x32c6596b4d17665824edab1126cba3cb4126ad5d89365ca427f5f49d7626d8249c51d7c27e99a4d82e1568a7aeca31625692d2b6aaab5773394865abc31906a715a0f2a73198e9b15a4f55165a4c2b54e15aa74d8aaab52635c8308324e6ead65b86a721)
(checkedBlock 7 8 13 0xb36a8b30cb9bd8c535c3339289ca4a96acc92a5a9b1364e51a2862c6560f2b1b6a6e5abb0599e64a96b2e362fcc1cdc4396621c569cd7ed510e9685d8d527d2d3616a82b0460ccdc32524a17c4f5385f054cff2958d4419459962799294d15b6d94b8596252ad4b54312d58859ac4ca26c95095a89624dcb4f207358a54589c51b6d5d8aaa86274ad15a710e68d16a9bb68b12b5c3292872d5fc6d2747)))
(br 97
(br 77
(br 90
(checkedBlock 7 6 12 0x9f8a9c3e8e06fafa9b254866f031fe43c3c8fa3fd332d589474a59a4742eebf2d90cac4e86728f014b92123ea9c1506415219b8a6cdc9cd4e1f3306120a6d2a6790bfa3abe7b4782584ba39e4998bfa39ecbe43895aa65910549a7cde1dc20a5f9ed1e2f83ed7cee5910e3fcee9f2185f21c529dd760fa3bac443d37a3b34ad937a8aa6af8de54d270510e24a7d3dafccf1b)
(checkedBlock 8 8 12 0x4a9478fcac28f6ba8a3f331334ae6e4753d4844849ea5a993357c4cd039bd1d2e25a5293b4113758d3498a4295d7c9993340e6e484566db2d8dd1c8e91f4cc37a662c49d296a32b9e91d4f643533cc3c274878a91f49d41a4c47833d465a3041e49623c053aa52cead90143ed64844493d4ec7ea66f9994301dd4b435dd7c13f5957d4b3714a2a67d5493f0fa4ed4d264fe3e6f8dc141414ed453f24287cde0610fa9c7c9312d4a962495294b53a1f492ad211eaa22e5a7554d1e36bf))
(checkedBlock 8 7 11 0x4ac58c3d0504b4989325296d1d16bf03e92b4d988cb8e858ccc4993959c6e0a26221e9558c6d7e13b2b2731b11d478f65352a43c98a865366f1d49afd6ae11962c4a3a3e8ba565622c6acac3eb2c1972d998d554e568387866a532b0de33c6c878974ccce23a938d89b9ff2b1271b96b2d6a19c9c9bca8a5224c99abe4cc93a99be36cb8289b93f4dd170323e4a9531ecaaa5a3dd1d0e155a99bc4a6d21d47daa84e8ca3e99c239d65b4745c6d7ea9))
(br 129
(checkedBlock 7 6 9 0x9b60890b556665d1c32d5a47d2b18f3123e95a354e59b3c48566484aac7490a7d362cc8ba429f6685190f292a59654c598475c2b34e9310bf1d4951f4b67ad49e93251a3611da598c494a8cde967f45843ac5964dc9bd0ca1d2d26bf)
(br 101
(checkedBlock 8 8 11 0x33d174a53719f53037abd1a133214d88bd2c4c99f2141bfc4a487d344a5df2d1214b441643559ba7e8e05acb329aaa3425a794dc3c90a1ee16794526f311064f8d74996735d1a2d33715795a5ddf2d162516ce2bd524f5c3058bccc4cc63579314cd0e14a829bd667f92d2cca3967054f94722f370989fc98a1ea62a62f4b1331774b4de2e0b1469676d1666fa3c144b521aa9670f2969b89baaa4a5c27da3afd271b)
(checkedBlock 7 7 10 0x4dcb42a4d596c5c9394724f53a584dd4e1ecf19e8ba522541ed3267a42837fa1e24246b3c679174989326dfeb50878b99e2aa96c85fe45ccf82a0c98936a3c3e66bb2be58847a2e93a58a1d7d17828aaccc4d9392db2d4a88d25b6d4fd0e1e2961ce8655447db496d0e8e935f870d2cb6a4a37c1426e5b0f12d1c3254dafcaf86f8285b65a9b87a7c1be8e1be964960a54c96d1c935fc5d671b))))))
(br 128
(br 130
(br 133
(checkedBlock 7 6 10 0x14f50e7250e5ac30af45c554df1b9c94d23614b21aab3666294a394752d165acb24e19a4eabc1834b30e4a1866f13aa9a0e4ea59c871abc718e324ec7a0a965ad70aa946cd9f828d9b455064e0a366d1ca2b0e5abf)
(br 141
(br 97
(checkedBlock 7 7 10 0x10e12d1f5f0fa0de7d14a5a9dd373716a5dd4a11c64a1c258c68f1394b54a77afd0c448fa0771bcfa9b5a91f1166f14137aa61bc7719ebe9b52b2c57cf6294933b8a53994154c49d0d37338b0c9c96d0c4d94d2764aa889da0cdcf257c23e9da0d4c4ecdcdeb315b9384ed4c0de9d59c9e8223c4989d37ace6ebf)
(checkedBlock 6 7 10 0xbf0a926ca7296a699852b8526cb13713752c5ca384dad6be9f8eb8c3866e0fea514792a6ee13785a93ae12bc8e8bf70d1d261c33750c3346f57d1d3e03db35526f047aa59a4953970ad59eb3))
(checkedBlock 6 6 11 0x13ec709ed9ea34524a505454f62ee165cccaf8274a5b1a5a9b14b33618d70a95666612e9512ea92d686c3908bb041a9552c38b8c932c9b30c5d8296bf2d61d0e3ae3)))
(br 102
(br 150
(checkedBlock 7 6 10 0x9b0eacb1671b12b65bfc2d54506f4aa8e2a56b1b59b3c8d98e0ffb8cfd460ea4aabc3aab456936b54f84dd9428ecb5a95a875294328d9f0b0973a8975288da8a772be9b0ee95aa56a28e51d6b1b0afa8eb528e974dcad661675f5342e36d59d1caf89ba3cac46e8ea2c2d7ec3)
(checkedBlock 7 6 12 0xcb256b319f314dc81859a7cc333e3755136256386369f0a98db3d662d638473a3cad8628c51a2ecb08db841ad5f174f92b0ee27cd6378f71b67ace97450b3a2a1612ba2acd0b6a881c7c5a9531b13624f1d24293cf4a3d165629aaac7423dc2549474dd16373761afc23731598cb03ccad9eb3196153112a6a595b0e7b0f23a85867d2d3f42d464744acf586c9))
(br 106
(checkedBlock 7 6 11 0x71986f7137212064ad278588588dd0587314eafca3a829089313e1dd5385a6c384f2b3a585793661a7493a164dab5921271b40c98c2c49e6ea291b25727a0b0c7092685ab57f2518613aad236234e390bfcc364859c6d0b126e11c246d0b4eb0c8d98655617315fd34599764ad861311f6429b13326693b8dfebb12752b0d9213249d3ac340d7f3d)
(br 142
(br 90
(checkedBlock 8 5 13 0x1774328a9fc0c46e620c3a792b2ce8f1b96867cac51d6626cb361c6e6ef70cb26cc3958bb30c9b14e4f9864dc6e620b3a2cadce2bf4f166545fe30c266d6b3a2cac6189913e61d7d374396859cac4dc6c2ce5619eb330e37459b90306193ee34dd0c4693624c3e9369f33d0a32cb31fe9b4cc6eab212362062bc9b59cadce2aaa39455566f1b28e264e1a2cad86bf17633e06206e71c2935f9310b4d1e8a33ea72b14a45d2649c9b4f88f2bd9f1b5991719e45c9b49c6c4c52651bfd974b)
(checkedBlock 7 7 10 0xe71ce678c733ccb7fcb432c65a8c4f89f286ff0d75f3191b67a6d92851ce46c4c6968da6d93250e36592b6184dc6ce317614ebb3cbfc9e9ae658c14db0c5191b27acb908a32ec9eb2e97176494530c3cacca2c0dcea5))
(br 146
(checkedBlock 7 8 11 0x8da4c70b9c719595061642c2435352eda858a9c6ebe9b98b2446d3e27ccf21667d155e1975f0b3afa172d0bb5390b65a1c2eccbb6887196a3a2c5d4a42c46ebe9b145af95f4ae8224ebf858164ea52d7d369d09ba3941939452a42cc778da569baf94151d4585cb58652d1b2162cc938dab5c2b5)
(checkedBlock 7 8 12 0x28ab333c9589f11e59a653624dde1c6cb19671a6e634729671856b248726465932a59884ad9eaf07390851e42b3b2d0ea5a2c2c4ac5fc6e824aca1d141dc4999c6f5997f1b38d524e42fe36990ea46d665165747257114d851d2b90d14a3b8c40a8ea2afe16c31762ec9b286a30930831dd0ea398d2e160a351e17217191b0265074790cad96ff))))))
(br 146
(br 86
(br 112
(br 125
(br 73
(checkedBlock 7 5 10 0x46ca6aab331ab4b0bf8d899a7f5b94b9c534b7acf5599c2cb98bf9f8aab549fbc6969996556637471879c8652fe7e4e521564bf8d96f5dc28d645a8cb759985f9fc870fe20cbf22c7f4398c116656587f5f95c57a7e5970eb384de2e8ebb93e9753)
(checkedBlock 8 6 12 0x26755236a5d04b1a6658d4b4ce9acf24ea5a670b0d585939273631ab4b137aaccd9e4e51b739634cc8db9d0b37d6420ca3305ce182831833919629753419474185a9445832b05365d51b09b678bf438b54fd8d33398cf0e69f2664a4f1b1a128741823c8b1feab090cfb18b160ce45652a1cd3f1b599094a4f151d1caa83795b58d7f418d8bad5441aa75999837b0424566518556c6ac9bd16b12b256d5f54eea0f151e3d53b1a1e7323))
(checkedBlock 7 8 13 0x27a1e26f9c8f1a5857983391ce5554b2aaa0a7b6391afc4853eb53c65613e4dc4ad2d26b5049cfe2bd4d26bf8dacc51847d052612706bb188fa9c6e821171b07632931258ae0ed1f53a5a4d7f0b12345845c8c1cea71b438a9c6d2614617f1b49d1c12245d8e7a52d532ae07fbcd4e9741139af8d75e6c73d43c8de2cb))
(br 152
(checkedBlock 8 6 12 0x937d93e0a3a1d4649bec4f926cb64b5c0cfa5b9c33c4b59f4b7dd1c7396352d1b67d4eda24254ca3a7e7efb0c79bcc967873992cfa9c6ebe9b196a997e04dd4e9703738948a29127ca59965da94295165daf45f8e33c5763c5968791bf42ce36a9c9c5669a29b59b1851af68e19e5ec86a6096a1d76d519f5331e962966927d6a14f58dc69f296932a6419532f526071cb4f2bd51a94a9a6d9215349b5d7f0b)
(br 147
(checkedBlock 6 7 9 0x24264b3c3ee72a6831e9afb18e5f94b60cb6b224c498c74f87328c83529d4518a527d063ecbf49af47d9535fa1e830b)
(checkedBlock 8 8 12 0x57dc62ec51926cb7897e27e5eb8c19536937dd1c519c6658bb38de2162b306b24e97035fc5ca089f78c8c2829f71936139a9d2d2614ba9a4d7e2b648ec617ae3a3a972d2a651d0f390aaa9a73588c7acccdf70b12648c9fa970346dce19ec96088dd644596631da445c8c8da4c32dfa27c8db3d36c958c7409babe9b71b2413e31b25621266360bee8e2b35f13d32d4c58cb19cc6558d1c031d8e8e1cea6fb0c71b4db259e33c5898c67d4d0314754d631b73807d6596737ac865cdc399d487aaac64709))))
(br 74
(br 97
(br 95
(checkedBlock 7 6 11 0x8fa6ecb27e1ee6f9ba6ca98fda28708fd988fdaad1c709fb5b458e13f597232825568a2ab451aa26275a2cb68f0b070d06a64dca6cc459d04a697b552b22f6aa2f68347488a964c6c318de2cd06354a2c2c96a3655612a2d1d1646c6aa375b0bd84a8b473d9370b39ed7c2c5fa2d5c35b145588b570d1ce72b)
(br 90
(checkedBlock 6 6 10 0x256b3083a2858ce49ca8eaac8445d061653f4171c2c8d906598b171aa44f8589f59243a6c51e5614d505474f9e636e1)
(checkedBlock 7 8 12 0x18c77a0c6ebe26e6ea51fa70c8c5487ea95220e165d4c488e130597599984e9c7390a5aba4e5656371d06164e4c12669cb8646831c62831b5991b237374fc306b333aa86546c38847a7522e30c1386462a7273856f8dace7242c27673236b9bc3864648490a5b5928f4595b9c1052aabe770f2519be6e8da165483065aa527448e3ea90a99084b51b27a1d63057193f2449d2a49fa4685c15aec9)))
(br 107
(checkedBlock 7 7 10 0x3f59626dc62f5f632ce31362f5c2fb49d1c5d92d28ef1598c9819c7171925f8649cc8317a414bd6494b49d7e934e8589bc6097a8317afb136c91c21fb4b49d26bfa98a0a8e51df6bd25a107475eb25c70b17621c96c1471af6162f5c323)
(br 112
(br 101
(checkedBlock 6 6 7 0x4cd1b24299d549093d7894d8dd1c78834acec3392722cc4192337abe6e1cd7e54c4986f58d1c1676158c8de2fd)
(checkedBlock 8 6 12 0x126bd85ad4204a30a32c615f53a5a0e8e9385afc1024f9cc5656314b539e98c936093f4e54d5a89f5e87348ca38af28d7a7514646d4591a457efb272a383c4df399e87b17aafa593708b10637abd9f4b17b52e3eb1a735313da2a732327a2f6122d43eb0673477d88bd2d534e48296b470b567a8f4d13e9c8fb0f2b5a3af63648c5a97b650f2528a2d841bec36391cf4ab84f8deafa58732fc9e9be8a52c67d356a18c6f5ed1e56b3))
(checkedBlock 8 7 12 0x4ac54d4748d96f13ec33d660b2a532ccf7e8ef42d7a8310b48d6245d232ab0b6a8b33ed0b5eafc17a9f1538da4dde27c9313e41a1caab3c518690b25d41926bd85ad43259642c7ec8c8d8fd91d7c85a47175d8bb2ccfb5e8324fb99d1c35446eab535fc2c4fa8e54c7398e375f1538d93a192b56590b217335d841c2c7dd1c5aa8e64d4d7e871e204fdb696b37d91b64b3d373109d4b4bf1762ed0efba391b5e8e70bb21d7e15e48acd7b237ec241229cc14b516b2b678b1bec5eb241bd4649afe1727))))
(br 62
(br 90
(br 112
(checkedBlock 7 5 10 0x99a728295390a9c42d4642c4393f0da4dccf1b61d1d360a9d2e8f0b23b1b49afc4dd2713f4b51ca3ce5f628f2128e14a4f9e6c34b4e6564ac67d2c67987474e437a6c54ca9acb4b9c815edeb1cdc165374ba3a4c26ef7a6965a59052c279a3a7e36b3)
(br 77
(checkedBlock 7 6 11 0x1bd624993f4d16da38c946c9faf86a9331674b49d1c9f13ec9a6cc42c6364f91b17f0373c7421c589bc269a4378ce249d69a2c652256bf85833c843b8b2b113fa68c9a992da3a1c608258de671d49b965632911d8daa638e7f05b69053dc484f73b8de9fc0c2fc8e438f73788710ec92187bbc498adaa2c841c8b2b133c6c60caebec3)
(checkedBlock 7 6 10 0xb322ecb0a365c745997e28d96c325624c7ba429f1264face3621c8b8a3d150ea5046e8b1752a4d96ef28e91a964ac96d1d559093320b39040d1d23659474ad7f4561851edacb1964b5455fb0e630b19e2bee32be57d055997f1b17f2b6189caf54d2fe1727)))
(br 94
(checkedBlock 7 6 11 0x3ca7c914e637270a3cb44f95f396bc2ce705793f4b858a524242dae9f29dc6c910b5794d938e1599272b290b854e1170b09385abc4291620c933c90b639474cd3f71a7daefb0a7458a961851d62384af48c6cfb28f0b4991b1630b28c85986a99688d88385abc49916a728c439460cb234188b1166561aa47795585a468abf)
(br 82
(checkedBlock 8 6 11 0x30426d86e722e9195f08b6baa42cd62fd2be4e545163551ef5f94a6d86f11c624685d8449d666f9c9398e93f3ed231270b6b8fd4849c896c2daeb11fa8da6658e7a42c91a2d1b9cb85964e4d72aa3f436a6e724fd236bbc4116368ce410da4e9667226d0b6bac5870506593f46dc6b14f92b32c8db8d860fe9b3a93942c58b8c38d3e30526cb8b8fb38c60a6ccb43865cb42a69b71bc49c86ba74fdb0ac60ac9)
(br 78
(br 95
(checkedBlock 7 6 10 0x48d0b21c3190e40d0b4d8e723a6bc8d66b108198d0b4db247e8ef49e3649df651c59e964168ef785a4c514338ea8b28a2b74551d16fd918b354c9faa412ebe416a6a3a6e361e36908f18ebe16361515477e9cc78ac32995895d145653196d1e16c3)
(checkedBlock 7 7 10 0x93c16363c656415f6b3058c742730b58b5e0ac71cec11234adfa2473d1da46dee48d2b9eacc3de9a4cd061632bafa46d77890b2a49ca3ab12462726f8dacc7ea1691b5e0ac308761936216d75787dcf47dc154e4746195220b6185b5c6798613fafb0c96a730b6ba6d62c9))
(checkedBlock 8 7 13 0x1c248c6590591b0de258592a9256256b323a27c9178b2cde19c9f3c96164ac41facb57832d92af1ce64a9d822cc4189b48d2b6bb0c438874db242c281252f161afd5230c46d2b133a689ca6ebe91b5d8654c4ad875f15f48d86fd65bc452e1624d8642c9ca5ac34d8378f63f4c6af2364391b31a7ca9a2e85a4ca998651d0e30ebe9b65b2422f1d458a28d7a5c2d26324a5a8b0b25aa2cad36bf58bb44d893538bf0939c2fb49a9d82d5)))))
(br 68
(br 90
(checkedBlock 7 8 12 0x71c8471d0452aa40ea6d15f8daccce43a6c678931c649c2d7a147410a528e5b212fc51ebe9b17aa961d145e99e4dd5f257410bf95d34909665fd158630c4ad0ba0cb42cd86bd52c9c5f8752f55232cb345c8710e9d0fe2ce42bd52854e36c328e266a5d1d534989d0d254cea6d619934d4dcc440cc39f92b52e6e48e8a45cbd30ca58c3afa6e631d)
(br 94
(checkedBlock 7 7 11 0x27ca524e42e42fb13923ea961c14ac94a2432b1163c95f4b7085792327c9351cf2e17d82cb418dc9e0ab30e341843b8cbb648831e4828af384f27b2624c5768791895b85ce49c3288741841927373cb85f6a712b61841a44872360ce9d4185f19c98a7a6f45b0d5223a9316646d2b42d869d14724e168f57849bed4ebf)
(checkedBlock 8 7 12 0x53bb453b541e2cf489c21e2bf7689b31c48906bb10559b0daaa90fb26d5e12b789f646e0acf5989b21c519314db257e153051ee3c92324637c6e0ab32b6325362beb32a48e992a3a6e362a48f14d506c69389ba3ace5650422f3196d1ca3d1616bf61a741477eb860a48cfb23a70a2e7963821d1741bf44b50efb1fae723b055d83dd66f11c6908a913693acde3056193111b45e631d10e65abc788518f29b65b0d92a5)))
(br 94
(checkedBlock 8 7 15 0x47427ca348b24a3bec85842d3ee3649531c649d1df618ce320a15c56d4b4cd8e7192cf29f19296a42a912642e0a9d41b5c3edc26184fb0d0a52c41479b0abc9589cc6e0ac34e89d41418c9315c8a7948acc20a833ec4e90f2339d5e0a30968328e9342bedc2a707d92d85b5d2610b45b5c45a1c1ae10e626545b0d5218c95a168323a932628d859e632d85a3a51656c313f619264fec242c49bec85d2e62d74e9032172726e24d2342e634b2ab4527aaa95598955a2ca522bf)
(br 78
(checkedBlock 7 8 10 0x2c5af051ce58893acc42d3ed782b044ac95bc493c1482bed66cf06f0de8ea3e0a2469fc15ae46d3d26e9195951656e70de19c6f919590df398dc1566c30b357a1235c8b2169b5891723aa3c6ca3beca5905a3c2d2628a4a45994798bf5172323aa3c6ca3c2c2c347564a3d162e4fcaccf4b0ab347af93f4f4b08589e4f1b6d1d4594cad86bf)
(checkedBlock 6 7 11 0xb32564d91691b0de22c2acb5d92a90c38e8c373992b114e29c9b6085db5c4193d51566c30a36bb244d88b4fd453c586bf548c958bb4939da192bb26c41992af12d649052568359b0d52d5)))))))
(br 152
(br 74
(br 126
(checkedBlock 8 7 13 0xa310e5354137b0ca9a4d7f0b17a4ac9fa8f0b618968734b68ea9cac356c65354727f55618bd30d4628c26e7f55a9c2d7e2a72b73865d4c5d8cf658378ae51d0f631365ed0f5317aa35fc2de31f17632d9e0de9b16b95b55862ed031e2cba3c3c216a35e82757aa35f87b244958f67313e22c3db85aacd0d606fb1d2e3ebd59854e3f2b28e28e8b8591f51e56bf6189ebfc2f47721f0a9e8a50c27f90ebdbabc4264877889107b18cce2ba9566831aabf5d808b7570bc59723)
(br 118
(br 133
(checkedBlock 6 7 8 0x1ab4b23646cffa5ad42ec5aa648da72bd918bf246bb1765fa645faf5e3652f6325239c8cb28de252ccb17ac9087a5ad637551763fdae3fcf1658a3444f13557f2d)
(checkedBlock 8 6 12 0xf159cac648e75d8ff1925ad4d962d5671b17e5192b27b175985de5b4b2ee1ae63afcf5764b47f98c669ae2d5fe992ee8765c8c3c65639cf15d89e957b29ccb2a5ac32fab8a7b4b0bf969854f5e2bb918cf1ce5aaec5aace3743095afd862fd1b3fcaf8afb567a2fecb235dc9c65a568d8bb2373717695a372d8b88dacc5ab2e46ef19e6a82cebf2b9693940c2cd9f4b8f9530deb319e29663afaecaf8c3a9839ab59ec92a657d0eb52b2a9b9e369b))
(br 150
(br 94
(checkedBlock 8 6 12 0x2cc439aebb25630d767d8bb2eb471665ddbc1e48b6188b5994630d7765919c446d863fcb313a3cb0cfb1f63fd77239e8c33ec49986565671b07f599f6354ff5dc8ecb27093c6d6622ef15dbbc1f6bb17ec324c831262ba8eee614618bf51dd461b5451bc427d4628d7f45b183fcf2fb1aa5ad677fa0c3fd4661a5c518a3618d749afe9a28ccd2462ee8e8712651bfc7d90777aa8a3015eee5f788a3bc546a5106498f15da1c22c2b9e43c916835d9771076751bfc2ec4fa0c937fb5e970b)
(br 106
(checkedBlock 7 6 11 0x30ca39fe91a961fe6324cb689338a1de221c3289a99126438c6348875482a68e85a4cff4c90506bb05dc8c9342d5abf28e50e4619ea3cac1cdf66f07b31a2f2366820d764cc8d1752849bec4991b4acdecf4d91b07351d7e0eb474bcad86b3)
(checkedBlock 7 7 10 0xcf28c52b2c51a4628d92bf12ba391b9191b037a6ceafb6781ec6f8dc8d1752acc8595250d0b10e3d861265061c5921bc8d984eaa95f88d9e48d9bca5236534f2534c246ce27559b0c5999232c2aa8d3219242d271b09f0cba3a4e6e2cc85a4e36994d88db2c2ee36a904f9863646d329b6183ed26cf0cf34869438498e641d3532bb22ea3895a6ebe0ba991174987f91ac6a230c37a574785b2dfeb5)))
(br 106
(checkedBlock 7 7 11 0x668c35eacca38b366bec29cb35ebc448d9a2dea3acd7a2453abf19e5d91b618a726684aec498e10cf8da6d2737acdf6027656c3599bc8590b54e36935f8732fc49e36bb30d934d21e13a4db3de22c72b0e1b193a7b0de70a2e4608b95c3c2748b95afd8630c0c75f91d447fa46f132491afd7643cb590fb197599953a8c7d270bb998bb93c8df73d)
(checkedBlock 7 7 10 0x43c4adce87c0c0f72b5fb0c2ce3efb21e1bd117d8c30e2bd1861666f18c7b5e9e64626c438c626d9efb64a741bd667d90b17f4721639d4b1b0bd7d83a9c2b32fce63ecbf8dc8eaa3843daf43d8e69909f3083998533110bd2648226c85a46831ccc2384bd2c9bd6b45)))))
(br 86
(br 106
(br 150
(checkedBlock 7 7 10 0x2d4bf38c5d91631cde4b97f0b14a719f61ff214dcdc0ff4caee467d8bb0fb91b35523ed4307faed0e694d8bf1fe1a50ebb0ff4c83fd768734a6e1683246a3827a9941926bb7f86f48cb36690b28e296fb7faed0e1767dd1c669ee20c6f4c88343c2d3671)
(checkedBlock 7 6 10 0x649ef1b1ef2316a52e165fd548784d926b52fe363ec4593633d6649c6e6e090a6d92e317e66bed4e242e11fe21e66bb1ee90b8ca5837a649166bec1ff4b5a890d2d7e2fde30b41d34879e23c50f4188b16395963a5a0e46325c61fe91bc4bf5d90f23e33e1e831334feea54d23a8a9df73d))
(br 90
(checkedBlock 7 7 11 0xbb24c658cb85a8c39c878f832cee873de369b12354a163f820d324994b43aec49b2c5d9961dc9f32e16a37f8ff42c9f1969307fa16a36493e750938d9437fa1c658b324e36485fe994dcb419eb332c51bfc8228ccb17632d46ff548cb0cd73a6440d4e9f0a73fd71289327ba4d36106b32369f2568db3c4dcbf8da4dc31d)
(br 82
(br 101
(checkedBlock 5 6 8 0x719ff2d10ac90c796c2ce10874b52e43c3190e18ce33fcaf95fa8aaf29bac8cf2fd)
(br 65
(checkedBlock 7 5 12 0x253230318ae79459f622cf11e227cfe296f13ecae795982b82b85d258c4553f9e4fb052cbe2b9e5e27e81fc5778d2ca59a65b0b51af40a59a57b0b9689b8eb243ec93c8e7a719233ec4ad3352c832d7f94b1433c9fc43bf45194b3cbb5e2bb)
(checkedBlock 7 6 10 0x718e385b1c81a9631cbd296296795ebc45eb2616a309928e1474b85a1c3b616797894b73aec49d66334c72cc81a46fd458bd7d8c91cecd4dcdc7e8fb4986517a3350e40c2bc8dfa48c3f647033ecc67945818cf2cd23ac94d87ea1c73923438fb23a5467b23319e576a7)))
(br 170
(br 58
(checkedBlock 7 6 11 0x48c9b1c67fa46d71fea3887546467f1464d9fe58c41a474b1ff473f8ff38daf0b1533fe5639c7397e7f8d9472fc26e36e7818d71968dd44e191c74a3873c0d511c632e07478e8e70e74d997530cba99c7478f8e3106bf256a9bc6161c67fa0d3716221cff4fb2e46fd05d91b42d96f13243c6162a6f14d9e41ff2364a8c91a16bf2a8a32ec65bc47fc8c8ea1691afdfaed)
(br 50
(checkedBlock 8 6 11 0xa91f685a8c5192142439c6d9e9b1fe2cc7f8a791a2dc22a4970e28b28cdebd0a36785398e4625dc21daa385885b34398fecf1da4251b6798d36b108385838606e73fc6b9c3238e9234f4166419374592e46bf7e8b32ec599772342c85831aedce9b216bf76a647da4638c2f6dafb041946bda3c2c5ec8e5a28f1f17629cbb28d7b237e90b46c2f5461faa7212835dc8dda870a335e1642dda7e84da97031ce5fc6e3a93)
(checkedBlock 6 6 9 0x1291c2236cf2369313f2387866c0dce2a3031271b2a2cb0cf8d90328a6d931d05ebc45db9e3e206e78e8cd1c2b8ac45d996872f646fd)))
(br 178
(checkedBlock 7 7 11 0xbb28f212861c4a3a868385a8c858e2d7196106cf7da3631d1b32e4646c65946c785b3433df695a3646e169b25639e36546461765f20c46d0373a6cf24ad1b1ce3fe569b236638cf48cff588cf24c58bfd374396c744d996485f6739924a6462f46794346d2691c3c546068db9c24e366588db3c50d3757c864994536c98e8b12f491a36e72165191b4d9335444f9371b65b24518cb2f646196f78dbc5da85)
(checkedBlock 6 6 9 0x3ecc948c73a472913e5e9c21964db3c679968da4c599964fc8e1e1c3031771b738e328c33ce29b2361475f7fb2d931d))))))
(br 62
(br 90
(br 142
(checkedBlock 6 5 11 0x46c4b906a961afc30d5252dc20c35488f27c9ca4dc31b9bacc258bd4f9524adc2a704facca997e938dbbc206935f8719ef3761a6c5192624dde04961ca451bfd520f754652c3242a5bfd36cb)
(checkedBlock 8 5 11 0x4d98646d26bf18651d36f71865451b598a8ccd1b4db3427c9359895bbd3638c87c6d4f211215384fc6d665f893485362f4c307f3aa8c21cfea702ba0d7a30c67accba184888c461924eaa90a224347444ea9b1363dd1b48d669f66d147da364aece51c2959723a590b26c7dcdc2c6a5a6e16ef0ef42e8a28f0b52dfecb888ff1c6152cf27d66618ff4dcdc5992b4d8bd85bbc619fe4b87fc2cef49871a570b30c8da56a5bfd362c4c9136619fe7554b2e9b2d))
(br 106
(checkedBlock 6 5 8 0x324bd022e8b3d106cd7da9c49afc4f646534a5c8e1e0bd91c849193e4bb3430d32bfaa8af899276c7231325557b2107092d32256c34eafde2b3)
(br 82
(checkedBlock 7 6 10 0x598b3162e38e891a16f1246859e5fac70f17e879484f703f4ae7995a0d66c307dcb5463ee7a1fc650fe42a0c7d8613287f41a8c1fe5a79599210719f66d3299210a8b3ecf33d53af44b9da3f4f21fa790fd3c8e315d528310b0eae361a5e5a26c8545d92cb)
(br 162
(checkedBlock 7 6 10 0x2ccc32c4bf0995997e58cf72fccb618bf58c8c598959c57e48d2b1364593abf58bb491986588958a91c646750489d6469f06f8dbed660a23aa742e8489bc85d1d233aaa46392319618f7191cb552995fb344f8e7328ef2fc2fce23bd0a29ccacdaa8b3788a928c41a7c6183a906c3548fb1070b51afc1fc554f90648d433889777ace5abd)
(checkedBlock 8 8 12 0xb10634fb244c94e0f69d26c3abec144754eb0c968f29f5990f0b3539967919e65cb44db2562cd27a878a7648b196af432cde31c65b0e46246b332ce758864896c44995fac5da2cc32cde29c9f3c992b11522cc8d9537d8a391a9d62650c98589f13f2312ec32c59609631a169910b48d32648350c23d19494a364961aa57e1f6cf12995a36c30975493e58c8d667566851cb44992d6188720c9688b20ccac3548a3bec484ca96c8c1d65b0b51afc9c92309f91c6ddeb31522a53966887a3691bbce142a9d7b55)))))
(br 90
(br 142
(checkedBlock 7 6 11 0xf6b332c65946ff14645d66a50cb378750eacb5291b236bf0938db2d86a9153598a5658cb46d26ef12629a6f32d863fc6591b54d7e9313f4b551248298ce2f90449b68cac33a861cdc738cb2fd2619cbf619b5329b)
(br 150
(checkedBlock 7 6 11 0xa3152c31461063aaa586bf17a2a59e51d1722e49e46835292b09333c6d86b319e4393228c8d895d9dfe992aaa2a96160a23ab0c518eaa554b2c599462cccb918a3858b32ec498de43b2d4aef0f61bcb361926216619473928e85b541ab2b858c930c9b4d1fe498cb2fe17113a861c848585f13e8e2564b61afc73986b34c85fd639fa0ccb14785bbd0e9b)
(checkedBlock 7 7 11 0x26cc321c29d0ebd04db0dee46c46d36c35fd344d9861bd665451711b5999646d366f0cb858cb8ba942f43da95662f465966a5778752f419d66a501bc9a671d566d554c8e8acd166938c3272a28938db2e16236cb16665a1621c65966a510f6591b35de52ca5adb1f26eaf9ce7b8b3a5c6d36ed)))
(br 82
(checkedBlock 7 7 11 0x66b1c71b0c3be5a66acc59b2c146b376923246bb7e8bd28dce2f4166e153b35f6650328d5319c323668f7196cd6192d1c71d0f12787728e6348d0efd5d845acc59986cd1f6ff1863ed4e4b5669d38d7a8312d598cb768e73bc8d97657d476198d178e863997237e888c7488cb429df63edff3d1c35518e599c6fd5e9e42edaa26c398f2632ee5a46ce30feff30c77c5e3a13a8338c71a9c71aed7ac9)
(br 106
(checkedBlock 7 6 11 0x12d548c95db8c20c41a46cd7d89ebed76a71e230d0630e4645c37a8f0f04f8974b2aa4f84b31cad2f2312da3896a750646d0f379454b454d5646fb66acc384c31361c5869912b8b88311b9694704712e5b3d959c5869d5985dc8d4ebf)
(br 94
(checkedBlock 7 7 12 0xc312da289135ce3aaa7c30d7e10661afce3aaaa4968cd3841adae668832222ea2d38b0d7ea91fa3f50e3ec91acd9aa7aa8618318de2965d0de6725c8d9ab3038b356628e710f72353bec259064980e29d91b35663844e9c44588b3386f41aa586bfa29943ed164989faa9233ec459f654b1c7d9869d419c63346693a8312366bf46689d3c825b34caaa9c42372366bbd663841ec3dc8d667db354e85)
(checkedBlock 7 6 12 0x39c3dcea2e89b28a7c32de2cf0cf5997e9d030ccf32acc61afd3aed09f196919d4c354864828a51378912eaa5866510b07baac8d3264851d55a2b0d52755f92b46c0a7a89450a51ccafb07126ca210646c7095554c8cde51095cb44bc8e8a5d32b0c13d27b234e9450a9f0a3b0e5a514515f6cf32846d2354b0c95a362a5f6cfaa9d566cd))))))))
(br 158
(br 74
(br 145
(br 130
(checkedBlock 7 7 11 0xbb1f627d965dd442cd763c427cfab165bf429c4f9aabb7d829d3efb1ecaf9aabb59c9c78939272bba18e328cb314abb162cb16260a36a23c64ed70913f566107397189108345b8cd7ad8af95954b8d7638d96c317e2bea58fb22ec66f1ed660aad14b348a2c599ae7b61861ce4418af6bbc596e1)
(br 126
(checkedBlock 6 6 9 0x294bf07898d5e2c65298dfe2bca517e2b51ab143b2c439324689918d6614a31ace4e1628d7faec25c9f256575997e32c45b8d0e2c41e4bfb89c532c31863c42b50e555fe57a3596e1)
(br 150
(checkedBlock 7 7 10 0x65976d715f5d852d4596ff0d20f68b92731aed4a0d695acc4696f5dd2731aed5e17e9961b543555a61996256d55987d9662cdab452de32ebeff908b328a2cdab5188b342edfe38dae2ccc3186bb2d2b8d14a596f52ee2ffa185dd3eb37795929eb1a97411c6a595b7d8afab6e35ddc64ebd)
(checkedBlock 7 8 12 0x2a22c6a95db5c5d8c661b546b9662fc9cbeccb14ab3af8c30a53556679186c914618d5e8da8b345e8c32cc5794abb938c32edfe2cc619672b057afd3230caf5ed54788a52bd1abba282cb0c5569695acdc235459a948d324af90e2b5c230cbf4cd544e5f65980e6e7a2afd1a2e2a5adf4f17e598b2294992f4c341d145395affaaa2c5e9320df6f708b7d5433906fb46abd9b21))))
(br 149
(checkedBlock 8 7 12 0x96d6459c242ce8b2111124226622fb668a3d15c2e72a62420c76388bec878652a2879e622b3668d570a4ecf15e6b8a29cd960c70939c6a8af2b20deafb5d468b2d59c5c106af66863242835e8fb1af11296739637dccd763f4c958d96ff1455299287947162c90a57ec3dae47c6ad1c5656d58cde2229d0f2d567c3c4b6b24b68ae75982bacc3d871578a3bf5627315f938b17e96b0bdb0a8b4770a3c444e21bca8a825d7e8459c57a9d0e1418379e48b2c8969a45d18c389c26f57b557ec3)
(br 144
(checkedBlock 6 5 11 0x1c7430fb7389b2cd9e32ca38e10de52d7eab0315367bec17f55819537dd14e63060e1b2aa2a3106af998458e6a708d3988d41abea6fb7fb345d8c32fe0614561dac54a4e29ca926cbb7fb25c6d5)
(checkedBlock 7 6 14 0xe330c829cebb0c920d450b39ce72e182b2c58e8e1ab47a185d99632d87599985ad630cf6694b7fdc66e166cd2f68e336a2fb30a566ce26e67b2eeeb58cf0e335536c33fee333888c3176d71862e3453fcd75d8d751597338bcb45d9c6505f72707198d766590332c2ce2254dc2fb67864909a9bedce4cc4192d4152ee3091384de7ea0a2fdaa51cc912e37c15c69b1c6bb08382b2d871f))))
(br 86
(br 106
(checkedBlock 5 5 8 0x2ce06e10b391c9c166cd91a823fde32d11640c9333d23a785dc8e4e2edff21)
(br 82
(checkedBlock 7 6 10 0x47d1d4acfb063959214d870caccd59848dc2cd7d89f0a3b1c8c498732b9671765cdc879f68b93953c7e95570d8c50d772791ca4968c18e92d8b85dc9c326721766598ea31d91b8c648939c20cae190b35f60a746907233ed7614717484fb24222dc2116b17ec8d96ff)
(checkedBlock 8 7 11 0x1232319254c65ca44b90f2358b34599f665a4222c5e932b325243b2e46e11214ace3a3870c7d21a98b11ceed94c247d88b708e1484fd1632d91bfc39c90bfe56485c633c4593649b9e0616270da5511fea8c86471d07d97723938fd485fe4ac3fe5625665d0652ed8483fca29f242c91039187fa4631bed463ec38c8d663ed96b16684999f030c181b9c908554e30952c718bad7ea72154596c907112b599966f5893e3249f1465997611b5f54596b131890b8c5d642ff5ec8e3a85)))
(br 106
(checkedBlock 6 6 9 0x19a70a4e3fd76a7070c8d4ebf1c261a5a938e149c8795144488a8e7123e8396b0e563345156395b0ca2a963f47bb1b8646b3)
(br 82
(checkedBlock 7 7 10 0x1fe20dc2cd0709fe830f220dc2a77daf47d8fb7faec64a0a3fd06c319a8288ea5653b9c7099a49ccd53becca25649df6a712b1c2fb5e89b61cdcf230c334c3958cd7dcdc6197a8b8c3828bd888fb4ad0570a7506b31f60ce54b0cfb1173c8de1266711620c6754867709bccab39b8fd08328c5da1c633851b233edfecb)
(checkedBlock 7 7 11 0xe123aed0c65392323ac354848dc2c359b345386bc863a0fb53967216692170af432cbb468bf4e854c8cb301bce32359837c757ec3668832c288b0c2ee467da9c88921668459c5863ecb8ac32370acd7b45078b0d527e83ed9e5449d28acd9a13a8309110506a91f6a70cd30ce23ec4ec8e4e77acd7a851ae0f157aec3c5c2cb468b31f68f5e8bd0385af5b91b0c70864d44e191bed3b05)))))
(br 142
(br 155
(checkedBlock 7 6 10 0x484386125ee4251d3e244e17387f3b59f2b0bf498bf2df21918b567c6c1829b09346c6d6248c1ccaf46c6c4f9fe9b90b8c18d4a2fd2667923708936087d1267f1261f53e85126bf1c20eb690ff48ec7797e8cf3fe5a8d5892b2969307326e36cf256ff2f75348e42cb)
(checkedBlock 7 9 12 0x2eeb8b2c9192165bfc33e42b88bbb3cb8c8ea31b046c85c603fd7d97218d84d9970304dacc93879ce24d7f1b94873ca42be73a6e062fd671b0b165bfe57471fe1feb1247217182fd26919ff7128e4999f218d858bfccf2fc24e36e794826dcf290b326d9e26dcf1b3fe57432061370324e3609310a9f242634db25c73f))
(br 150
(checkedBlock 8 8 13 0x1210935894390c2c6395971c8c356162647512b4cb56463551b08d9d5667db3ca58fba7c8c294d518e6a9d6b30b9088721729063a389791865a1d4a6509bbeccb3f87399f2b4a4b8c6d361f6659fe464a4c7859d562cd0e3a3a5211ae34a6466092b0cf6a9c747087a1c8e4309286254a1a8e1648d8257c49d0c0754bd0e530b14611abb4a93965c8d6223691d7c999c64fd474993f51d460a55192622d074bbb860ceb3fb6c2e42ff)
(checkedBlock 7 8 11 0x2fc7fcac2547521eeaa8899196e17ec8c3c63e18f512c459996e11c26696211ab15d86b0b1384aacb5182c9d55eff91ce46685fa448d24dc232c4887184c8c28ea1846d46467184afddb290b33a9c22a466a12751f47920885bfc4d91b09384b321)))))))))
(br 157
(br 128
(br 102
(br 89
(br 85
(checkedBlock 7 6 10 0x48488c0d2713d9383f9be5b0f286575273cc5c8a91b4e6aa294a29d5518b8e145c88c0e6e3d53722a1f6a5a2a5b2b1f73d9395c4b6225ad118a83893d3ca9c8a9fcfb93895ab7270f2164fe38a9c206722167a4db5e1e49c4b55a4dcde375f13a4f49ec9c9ba6d0a2572713737889551224e89142dac96a6f113891712b96c9c1fcd2388de0fe7952cdd5b1d)
(br 82
(checkedBlock 7 6 11 0x1154b48acdc2b62aa091596c9c8da3e938814d88521e93aab3923e4de3693d85130525a4dc6ac9e2a24f618296d0fed514e236a74fd7e1e7912115f2726f1ba28791c28122aa2a5a22f454b49a8f95861145429643c83ca369f23a6742cdd360a398e374504994f1ba2a3a8503a87f31867379051e237452b8590ce3f9045540ce48d81ecce4d8ab5512b5)
(br 79
(checkedBlock 7 7 11 0x111111a0b544b63649dab5f11b709375864e45c5a52da1a6f0f46c6aac3273cc14318812da568b84de5aef87a5c1de4dd14fa1371196842bd49ba6e3623a9688ea15114d8a0c551d56cdc26e2ad52c22832756888cdd371b3c92726f1b22a4b6da4b470d152a25ae13ecacb09278dbd502b5)
(checkedBlock 7 7 10 0x87cac8a9214552e24218e2a975abcc4164e26d6a7b07f4887b4a9364dc8789596a2a797d82a4f6379214b502892364b4e12aa3c9fd029525a8d91b9388923a3ec9bc6e5aad3a88dce47ac5495a228dcb5028f5ab3c29d377d896a8b370fe33a04938b2cde3650d378ea3d6a26f270ad93a6f1d16a82c5c5a8cf1b708b51e48da9c90a5c3ca3646d7e455277d95c8dabdaa93))))
(br 95
(br 73
(checkedBlock 7 6 10 0x7dc9c9bc6c1c49f995f7211f6476064de2e12a8f156578d8fb939173ec988b52551f1b7086acc496d56174b09d22c2ba55462370b27e93bed5e2068f4dc386631b568710e2910ca49cc63d51536ab4859c238a55566f10e35d5e40cfb31846ce63ca9c7dabd2a12aab11e256624deab1b10b909372a7318db54da9b)
(checkedBlock 7 7 12 0xa70fb579cc7da168ba8c758873ace60710de65475524555a8b10e9b81853bed17145555030b51b2442d3621c43a6e0640c2391f554af0b51b544863e3dd9232cf7888f72570f47d1b26e2570f46d4e46dee8fd4c98a3f173990b13f2bc7c27485a56c32721717519210954da9c85c5c338aea891b28a2362b11afcdc8d931888446cf5f8ebde06ab))
(br 86
(br 100
(checkedBlock 7 6 12 0x412369b1de4dc8423c21c634d92610e5319c959cc9398d56fb87cf446de626ea1c6d1e28f0b26f1b4dcb44993e33c9f47a0623c9b29e36031a16868f26e9b236a755c740c6a327e937d8a33ccaca563ee7a634781b46355c7e8627e458fb50d1f319c48f8630de458a731d7df65643eea629e5640e6f69a19e53715)
(checkedBlock 7 7 10 0xf332c26cc64b92646d3f0f1219e8cf15e4aa4c4490f3ca965a24e4da94d58abec7ba367a89b8a84f4ca45682915290f46d3d287153c8851e53e2369123650e2a7945cc6ab10e1367509b969f41472d3ea3d3e1378e9b43589bc74ca75498549d4d51526aa4d1233c4551d4d92a26cc6ab1de23d5650d034da7cf2b5))
(br 90
(br 83
(checkedBlock 7 6 11 0x51a346598c40cd6cf1363fd0f3184d96503a788798ceb40e564451514590a2a8926df67b0da548792254a146fb6a8892369b64a1c43cef3982ca148da6e494da7c46e6240c77c6e9e46e6e26e7dc849bc6ec23bc950fa2988eb84829f42822a499bc0c87a6f1b0e66a8a2cbccefb4da4c4744dd544468a953083da545868a8d2aa474b0c6e8a852c931475611368f8638ec44f2ab)
(checkedBlock 7 7 11 0x3ed61042cdd563cc3c8fa9f1ee9ba4dde9b0e604110a3531a4cce24cde4388596424cce43c6d3624c630b29b0da4087b25aa298c9354994408309ec6f19d520d4b0d14c68947831904590f720a048d081208444863dd1725a04caa911b4451f7ba6d56cb))
(checkedBlock 7 7 11 0x16111d32aa4554ca10ea99ea54909159986f27e169b1aa445053290308b11f5f27a79b098c9b136595289e9e43d8e6093153ca6c8a88a9ce7a714aa9c242930f60a647c16c2f36b94e0ab6bc2c13ac96bbcd3629425d3e3781ccde8952c144d91e2565952aad9628a136ab8292a28a416c28929d4b211569fc7c9684acb54a11b3d26e8b111e62ad374d93d93c55f6af)))))
(br 90
(br 142
(br 95
(checkedBlock 5 6 8 0x2b42b5465549b81b9c5183aa3c815986b40c1368f37902b373a648b96693)
(br 86
(checkedBlock 7 6 11 0x1eeab0ab46e4229f5109749db65e32def2d1178d89d2accbb391ba78a99576d8fd2c4f9264d89f08f1acb393a4c4fa36ba9a8a32cc799663dd1e931e616547b136775cd59f371961374986b4fcbc1ad3e50d371571f31a8dd64dc8d28c5591b14f034f9e536c9)
(br 77
(checkedBlock 6 6 11 0xf308da7e5e5151b47e0aa7236a594629e546871b82d1c1652f34555556632aa3ea7e36242f31554fc6d83371e681b9cb68fa29e8f14757cc6e3063afaad96f7)
(br 89
(checkedBlock 6 6 10 0x544276d25e66f450a53ec842ad82e3102204794c860d7450e0b515550a079aead325236a8a14428a8a7c933cb04b21271b33cc13ebd4378a5c5d560ce39a643f8ce37a95762ac49abd9e89)
(checkedBlock 7 6 10 0x2ac8b90537a94a8aaa92b24aa9ee5448bd0e0a8f23e8d9435145cd6da1d44a8d2e2e0c68d1de891c68f0933786f5589728c1bdde933e92b25ae347a95eecb0f765831bdd563ddc62068d9c72faa8a8c7c79a074f0f348479bde57457391b28a0fac179c847989327c5154a3e98dc6f710231a8e6e1647d28a47c7da8a1423f517ab048f89327cab93c960aa7)))))
(br 150
(br 95
(checkedBlock 5 5 6 0x26a26536fb3ac2c8a3568a3236b34c90b28e49d3759c6d26e1)
(br 101
(checkedBlock 7 6 9 0x54d0b1c642d1e3bc95c2d4a50d0f5704d90e51527217791b59d1c3fd4a478fb49911126a53bc1bcfb0b4b9351130b07d8588923c56a16933693526b1131bfd0f67089529c6558ef08923d4b538894f50ca79365bc439375f1574f52bbe36f7)
(checkedBlock 8 7 12 0x2ac4468a7aaec4995624d7624cab01e6ce73558ff4dd26cf7d90b1f6b3849cde374b156f71fe1fe9f85a8d1ead1560f747a944a927928eb56a8d9215628d4b275db8c9b9377792f888718c6790a33acc47d568fb38d0b11e3ed1c4147d9e55614afb4fcdd825da6c5593e4ac4a9264cabc4a85d4c89924cf2f51f4c61743ea4cfe2549b9e47d2653607928a8da65ea23699205c2236992048952c9c25502e75d88790f93bd48db859eb3)))
(br 174
(br 122
(checkedBlock 7 6 12 0xa1c5d1f0f267c3c2ac8fa1e4b4b09ca4a813e93a4dc4dd4347899599971719f1f2ea8cbf17e5996150d258b8ab8fc142255a38ccb1434ca6c1755b513c85998c36a6c7d1369907d498a72cd3e51d374d9e58321)
(br 146
(checkedBlock 7 7 12 0x7318ca943a144f9263051e2a50e7517e21ca799a7465946829f429cab448fb1824e9574b56a0a5f9b42b4ea11ead11e4988f56904f2408ef448e342c49bbcfaaf0a2152c93a84398c26f2128e9bd65f69f3c83c9123298c41592594e85590b26efb499041f681a9e6a3dc7b9ecea3dc7ba1dab313689f126d5087a586a9e64282b24fa9b14e4d8f7568932057ee1)
(checkedBlock 8 7 13 0x448b338cfb270e326cfb2116647d2153885abd7e1ec8d485360fb43a9c90a6cca12136831a1cca9924226c4d8fb31a1e3e7956cd45397e2cc36a3c8908144a355e1664ddf64d1565849b1f4d8468b34cafd177083555f213ec14568fb9085694e5fa35d60ea3cab432d1229cb3a4e8f7182ca8ce35f8e356a355e0f35915a2bcc1268182fb50e424d4f8b28d1aa47eb26d4d83196671c9c0c69323449a6d83213e89b2fdc315)))
(br 182
(br 86
(checkedBlock 7 6 10 0x14343c6c558631b50f1f09f264ba2648913e7946c8443e3f3511a1c68d26cf209231a340da874ca6e720c63f87d98d0e991fe0e346abc9b23e7da1eb2799ac543e8af15e8f11e4fa1cea0ba93236870872e88f649f4498938d9d552354a5992498b3579d5122bc9b103354c68711e7a90e18c18eb26d4daac2bc4fd4b485f69b64a7cf325)
(br 62
(checkedBlock 7 5 10 0x46cb0c146a8a51968d0a752a6d8229465a3495966e105960a6e731515e1c7051c21edc75f1c2e7242486c2486563cdc6fb5387094a572bd6628c9323c57b24378a30c6f74788d9eeef49881126ef2366343a95961d4d50ce29c19cc6878d86d11e5928a637b8a73dc8760a9418ce790b253725)
(checkedBlock 7 6 12 0x598b2f505fc3e3f350f2448c91122ac632ca954e598a53253624c815fc944c9522368aa7c8d91b455c60e12be2b2b47d7e63478455aa7930471a6425c873dcc13085517e4391f7b924439ee614c98d3646c2acd58a83cabc3ca0aa529a9c8a95e455c228c9311b49abdaabf2369c8bf29cf76aa6cb21326a8812963e26643052424851f0cb43c6e72f5099a28cb9cc55128d)))
(checkedBlock 7 7 10 0xbf22e2cc5982898d367d88cdd2b09b132bf2691f4acd426d35288a7528318b2a726c31936af648931aa7aa057f252568d84aeb30f98826479a8ab32708d21eb31f9a9414d438e9e38e56938c12fead8adc9df61576b8f9e66b598a965174a5cd498b264aad)))))
(br 86
(br 100
(br 142
(checkedBlock 7 6 10 0x137030bf498a1b3d1f5308b11e635199e49cdc8aaa214e9f17e7ba4d37496d226c4da869f0a5d3d377b97e93b2c6c215354988ba4f695444dc84bf318973dc979ef5f25a8d937374fb8c46c28e87159b91f10a544f28f9391b0854b88dcdd3e794d8369a4778da29cafd0d1f319e54aab)
(br 138
(checkedBlock 8 7 12 0x1435195493a86690c64d53e0e34fbec6b2fc3493e4591b1046931a3ebe07367a5c9f2ac5593e4995947c9c157434df022fef21f6abaccd4daeb27a38cfbb692fa1a6c8d9f614622d36fb7f8f36a86d08728cd26347abc4f91a1575f3f828cfe413189f09bc7c8f3ecc6a31469534879a9c27c8729cc6cb08da1d163fd473188718ebe9b2820da0c4c6abacc7c4d527ac838c829b4d6da0ab3f8ab53d6426ebe93dc44d92550cff699ebecf2a5)
(checkedBlock 7 8 11 0x4de369b11fa5c847d879878632ac7da1e3e0a53f981439a4a1a3e7990cd4499161a4999e62f3d25a39eda46c194f321538ab2ae7da7dd61567f05520a2c208732aa8c4a8554b5466906f22c8f8877d98d4622c26cce8b98d561cc208ba3ecaa4b48ee34f846cfb4398d4e79528319123c90b10f1f2bafb3489f21c790f23ac9b2898cfa9d216d50932be8753c6c3a952236731f4125467531a3d5f25)))
(br 95
(checkedBlock 8 6 11 0xf526a31b5415ea322c4795e638ab9c7a8455ceb3a3a6a40ce31c27aaccde992060c6bb38c71d1c819c67dcd5aa8723e2351b7a91b49c8d9674b15336c7e4a8a81b64a8aa4492b8447ce19b88dbbe2e93bd4de40c8ad9c7dc7c8f93181cdcf72baa8839c96b23d6c3271224851f7a91f8ea34b68b3a88990ca959a6f32d9aaac0a249c8b254d52221d1b43c3191f371de22d1b1749dea4844c6368587dc953d93d2d356a93545c4de2f25474479352ba6f2d1ea5341b5eb4b8e9419295322cb396c6dc293)
(br 101
(checkedBlock 6 8 10 0xa525a27cf2455430b4cf686797fc3c48418ce6b1d9e6afb18296a2e45d4613d32a950e3ed1f0a626c864f87fc54c6a723e90a5a3ecff8ad9c5a62a50c8aa674152deb173c91d295eeab)
(br 93
(checkedBlock 7 7 11 0x26ca71368714e18d0f1f12a8f1660c6873fd4a50c8714ab36a9e48b83fe7b17072348f2950da8747931133acc7c9ea6b435392746d1747c93a2e5463ef51de46d27ac8690c68524e439b48f9e54b252ce45d1fa19590a536d0c1b6b31f93c568242ca18349e4870f24d4d29547c9e5aab0794543fa944386daccd63e59dfee7)
(br 96
(checkedBlock 8 6 13 0xe31c62ce6ef342c286795288f498cf4d81549b479e5670f1262bc9b9e53e13e795289b0a715cf227a79318794aa944f54a2db217fa7e2afb14a40d1e7d83ca3d66e709b244ca3d434a6e5a1fe692443fcd29f13d9ac751a016c836947a9446c75ee49492da405334a3d3e8d1c614a6d47cb50e4dc4dc5426e42f510f3ee2a3d49126c379a426d0a7a8e41d6938e51e7592d64908fb8abfc719616049f47887d649bc86868f8f511e48c9ca8c75673523e4f4530a7257da94f2ab)
(checkedBlock 6 7 9 0x39c429222452aab1159b9561468f73cb48785589aa655f151571d38845d56f53f90f055cf5598ab9d3679))))))
(br 106
(br 95
(checkedBlock 7 6 12 0x10e55a549aa641ec874a8934897449c38c7b2ac9393c9522262934d44d5c7274c91b10e49a6c24e369a91b4dcf74d88da4dc2ab0554b31b498ef42dc6afa69b45d887719260797a9229955812d1631a65460b2a311b2ca4c49d1e2cb8d5e8d1110e73555859498a6c6d3622f032db1b7a84964ee314649c2c7192659c6d5e9d)
(br 89
(checkedBlock 6 6 9 0x47c9bc6c579c31704ebd6ba9ec9c8aa4efb13e4e95d5053252c3c47c3f8c70f7aa5c4dd364a94a4153aab)
(br 93
(checkedBlock 6 7 10 0x8d27c45d2aa526d922443fa950555b8c2464e529511123fa944a94a6d6491f22a8f8a521cafb98f306b2398c8aa428da1ebec94148fa6606d52a7c7093d5298c87a1c3d1aa7)
(checkedBlock 7 7 12 0x10e4f52a9d0594d925448a711e3c89d1e4b24ab8e7aa52428da3e27a794e84f4fa4e88728d1af353abc24e7b98c6d558af4a86490b47c7d46abc11a631b49f9b88f47deeab4d831bcc4387b0b6874a91b4947b8db6d0779650e3dd1531cf54a254b6a7aa579b243d4a590852cddee828870c92cbdc2cc153aab13692a9a5352a82831c3d1515612ac91954b279ebed4ec1))))
(br 122
(br 95
(checkedBlock 6 6 9 0x1468d0819be7a46e5a58487a3e81cd51a47c2f8ae38d03a7845cc6c114e2b9c4e76b26a46ca8c0e9e49d1b0ae46ebf25399e53aab)
(br 96
(checkedBlock 7 6 11 0x13af309b79996a514e4d9965989e9f44d94e5993d47a7c6b93d538ff658b4cb49e87b18e5a654da94f30f0635389d598a7236b31378ba1e24e362ccde8f06f59a753e1968f1e632d1b3ccc6a711e4e890cdde629e369b52c1449e0a13653c164214e46d3705a689b13581a3c3cc3c2ce2f059e824ce2a72369b127058e81966382a3c29c873689721cb29b5282ca1c8f9374d88ba4e4d59c153aab)
(checkedBlock 7 6 11 0x9720aab1518ba3646d0f3c8a945c7955a94cf166194499051e35c82a3c4167a06d34a3c8735e5a95558950d28f21cd7036b5d2b0f1c649c8706f49c5d1e43d1f53c151a26c9ea9c9e93d96b5c9ca5b1b19611c6f5991f53837c5dc70523a21e5a10b3d2a31d0a37f90e1533937cb5ae3bc458239b532d71de21e9921f396bcb52a0d23c90a8d087208994a89914cf26d53aad4abb)))
(br 130
(br 95
(checkedBlock 7 6 12 0x3849915242c8fa1e8a88fe064335559c26d21e8b8a324c4cacc36ac2ab93cf42bc99166c1a2cb422c93a6a6322e93558e34749a91f70d349a8de18d351466f32a65528d1c619546318eb38d0e19526166eb738a6a4a8112524a24712362be4f451279aa8208b37b5d322348125439a255e6904d8f93d9381369b1f9a93f2ba0f44491459936b32792a44a2925ae91753d1fa8c75569d)
(br 96
(checkedBlock 8 6 12 0x9d13e5d89f24e7d893a4b6185a95268f11e08f94c6338abd560c6411173991622f3d319954acb0da319150794f8f33ecc7279e87d87d9ccaba1865798479570f0caf33ecc73d5284f956590fb27aab2c98c559c42aca53f8a5319953aa70999e81bd322d3278ecf53ab327a1bd3e648590c6692ad3a18c9f13ed746843d1e19637473dc19421cb2ab3684290e594ea9c3ec96c2d1e1e64d126438de594eb5d4a9b)
(br 100
(checkedBlock 7 6 8 0x29c998d79689ea9ad736aac8e9ae23f1d4d8499f48926d5e2374d1571d1567d8fb9396114355da6372553a74539c628aaac743de3a2262b3d4296d24f3db091d16993cf422459b088f26c328872ca9ed29d10b35c6bb8c9bb4cb64aa5)
(checkedBlock 7 7 13 0x890c6e311a7185323637b8cfa38d61152ab0e6549bc8d44896c6c4b42eaa5121518ba3e7a6f27a8fa2eab59a945583862e89057a05121ce9123ee132a9c8da2ee34681cc6721d1a4b433c7c8f9ccde8906f8b91b45d1f4399426c6f8e90b4f48591a31a2556d711fb083c8bb510558c71baa863a29963a21eab9ea9c2393d22444c5cde7384db9c7386f44c7502b314e8d8a8a1c238feab1666f8bb8d4abb))))
(br 82
(br 142
(checkedBlock 7 6 12 0x225eeab1ae514b373aec6588d478f739d4e0597baad36c11c624c549bd9623c8b8959f5ee50cf78d859e96f747b2c3064232deea720629e3651a6c4d94e29deee3318d71de2c859224c6a70ca4f4b29b0b244a8c1fe221826f47836879224c618cb31153bdd56c9)
(br 158
(checkedBlock 7 7 12 0x43c5666afb10e18c653caac4a8952691136828d1e44a352557b242c84cacdce32c99b5dfe05b43a5411aa726cb27971823912d70694a8633c82e35f88a34b2a755aec3ed2d07d10f21e7dd7cc6655390f4dc86da11a3ecc67d0fb47893bedc695ac8951c68f0f30651e4c6fb539c727099a1cca10f0f2befb3ea6ee2c1)
(checkedBlock 7 8 11 0x3ec7d8793ed36c108f225920631897413918994ba590e79ca6c8890f9ca25761c6659f46ba6d828d17650d9659857bfc59c9dc63ecff2cc4e5763ed82e34a8ff043aed2a35d36e309770936cb2da73ace5f2d)))
(checkedBlock 0 2 0 0x0))))))))
(br 122
(br 95
(br 85
(br 86
(br 70
(checkedBlock 7 7 15 0x1e563152428abec1fcaa0e610f8e8be633f891c5d1655588639cc39a2ca21cc9518e848a0a47218b9238f98cd215445935237913558818caa3c83c89c636d90d843388b3a89aa2a9095548465d463a553f8870919b95c32cc681bb4909551df75a0ac3233c96490894d5612123510ce29d162464b3cc848195791ca6ea50c40d1b48ebf558a87317c45c5f518934589e5a71)
(br 60
(checkedBlock 7 7 10 0x11e31d0f1f0e71b10e4591f172368b91f3bce66f22e0e74387863938aacc43fd0e06ed039cde365464e50d4f2628da4337818871de318e65787cd49b85721eae1418ada4b9d74abaff758b9554c460eab0310f2b90343d5e6a25b17778b497360ebb432ca9ad864f23)
(br 56
(checkedBlock 7 5 9 0x398da93117a190f7da2c48e4a0de9121c84a3693948fb46ca1c3e6a3d132439172467f22ebb459270ae43c3d170b1a1c55272d10e08b3521281a366f489030e70f26f1b498abc8c53c0c9bc6c96c3d1755)
(checkedBlock 7 8 12 0x39cd44586339cb42550e15491cb49d3f9a443843d039a83b918bb49a1c8f3492345c2fa4c9a85f709fd326d09322e82092b107f5888b1ccef126919fd825924621d2628c7f1df5b0ff518b9065a24c8f12645d16ef289d44942cca449d0f26f1b2c9092871b36cd48a90946e6a46cde21c229373bcae7322a848ef8d9bcb236d547a40c46dde93a4c456523beab23262a88a1a6f0fb4cd4a291))))
(br 135
(checkedBlock 8 6 11 0x6717c9317691926d709d26a6d98a3ea70e648c7323d760be39b2d26286adc8cff170ca388714688d1c52a12d609d4a08918e61ce86bb96a548226aa70e293092389cc60c8cda870714e8a911e399c51a2448d254abafe1f67139d4c7dc0c304ef298969828f3189d0e29539d0e6a073a9cdc47c0ca788d1622352d38a54e743768590e14c994398e13ca54298cd2359640df61326d2349da19c52635c0c77f98d5c8b863abd0e4657)
(br 142
(checkedBlock 6 5 9 0x2064c52d8ba641172cd356211740d62ed2f255eab234c87322ce28d2d2aeaa28b8abcf54f50ca5cc4a18a714e71a7d46069d)
(checkedBlock 8 6 13 0x26f1b2631720a8bc7c9291b9a891c567a2368fcd6a248d1549682236cd2ba48d039a91bb2a76627907146839a465909ec9df650e364de06919c53a04d8d6999bc0c8fc6d9b2919a57440d9b579188d11b098f84a69e29e3e9ba343891f539319bb36375522a7792750e4610e9522a6d14e38d2343a363e2a71f2872714393cb449a468f8c7a1a363612a7691c7323ead85d5699edfe87238baecab84d1c4959089519a912469d9389123e7da467112d4a8fb0c72346ac62a22a8d4b49d28693c8e2ed7))))
(br 73
(br 141
(checkedBlock 7 8 11 0xaeb309143ab44fd22a707d4c92a23ab306d5d95d6a4dc928a1d463a4dd3196c5d5ae103ecc69a31cb39682e9641de9b95cb28d04ca9c469c257a69f52208b95e5a950e231d432ba357622c459cc1c4a21165f116719681c4a28baaa1c9baaa2352a3bc7f5995d5a2cc54662a1c5d3711a3e8711f48d45a9c7787f328911de659651a32c4df22bc974aaaa24ddc2c12d3253eb1e3ab1)
(checkedBlock 8 7 12 0x11d3993724f2db1896b5c3bd27544fb1d25aad2d8a1aa223d76b511a235220b2a19cc27a3d76b125a3187371ab59717131538ad4b91e2b4b12b82b91e11e5509ec13eac58f0f16214f270871ce4ead84a2a15c2ce8e93b544595553d4e1efb1ae368c735e3a26f1714f4dd626b88d56c8453931556fe35ca731e9f1da886bc9455531bfc3c1e6425563b4f24a35e43379a86bc85252ab1d125a0a3a31eab2f04ea55ae63c3c588595ac5c17f0eb795d5b5695462e2c4b1adeb52bcde8703))
(br 67
(br 88
(checkedBlock 7 7 13 0x11f43c8a93d87bac8bb2c43e6abb1173acfb56896a6afb8793525576731d622ceb2ec8bb2cc60ad3892aeb11b45d5acb11b2592abb39d0c47c47d435852a6328e23747a1a2c8dbbdd61de45ca450e8f1b6581c51b2922e56c6d772314e6b96f29e1f0309d23411a738b9d68e4b51724b036b91722e212634ca35760b6244de40c96c70734691796a5493927968a1aab2325e128198d5ae3)
(checkedBlock 6 6 11 0x32cbb11647d4331996286635dc8c56c0c7190f2ae55e6b0326a49c0c75d5d612fb22e4b39b8d5a38c12e860db1771ab576d5))
(br 61
(checkedBlock 7 6 10 0x14efb28c35d1d5850223eeb43dda991d67d8eb3ece618e338912b9f46ba5566235c6b112a5396154884ca4e346d321d659d1cbb24e0d746dd65b2925a4d492ac35f9f87d23612e315512ab3a388d22d4f1b5892712d4f4f34728e93a64a3047cc6995da9dab23)
(checkedBlock 8 7 11 0x15a4852d7192d11f472b5962a42b59638a8d768d176063d0e8ecb0e6bb4586ba3a1ce5ae328ecb478b30e6e34bac4a193d27b6159850e8e8b10fa3a3d962b4d716c7f0be56a5dc622c4a9fd76990ad15a8b9185dc5d4626ea323677a6e8b196518ef599762eca3236b370c5d322ae6b9de4aacc77856d566e8b1c62b7231c68f5d87351d030e6bb45879254134ea1e55a1cd768b1c2474e61cd768f59c5d626f)))))
(br 90
(br 101
(br 139
(checkedBlock 7 5 11 0x236a2a2a5164221e56c841271b2cc76a343051a05661124dd0b31a88988a39b95b2d4b82352aab16646d51081a8c8686144879048998a4cce2c4b8aa31d162a8cb45746689358d361e96cc51ea90b8a3d6246e4a4dc21eb65d68f439092343d1b9889310e2b55614590a825949d9ca3acc4ad824ae828f2fe24c5da66e2b78b78b2abbacc65aef)
(checkedBlock 7 8 13 0x2cc43d0e470509b867b3bfd2103c896e25693f95c7f99cb2b109328e637d936c1a1c548e966126b3a382b90533a4cef9bc6c2cd2e0c73153898a9e3651c4855195a9dfe5c54154477cc54323a24365546624b52177a4e6f0f))
(br 93
(br 83
(checkedBlock 5 5 6 0x11f9088d1fe7970c5446e623fc8fc6e430f24270844a948711a70aae3f05)
(br 74
(checkedBlock 7 6 10 0xab27cef13e49acc50d3221e96c5d6677cc409b3398c989664c51e574c91b121a1a630f077cc54347c5d260e64dc848293187d3438cb32b91e2643923447974e72d4f8ff439841cc87908879769a1372122f317688f1272c9ec8d9fe43a6e5ab1)
(checkedBlock 7 6 14 0x4692745c8baad12e313e24e671bd32b323e7f90e9b14a55812371c84fe9924c87568e11c258aa51e24c8788f46e3e874d842a948da4e931214168e4b64e995997c1267926dc25888f0878fa6c24e7970ace0a0a0a9512e30893f93e49acc9896227c6f24dc28f8bc9493871956ad0854f926b315658a3e2eef)))
(br 103
(checkedBlock 6 6 8 0x28cab22a4ad378ba068f07f8ff39cdd5611e7f13790b8526fb22a455f64ac932421e4beab8780e72124e1efb70a9ca8a1e3ed0324f0f25652d1f173f853c0c96c5dc2b3)
(br 96
(br 83
(checkedBlock 7 6 11 0x8138c1f69afb093127519bbcc28efb3ce0b6112a0f63ecc6f35281cc9afb09a05d26bece6b34f856c851d14a4147727559fc2cd56ef28a274815990f0ad43e428ea6f030ad90bed262b420c7556e12062068da4e6e14af38f825ac425a94fa24c3c8fa6324a14b6d909b43c8da0f2ab22a7326a7df69b)
(checkedBlock 7 7 11 0x11d0b212e693588f4386b0fe4b5de8f3cab43bcb22ce8fab50e1fe15a36c85f6679ba6c8b88ea37472367dc9c8ec5dc225c4151e3bd2e4b28e3d9262692d4a90f7799d322043bdda8ea149391749e1e169929663b0504b4793611e598e82ba3d5a795589b0f24e9fc2051e0b247ab42b934f3250f215d3cc862eef21e2ba2e3ed0f9393646ca6a5b1705d969841065a91c9c4568afb39a553eb3))
(checkedBlock 7 6 10 0x24e26e909fdf647aac40d1f1e67dc56cea386f20640cdeab08646e069f9ba6c878428f219d02955588dbbc23d1b77a144288530a545868245d1b989e44e54d5864e45d1b77a053eb31218787f23498931569e5562422a6630f588a0a630f16681c844d963152722acb3909219b8615345d98c6d3ea7)))))
(br 85
(br 96
(br 86
(br 60
(checkedBlock 7 7 12 0x1234b4aaa1f351254dcb248cfe1bc4b389374dc743b63a1670f9ad4426f1b9ad8496a3a4b51d9b89b24717929238fd2c11eef968b33bc9b4d61e47c4bbee2b5924e26f5d584baadb412c9032c2ae8ed296ea40c52c3eda59a18a09ce3e12e4d92d275989b94e8b0a5a1a5c494a70db37b2a6df721)
(checkedBlock 7 7 11 0x752146b0ea429643ece224c973acb4358715386d0da243410db2d779654a26c71bbd1e4545669f1b48c639154d6a71faaa1c4de364dc428ea38d0e1e1d485928631d431a14718e89bc6c5e4aa3a90a38c3c428851d471a8c74428ea38c56aa0b27f09b38e8646eaa22c7f0e6977d9c65ab1))
(br 83
(checkedBlock 7 6 11 0x3b43589b829b42bb2736a4423e6511f329b50e4747d8738f841439b60a484ed2c33d2467d904f2a523e48d1f49e0a2ee4224f05a691543c77c8ca50a55561221e1e13f27829b67a2065153d91a832b246bb0e24d53d91c3dda26c7090423d6227cf282aaa718ea1448e064390f23e4f934319c60a9d)
(checkedBlock 8 7 11 0x24212f2b7688aa2e9109331c3c4cd237da7e7a50c87d563a8510a52893c251736a3a2965a1f7154751b1059b92699c3c38ddf1765a3c384ce1de3bccaed3a8971df1713e5fe47270ce3f917958ef87bb4209512cc750a10f414be7784963a17e5ab1414b26312d0e1b4c75623848ec9e0a4d4eacc8f93e47c4163f674b890bfc10b21a1c3c3ca0a43c7d8e2371d20a9108dc750a9f25643e3a971fe50e1e0db2513d3cc8606214a527484a1e47e0a296426d7d99e6e9b)))
(br 93
(br 83
(checkedBlock 7 6 11 0x2430f1c30524e47d27849fe1c4a9a1c8fc861e1c4e11c28d24e0626946c8646ad1161951246847d31879ec2b4e6912352a0ca36a450e45499c7c8f8ff9591635d1f31c8c9e9239095321e3e98c3cf221ed718e46cda31c7e0aa5)
(br 86
(checkedBlock 7 6 11 0x48c9590fa191b49ca1c5e4a4b4792352a8f11f3fd0e11e9525b2b12390895b398e4e24f252544791a3884708e7f23c3f8e26f44cb4a1c8e2ee30878f92d12b41939fe24b2712556e4f2d08add687238b8871bc3ca4e5f11656cde439c49387146a561ed71434b64e31c22e8649b5e1e4848494390d0490cb62eef)
(checkedBlock 7 6 12 0x12108d358296824960a2965a473f8df171179685f52a1c468549bc54a1c1e52d37bbc4c8798e851a665a5f52b5c45d0f415520e2779164fa1477a35628f12347d0e3fd231632d93846d0427ece47cb48f97fa1c8e2e4b496a1e5709347c5dde1511e61e5047990842c3ca5488414f72358cf45862e22c7987bb41153d955628d1de45c4cc85521d47f9238b99d621630f2d2acaa31738cb5ae95)))
(br 99
(br 86
(checkedBlock 8 6 11 0x96d0c4de871709166891589212c51b0f053d7e9e8f8ef4dd1f1839babe43c2f9fd1fbfd0cc647d671b03f91aa7a7887a6e8603fc86be9b9bc0c2c51f07158c9e1213598b343fc399c65a063bf9c66ab1878a319a33523410969d48d2c9552348b2872d38ac62a2ea852944dd4331a2409b3a912389ce1f2d2661a4b0ada719a9fe1a54a8d0338df032daaf98cb585747ca7ba9ce1e5ac52dd4a8a5a296eb7f849e642fb)
(br 101
(checkedBlock 8 6 12 0x10f263172629b86b0c6a70e293aac6c43c20c163a12d8ba8d1a45c3591a4886549c6c32c3c4b62e244aaa4e3628698931aaa4e1e7166aa421e93244ca1514b4798b93550e1e93388713a91726b0f0c659c6ced0499961e2ce371d428ff46c428cf0f12d8a93555439cb61e7146ac48b9318788d26d0e22ed7474878879cd132d21e790ca448792ca36422672146d17082aa9670f2a31d828ff25a5d52d6bc5d46a5)
(checkedBlock 7 7 10 0x25aa32be43e8624e6e21eaacce3e47c66a4b330f2669cdf6090dfe1f4319a46d21afcde069b29e47d373193726e6b499632430f11a66898c3d3b3308aa459a737d94111b66d548e88da091baa9ac46cdc4e846c861efb81a9c43e5a8288558844c3c828893ccb54a0679ca444288548a9d9a25a9c83d994891e6630f1ae6692d1af255895d3a1624960a9d2424960aa515150d4f908779956282a163ab3)))
(br 101
(br 86
(checkedBlock 8 6 11 0x4dc2e3212429f9b86168290cde2afb035eea5e6cf41a1bfc0574fd0c668bd98c3fa7d63559bc6c3f9414b41c4ce8d4a8911c4389fc215ae636685f0866f19c4b49e7306f428a73f8e62448d33d546b86f0ae939b98d6211a4dcb535256166b196d448aa5b4109712e7f598234aea5a1c84378a7319350c7437d93350cb367cc4f30f12145476d44f225ad72a28a887a83752db5190d0d1a24b1b4241e51b214b5df17)
(br 88
(checkedBlock 8 6 12 0x43d364cd1e43c43964f224487859c3cfe8f0378ced787a6cea584ca45c90a2a4c490d4449cb62ed714e6b8634c943286634988bccc45c874347c3ce2cd03ab5e5a1db2548a541334f9e62e1ec2b98c4cc866f14e732a24dcd7b1aea678790f2121961e7f20a319c59a11b424ca912668ab5dda2a3172630f1699b847a4e2f1b8ea148e8638a82bcde360fe570e72b14e4dcae638781c4ce632564b5ae7922a535518e95196a3e2e8d)
(checkedBlock 6 7 8 0x10f24282c7487a5a95049c3dae3854e1e4414ce2065aa98ba9429e1e067879fd2212e46ccf0f06f21e9699d2647c5d52cd)))
(checkedBlock 8 9 12 0x9ba068f08aa7c473984b14c4f9cd2efb0e64ba6c26b0f4750a0e23389f39a14795690346a9c2c4fe05f8b85f9394e79879f6b321e8a9263884786b23cff3708b15c870c6977d89325dae71568712361d41e6069f4ccdd362343ed5a7113524731134f29f091cc4f224c913287f244919c51a6353826c4d9be1ed71624e87f48c9c548ad3fc5c27d0a1e53a1e4329fc28a1522a726a23c679c854c8d352b9614084f8de790a7878b2aa2b09e64e630f6a920a5566cd)))))
(br 125
(br 96
(br 83
(checkedBlock 7 6 11 0x1f4ad90d449187d126ad90b840f705242cf031c63939ee0aa513648ac6ba0ba950fa630f339936246a39ccc6991ae2546349e8e49e467b16f4584a8ec4aa6c81a42e13d8b0b5ca387fafbccc6a59e99448c4f8f327c93b0c9e7a1264fc164a1363e9e75d13e87cf43fc5d4f82098d4aad908ad0319f4ad3993f5f242a684993f5d9ec9e2a79)
(br 89
(checkedBlock 6 6 9 0x47c6ac3c929253c826a652a4b98e9b1238292147d2ee105726433a54f64789327c49882a3d3f250c64168a953788ad352d0a8ad2956acf44993f25584f327)
(checkedBlock 8 7 12 0x478954f820a5526d722a22c9f9b80ecfa932428aa7dae63b2c4b53a1ec6f22a3f890b84de7d275ae9b1164944fcb5054783fa4d2a23c28e8b96c3d9613e7922a90871cf4319c632cb52a2daafc550592b5d36a511e1fc35dc28b4f890b852749824e1e2c447a7e2ad74d88f0c752a6c136c73fe4248490cde2a9f3c89304994b2d8487914b2d908cb1624f94a958a9150e7210e64fcb4e34307337831a554a9b0ff90b852ead)))
(br 99
(br 88
(checkedBlock 7 6 10 0x1ec4f9254395524f2d8aa8c84a0615513f2d51c55ae8f03f9f61221c43a362a27e1ecb0d726a98a459a22b5524b5d06327e4e793e863244d722a90bcd1aa70af961a3c9de6b310e3f88b1167321ce24a5154948ad544955b938732ccfe22c43a5ce32d378a1aa290a6210e719ac3c3f8659667f2bc24f247c84ca421edb210e222cad9ce1f2d2be10ecb2c88b38c551aad)
(checkedBlock 8 6 13 0x93a048f91f21e794eb3c93a942ce1e25aa311247d254793687528468999c65b214faa44d9462cc8b26c7f8de2ba8d4a0f246a6d9e49d154f90921f2d11f3f9e487a2a5100ed4a799291565a4428e4e26e1e26e3e8a9c50e071468f29b10a18d121123fce2759689f9a49aa5a512b29a9595455b0f65a18d3f0f6da71468f314e7326b0315da08f354543ac9519ac24f29f0fe4489b1fe5a28c87469750b36d065a1cc6413ca9642ad))
(br 89
(checkedBlock 6 7 9 0x4f92949b2c84a1e678d52c487a4d9aa71c28aa1e51496994b112d4c61e8a9e59e454a72c2b123e0f73187b559b47047d5140a5449a9dab27)
(checkedBlock 7 7 11 0x2429343c90c549086793525d273784ca422d2618c8b909758abfc4ba6e485153fc478af376b897242d7127374d893a4c45cdc45bfd4e12a9ba5c7981c53e79398e11e68d45a9ca3a661174722a9693e8179856e4d8725c4aa9ce69b6792d0a39687d3cc84538cf0c6a70930ae8b37ab43891e24c635396f58cae9f9bc2435dfe33c9f242579bc54538a194e8b498498568fa4695e868b9bc3d96b1))))
(br 130
(br 93
(checkedBlock 8 7 11 0x934ab540414aacdaa21ecb09587d0d1e9f059c9c24d234a9b6c2992c4545c61c66bcb52a1321664b2d24b1d5988d88da4cc12c9b53647c90aaaa8c74939c73d53a942c4a947893a6413f2726ac56627c3863ab116270a7aa9658e32ce6b84d10e6d8fa6c448e39e892ac63ab3529bc9191f4d827c8f1b18f0f0a8aa51e23e87176596d14b41035c87249b54b6112346ec24cac52a3cc6ac3cb0c8c18de6294d543c7d4e8d)
(br 96
(checkedBlock 8 8 11 0x3cc4e92a93070c0d1ea513e49452c75ae1214fcdde69b23a4991d4784d22e87a3c23e5ad74a887b5c8da3c24c1be5b1746d1ee106fa3a6e4cc4798e9387a6d4acb13643838c752626c289c53e1e623d3e49cf52a26c93b5c6b9274f5e64152863a4c6b8c71c527030ba9192626f1d485ae8fbcd2ea709b3392e26448cfe24e91935333d28627b27b486f14e9fa8c750a46c27c97a18fe205372d0794f8733782cac4d53d89f12645d274fa3c2e9263db5482134b09e5333d4a831a9c8b92a2663e929bd3ab3)
(br 89
(checkedBlock 7 6 10 0x3547d11d70a744964e0f649d3ea224f254e8931698e9bcfab123a1051d5387d4764a474dea523a8d84f9267d0d79e8a8c750a31c87b5ca893d47c5cfa6f5888dd1c24c9f969478db84a391b31c8eaa3175492d46dc26f52b2c538a724e91a36914f80f27f91d843790562cd)
(br 88
(br 101
(checkedBlock 7 6 11 0x13713f431434393726e6f8e8554faa726e6f4fc6c18c929bd1e18c2af2d4f51e4ccfa6f4f833a4c479374f5c2a89be3a1e44795149817d268d51cb5af17147a18a8a4d4e27caeaa2939b93311d4b53511d46d45aeaaa4d8f0f)
(checkedBlock 7 6 10 0x4dc8f11e23ce2a320687a36252f38f84fc0ca39264fbce6e9b10310f38cd50e4f935515295544fd86461299bc0c5566f1b49a9c7184fcdd255188ea14711c3254984a66e92c0c9691d4691f3886bcd64ae347871a9471a7c1f6361c2853346ba340b71d709f606930a95450a2be6324cfa1790f625d463b4f46bcd4ec7))
(checkedBlock 6 7 9 0x710f33d93e2428ea7246eaa8d49a9c8fa6c25c4dcc69f3e9514795101963ae147a4c1f4de9f8d8a8a4e1ecb)))))
(br 135
(br 60
(br 89
(checkedBlock 7 6 12 0x2c4a1cd53d183590816a863cb54b4109f6089ea55aa354971aa9f56c844e95b3115a50ca7d1c66a9d3e15a2434796c6c9695ac75289a8ad2949eada4f4c69596d44409265694b4113e3bd4a5692d2cabacf52b216a90431d4a27463a94c113a5894a7f5382bac752c844798eb177c7429b2b56d3d26c96a82576423567aefc8853c6e6299)
(br 93
(checkedBlock 7 7 12 0xc6c702b98e6ba356227a6312146b1d4acb09313e2a25946b2d628f0baa5b516b83fcaecb0ff9ea3d3e952860a9cb4c649bfdae2628ea158e9b18e31dde3fdae3fcd51965735cfe18c67b1d36264b1478c723c7f91e4cd4363a6d0ead13e09898dff214c870d647fb5c6391b3190f1f2ba386ea9ecc54aa7)
(br 88
(checkedBlock 8 6 12 0x8b11da1b5c127273fe7a126d7116499f453d8f518e8eb0c64858e9323a8b3888b126cd03da940d4fa9379b1e62a71353889bcf52dc893746e620c67d35d820e64fcdd9e9b13627c8b1fe9b5689b24dae2a32d126545ff3d3e9211364fcb45393f3d09f7fa6e63d544d82b98d3e49d0c319364b526d713d9983ea7d268f38811e4d93e49d0e5a50d379ada49a8568fa9f1ae9b23c9396d44b21cc47926571598b89f18d4f1b13d4b6aab28a1a2eba214a1ab6eaff28627e663347d49b1e62cb)
(checkedBlock 7 8 10 0x35c24dae25c933eb2c3fdae4b58e23ac7024e872196b2cb29b2b29aa3a47c8e9f64226ca513e49a3e7aa70571513e98c9f1de53b1d1623c47a7c439374fb1d3608d459366f057a1936485315398c2428d2193113123941484ae10d8f4331a7c1333139b3d96ad))))
(br 70
(br 93
(checkedBlock 7 7 10 0x31c4f89f63b2c9b236a70e2478c711f909c5362b4354c6891c42268222471a8cf454cc72153a1c35c8f9691721cd547e4227c8711b43c7c47ce75138a5431c956b850e3657126d70e2c7658d74d896aa4952a221ccb969642c8734a9c51eb1)
(checkedBlock 7 7 11 0x25b4126f512a21ce87210e2950874d890a9de61cc27e86630c6cd65b1c9b8635388122c9ba6d9e14d23b5553bcd8e0af431ae33a6c6382bd551631a9c05763d0c536e2b48af3731853c6d370fa38b1eaa930c739975544c62f3352362ab1bb491731ea31d26e1cd8f2d49a3d96b1))
(checkedBlock 7 7 10 0xa726c399164db3c6b8e10939b98d4e23ea77992b4dc9bbcd36c10765393629de6c70e62b477a95260e6a1a945494a9363b2c3182c98e7a4f5316683184b77ac58e3bc9f24c6092a12a44904816698daab3)))
(br 75
(checkedBlock 7 8 11 0x5bcb7cdc38d9659cac31e8695c54ff09bb1dc6262a9131718a8a356b1c246a966ead6597f38427eae13a9fb7bbc709df3d0d52c5532b59c5c4dd4653831b551709f96bbd661c21de7b18dc61ec709de8b06ad7d373598de6a70955893e50d3d29cc62747d0f29ea55c24f52d77acd824245995a3bcad52c5d9723)
(checkedBlock 7 6 12 0x4a52d0d75196145a9c4853e4b62e22aa3161bcc85fe0c60af4345c544b5af1758b2c484ad15a7111713238a7c87a18878fa55c61624552ae30b1389415852aff6b82d31ba3887abd0c6bbfc6b91ba1c5d9646cff1469ed547fb5c6ac7d4ebb))))))))
(br 146
(br 125
(br 86
(br 132
(br 100
(checkedBlock 7 7 11 0x31c498e6ef2bc93b1b5f13ecf04d8fe38de6be2df5f51eeb31049d74ea18e8b2ba9f1c6873c8b0d34b0aba26cb3dd44ddbc4396f31a9ce628cba8a7b79cce34f9e4832110e4d8a731ce60e6479c66386516c7318d4f5f52ac44d90b3988f11e4f927499367f0fa8b1de1d51e732088f578e30a74a8cb3e9366315622c9f17e35aac9b23cce26c8f6387111e690e263539cebec1)
(br 60
(checkedBlock 6 8 9 0x9f21c5f93e5297b3118e1d5355597a5855d11fbab1d4b212aa14e63adea5ae829cc752d76ea911635be6e1235da39479aa4e08b2bcdc21ccac75288731c57d35aa863a9535aecc4dab1)
(br 50
(checkedBlock 6 6 11 0xb1de41363fd1d6290a635d126488a5608918489364997f439b66a411c563692ea2fc63a1ec270975488ab2958262579021c9ba4cdb35c0d756355)
(checkedBlock 7 6 11 0x24c27c38aaca524e4e2addec118e255c224ca560859b3cc70e63a83f8732bcdcc738aac57e2a6f588ab1c2c10e248a1c1c4890e257d3f36a45561ab6751d26bf1ed54baa16296420ab3f98e6d28e63c2c63c9d6214a5e9bc2297a2ad4a6d0a53f9a45e9f4485565a5791ccbcab30b16639bbcde75037a7cab3a9c58203a8db37588ab354e259c51ee6356cf9128f7544d65c32d))))
(br 133
(checkedBlock 7 7 12 0x52c7192d45dbc71946146a590b1c182a510e7914ac7908a324c21d5663a965a99d9c1627328d8e26c9322c23d26399c69f162c713a458a563a8e721c64984db8d4ac117ee10d55f8bd4f88b10e9b08b26cf215c6f51962a563cc65a99d1c4cd562bc564e6ab958790f2c112651b253e2acb1959b9ace7312d52a8d8f27)
(checkedBlock 8 8 13 0x1921826d49824cca18cf29b1fd4b371829fab20ea3c883210e23cbc45892a105593cb05920c720b24f12c4104de27cf2c152867ac44f926c1a38b11c6639ab590c110f21356da1d4d5acb24639e2588792ad82a5af8c74a4f10a5558792953e35c851829b498a509f3c83ca7d4b69588648c113e793254b5d90cde862cf4d192324c752d74b3981af8e3b1d046493d3c4b152da46085f98e916a85e9e4afac74115f21126c171d664f15)))
(br 94
(br 68
(checkedBlock 7 6 12 0x48496a715e4398e1c68751d7e2bd4ea9242484ae9c6c22acacabe3cece29c48aaec7410e33c95f218a863c8479d8613271472c62bec290c9dc70b18ea394528b4716315f6f9b98e166a5a3cb622085246c624e246c6ab39853bcd475987612ef17e1639baac55afc488bf5788f16193961574b1adf599b9595855da395cf2b30ab1269f26ef33ca9e12e1)
(br 74
(checkedBlock 7 6 13 0x6bc846bc545fa7a2beb1cf41667360d145ceb2306bee38a865146398f26490432accbf8496924230460b8e2b5938c9c45947518c9498b1c9dc624cab07b2aec64fb8daf0b1aea3a665a4a3d14a394a6b96713e49cdd5f2d888f313e2095e9306579a8e4facc192850a691b1aacb4a4e3cede4dcb3b18a72ce8e7384bbc4994593a8e29aac9e612e1)
(br 56
(checkedBlock 7 6 10 0x27ab0ab3270ab24d1e23c47a7cab9589327e50c6b3ca7c42d0358a0a8f71b5ca39c211e48d6448b8d0593acc828a3a14f23844e9c27979992243110fa2acac9e50b1595827e4b6ba14c902da4e428aa4e7971848561828baaa622d7384caa70936b838d036ba3ca390b40dae8b548af11649b5d3a40ce10a31e68e31eaa39c4522bf)
(checkedBlock 7 7 11 0xc11119698347162acac32711623c8b24d5e22cc708b185921268f3cd8454b8d3ed7093b4909b08a2d1c27caf097789bcb4aeac27970acc183692c8608f309b08c8a563ccca28a7364c25de11e45b24478f345995522146570a9c2a5161926baa51e324d749849bbc3daa4548e7aecc522bf))))
(br 90
(checkedBlock 8 8 12 0x5142cac94dcc485db4558b3679e62bce11c240936c14f89b64d3426cce4c485abc9b2c877a16af38c9b4fcb4559264d88720a931565793675ae93117e6ac443bd0b57a04626220a73d85398d0e9b98b24444c6a54e90b295311464d9e71196a2424c70b3d6624ca515ec91273714649842e5a8f1de31a1d4b47659115848adb48896d8acac679aa528ef0826364a254e42c4993f3718254a9c85c9dc61624788f28c8724e8e755f8a39d4294cec10c10e390c1409a2098cd5aea9b1153b25367d)
(br 106
(checkedBlock 7 7 11 0x1e49389b4394e5b45b4d23ca44f14aa74156918292d27482aad36c704ea6d562747d1944ec145293624c7b2be63848ca9553b044f8fa5290938451e129d294ae2951578acc538425572b4e884a544487318d0e78a75921ec5711649a9c348f215ce2444c94491542449a473f2b32736aad22bf)
(br 82
(checkedBlock 7 7 12 0x1470ca718e34db04489154468e0f6652adae24445ac59226c378c627cf61b5268f14765865539cc539aee360cf45589f9b8651e68e4dd47968af9de2764e57cf59228d8e8921228ea99690b578d73c85710e1e5aeb1329212c456ed21364e56132a048584e9527b32ac6ba25ab114e6b93721b6c158e22c932da630de3ca6d8218f5d127b4ada0ca57cc639039a3c9b4e96441aeac5927d)
(checkedBlock 7 8 11 0xab1566b86bcb4cab11560e3b4a44d758afc91902424e124420536d7378589b526163bcb84b19029b4fb04908c10635395671c869a49e7ac90d75883887d6bac5c64d814f092d2919e9c45599455a6d8213f49d564a68e9127e4d92649d56d75f9090d7b49f46b89b53b04127272be1ee4eb13ed85929d))))))
(br 107
(br 95
(br 86
(checkedBlock 7 6 10 0x18d0f1f127271561c32d1e255c9d662eca32ae4625a87242b1d0c478c923cde559415ed272771c5c22d922cc8b378c926ae34381fc9d648556631d32cd5270312d559163260629e8f12db7a1c96a4eab718af2aa969b44ea2d270deaa853a58af1fc8b2ce6d96d4d270b)
(br 74
(checkedBlock 6 6 11 0x908438f7319266d588934e8438c649ac65a11e6f1ec58cb4589b4599269d60c142ad5228e2a3c52724678d0e2e50d5385bb48583d90b3caadc22ac2167f4989d55ac686bd)
(checkedBlock 7 6 11 0x3c4438f745aac5993640c82c2d2648d0b08ba47695867f0555a74445c612c4549896b8c85a068b5488722c5992671abc4feea8a91521691c4488c9ebaab488b322c3dd0b45aac49e2e12e0604b96cc616934eaf485885a6c4098e935888b2069b16642c37c0d36b120610536ac616934e90b096c9c12cf303081a5ae331cdb0b58a4c45aa57a7d)))
(br 85
(br 86
(checkedBlock 7 8 10 0x506b22c685282911e67a21d471f2b21e5d7272b290a7232c4e9213cc7c459969311e45926bb7793d122cb7e8a0aec931229cb8e4f170f23388b378671bc32cbd49a1c909e6822c49888790a965a4b424d2a3cd064f0b)
(br 74
(checkedBlock 7 7 11 0x9320b3d0859365952cb44b496c5dde85878a14339ee78a4562ed0913a8e108b9e67b414c56152bf4529da47d179e90ba79179587b3f5c6455172872d1618bbb646bb22a3c8f11e3059689b4e8488cb17026caa22c79209bd270b76b2491833c853385896a22ef3867a1df110715996191c5c15c4e91633a1c2950e2f820a1ccf6149c2cca2cc8a95b8bc8e564443ca5b0b122fd0c9b0ada48943ac9c5c6bd)
(checkedBlock 7 6 11 0x3dcc91365d923588aca44b089baca1592ed21642e0a9d11742d264593a4149fc8cb3429332cc209c29348cca48c2664149c2e9e24647ac4f795812679909ef3728723032ac51f2d13a1597ed84acc850a48c15c6bd)))
(br 100
(br 86
(checkedBlock 7 7 10 0x51a4ef11465ed3693b8c908a322d8e0fe3ca95e2f3047d2d374988f49d460de93658215529f0751c4be4387913e7f9ba8dc7172be275160dee34dd2624c57cf22427963a7c6f0e3a7a96486be874d95f13e43b1c498afa1cf2e31629d51c0c24dc631cacb8c4991753153988c725ae358d544a8e33c87f2a68b11e27dc67920d04de40d5329eb7967a9a6c16260d855347a4e970b)
(checkedBlock 8 7 12 0x1627ea14208af79882a7dc621d4ebd04daa411e9b11e63a4e16b176882abc3bcfd49936f130440d0b3d91740c1945947c2d2640c4793937c2d36b14e9110f357bc44db043190b71845cc68f659030e39398cef0730b498a90b2794b42ca7536b1528930afb091179a3c24e0640d0bb0b1c4395224d4e1532d216794fb8d7a7d0853b526194329334567a670ff2d658857183d87b33a448aa5a529fd3638c7b26d3a32c4093a9b20aa7045cc6cb1270b4784dcf5c6a56084593af30f6e30934e90b71a7d7a95))
(br 120
(checkedBlock 7 6 10 0xed2c4459663cec24d8a91464726c7ec15c6a51e613e28d4ae38bab418c7690537a556256b2c25a585dab14a848cfe37c5c8ba1c935691f45c96c8caea4612a24cca7f21c910a0dd491d7686798bab54abb)
(checkedBlock 8 7 13 0x1029f2742592638ac46087b18c3d8c761409c62c47084b18d6224c2c4e1ae9fa4b127ae9fa63b0b1cfaa50636095d9095d18210b3294f7196d2691da43d927412c852b8c52b04859fa41137498578d629a4e167db08f30f64facc48606129a5da52185a4c498bad6642e308727cfa29c9faca460a6939f5276138af42053e3053a42c85b8cb326c36840a6c6d1664da7582955881c28f9eb045789d162e3639f54a2ec52a4cb30f32cce2fd1617989d59cf438b8d7a6f)))))
(br 101
(br 86
(br 85
(checkedBlock 7 7 12 0x21d83152a607964943b48a9deeab4f1621c2b367cde367b80fe3ca6e6e43b24a598363cbcab387b18bf566f616248b1eeb558fc242c58e16752cb458d33b3d550e3dd9e27ca0a5ac751c2c7e8a0a149890e791faa30ef43b049ba96b491b19c79a0a454b17)
(checkedBlock 7 7 11 0x85a1c8ba4c1cc910911ccde8b236718792aa659aa4687588368fa32c248d91b8bb8526bf09314a8b8b8cf24e121262bdfb173989b12648d374f90f0942c3049f28d4b17718b7d0d1f57d4709327d6267cdc24caf859591276977969a1c5e36c90fd26e2af1))
(br 74
(br 100
(checkedBlock 6 6 10 0x45c90c148489b3be674d1e28491552cf43bdd651c8dcdd3609bc6cce2acb2411165490b39ac41f479318ce5e5692cb054b2d1d6ed)
(checkedBlock 8 7 12 0x29c59e5a675da9438cc609b96c6cce2369b4f5829f16618259dfb395288bd4c585fa610f71fb7322f679c99d622c447b053e6f19e0e1828b0c7dfa6f58bc476843a12bb039abd76ed58afc2bc917e833a6c708e33853e8522e9593e2c24ac82fd3a8b2af1e27ea45620a93f682af1175799c1fa1665a7357cac3dd0b76833d64650df417ea454aab0c645d0b3790b45d562bd9e0c6812a66f33c3190b3799e55d341deaf409471262ce59104de9b58cb4ce2c458cb576b5))
(br 62
(br 90
(checkedBlock 7 5 11 0x10b146a910b47a3a10e20b0b3799c438de319d40bd98e6e2cbdd271d4dac42a51e3bd0b49843c7c4dd4731c6d0b4db245182c68a634792d56449a3a95da4478634392711778f714e930ce2c5ee6f1ee0ce638da1d360ae8f21c9c8e3304abd4d9224305b691759cc12cea330eab989646cf53969be16a5)
(checkedBlock 7 6 11 0x3c427cde5a56178ac4b0b243f4475ee9b0438c69b33afd6222e42d36b10638b87385abd92ed18e7196d15efd0f742e7321166e10a626c9a0a9338c4ca26c7515e9f0a6672086d38c38e5a3ca8cb2b13795d444778c610e9b3f516584fd3c861262b48fdb08e50a19ce322e31a3d52b130592a5))
(checkedBlock 7 8 12 0x11755bb478956a925a7e8bb9084fcddc22a43f6ce0c687243178faec5493770accde0c67311737b8c3791eaf6482aabca9102a325a2ccf27bcac1eeef76818c6f9b9e43c9ef417ea443bc879683cc5dfac922e7ba0b1d55a94578445367555877abc444ea21d929b0671be422ed0e26c8f11e8788a965a4c4778b3aad451e226d4b57d575d7bc463ab5))))
(br 113
(br 95
(br 86
(checkedBlock 7 7 9 0x18c4899224e915e9bc224fe49d1e455091093fc8c8b9ee939bd22ab078c9cfa49cde24f0b5783ea9c819df373dc31c9e129321655e6a8f90b578ef2066324664b1c8fcf6122ec630eb319f48585563a2e3acc68f1635a56578d0ca0c7e4e87)
(checkedBlock 7 6 11 0x1cc31a1d765a522b108784b241c5228e9791036123e8bbc5929d2164992ab5021e5a950ab36a441569136a761215649a744392624d227d0ab21c93388bb31a555ed50b34a93a28c8724e6f3a8876491f1270b22285cad5e24c4988f24e934e9c42bb2788a263a0ff1f1de6f0ef20aa93d81e55577ac5263bcde7d1561bdde24e37aacfe07a2ea1cab23e7b54a2424f595a48fd74f25744febac9989c522bd))
(br 100
(br 83
(checkedBlock 7 7 12 0x9d22221d5a9b13d4a8731ec634e8319e423c794f926730ca3f8e2485313ca1d5b0917a2baba93b1197a0a244c11e460af52a10ec11827f0872c686989e55aa516a25f314e83ca6d5a1e44c4f682a254b1d043c6d363d846d3677a4e9320641636872d8549ee4699846d262d5034fac481cbc40d37058e82c54a849cc20b1b39a7c871270b13055b3d8491b8298c4e91b8289d849eebe7d)
(br 77
(checkedBlock 5 7 7 0x27c8da1c40d564f8cf3708720a7d5283e90a57cf29f1092bf1b29f032da1d5ac7)
(br 71
(checkedBlock 7 7 10 0xbd21c43a2e9f13e2a50e950931bc8aa1287938870875e92d21d53732166f8ba8c5e88756885a8d4a2bebd06f60ab431885ac4a35685b2c4faa5ac8549f458a960ac708aa13590ad84cf64e2f42d495968c13c55aeb182254891665aa5105ae927b4c762eab)
(checkedBlock 8 7 13 0x21c31cf63181fcba6343aec1ec6352831c8745c8e77af44148ea55da7c24e475296aa30a35290514628e3eeb0fe51a962e4864e0f2bd1de93a750eab15f938a58b9174f89ea4f1f22e6b4386f13e37c5d4605ea44a537c5c8b8b0ab31f9399c17e062962e2c2b1c7e4e8755a543e88735833a7c27cf27f0f23fa941fe060fea58b8f114b1f93a1d561e49ba2e11d3eeb13e12d58c2cde45c938a19e62ef13fa9481a12424f21e27f52a1d46ad))))
(br 85
(br 94
(checkedBlock 8 6 11 0x428f220a85539230e2935692d1e453a2f05448891e5111762ee7271127379a52a2a488c2c56c5d2711291c7d0eeb1624760a1851f21655622594a90520a7bd045da3f211768f91eaaa3b1144abc7b917ac87b8aa964f2951ee898888acdcf72b3179191549d392b223ef7448ef4a9be822167ea548982a44216873c847bdc4b5de3fa1d823dc2f88b904de15cb279488a91e447cf2911175d9848b923051414891d88bdd1212d2c9e45d8871bc792c9843dc792ca452aa5)
(checkedBlock 7 7 11 0x2744266e938505370322b233c89b9093724691588246471f23dee2952324e5290b45e5a45e466d43ab41052b50f23ab88fa9511212226232d93823d6a8908f75a541bd2296a46ad0ef488fe4387f21d124aa962ebb))
(br 90
(checkedBlock 7 7 11 0x8f24c9b11d4dac40b26353a943d91e4f89f4d9050df1752aec5389306110459319e55e24c41526a70b222e7f5d85d98c7b3dd0553a942949385abd12294478dea31521de59499e6a71e67788f24e16af22e9090b58a7cfabd)
(checkedBlock 7 7 10 0x15d474fab108712c631fa6f58a944a8a72828922e6f52aec2968290857561a3abc44a9616112584e2af294a0a45fa2bcb32c31f37af45884da7d5a0f35989696d524dc148ba5e8922e28c9b97ab54a10eb111748ab41bc3fc5d2246c54e871f45d0e4bc2d93e37c5c8b8fd8f90523a1d12444870b7174aa9576f1)))))
(br 95
(checkedBlock 7 8 12 0x21d922bca715a4254e735ebac4a96a2455abb1366a86f1cd7a116531166311d9185739a453a2744e8c922291c7496cad7a7344884a9d0b0a9c6ce629cf791cc421e1684d0d2a22c84a448b95749e134356aacaaa2e2d457af4ad2622bd922d4ad5dcb484945a38b12f58f5585a4c9189307b127373ca442b926ad848af09357ab51d126912ee2eb3)
(br 85
(br 86
(checkedBlock 6 7 9 0x1621e52263837ac4f76087bb8443b065a46d1f64c243c54148d2224c49a3c91c7c49acdd61fcbb07f3c8795da448f8f212a475dbc44387921ce67bb054b170de3f8e6638a531ca0d9d0f0b)
(checkedBlock 8 7 11 0x2f43549d10ebd88c8c769aa3ad1d0f2914e8e10f258c74915eacc76887648969db0b63a6c25a64c2d8e46c3b54a5a8939e4f75ea37411ef23538639ac1372ba457a8e9e5668908b94d5e11139abc8b8f78596656084d8ce71106b57c8d3e11b9bd5418d5e48def410892b89b95cf7319551c4e62bcf71ee4ad639b95ca679488b3a862824465b79213432bc9c1cec624d1e1acb7ace5357c5d7649c91a9c8fa46871230942c2448b318e650cbe1e43ca94a62374316a934792d78c5d9295))
(checkedBlock 7 10 11 0x29422e935691112a1666f56c5d4abb13729d264d84abcc2f52a9f12a4985ea568e8e94711d9ba4d120974756c5d6627c9b14a49a2427d2a3851e4dc2c2956613e52ace97175dad404343a2c3a8fa1d4789f43ea3d0e93578872127b0ad84d7c88c8d4e112bd29476878a168ba7dd623c7329e122be7352a557614a4aa9c9311157e8e53a6ef312db994b63c2d36c9)))))))
(br 152
(br 74
(br 125
(br 150
(checkedBlock 7 6 9 0xb284fb9ede9ba8f431fe6bc2c9b85994a2cdaa9ba38bf35c6597f478584fad45be6e27c932c6b3a3af5df1104cd576f17a22d5622dfe936b8bd0bf49966cd196ff0975997ed5a38ef19e9b3cc56b0b4313e4cace6f0f)
(checkedBlock 7 7 11 0xc914e558ef598935f8ab0fea764c3c4997a14f116492118fb1c7cbaa9aafa870f5582955a126534c638a9d9309446a60e2b68efba8bad54c9a8c3dab3d21e424b1a8f0f5f93f17e4f54f0f425923251f2969fc44879478488713f3d97538a1ea764b54a8864c85364250f1932156cdd9b35))
(br 107
(br 126
(checkedBlock 6 5 9 0xf35e94155c44498f15996d5d5762ec4eacd7a24c4f686bb26618c67112489bc799eb2c18c958b19167a672562c6babc67a6f65acd570f)
(checkedBlock 7 7 11 0x166972ac2eaab77c5c5d89d599652df752deef55c3c17e93a98937f805d9c6ea619ca4caaaa71155c2c9b8a521688af52e444889c57e1e687a2e8f1363d9469d6495f4b53525b17166196a198c338de1e67ab3b7c3c0ce378571bcf2a9cb5270b55b34166ef9697e27296bbd562a323324f10ab77cb62e26cb38b3cb6feab13a15a6fa992d2757e45c88911b3a2f2d55a4e16ed))
(br 119
(br 158
(checkedBlock 7 6 9 0x1765eb24bf23eab0bf141b1aae122ac7bc8e9617655d5cbc8b32aeeab7c8e5b112664ce461665d8c92ed576f0cb2ad920e6ab5dd4e5b1717a2f5663f5562f5e22fc64a46ab0931ed9a27c96aacf175acdab0f)
(br 136
(checkedBlock 6 6 9 0x157351392ed6a4e45fc26aaed0b35e8b332d2e43d2b48d56fd11b5d8b525d662da2f6eaa5a947baeb09558bb1264393eb516764aad3642442d6fa9a6d7f2d)
(checkedBlock 7 5 13 0x216969e224d7e91d1c55a363ccab87a9c878bb06f52aac49afe5b1715624d7e0d55f8995ab366a21684afc4d976b51ee8b8a6d055584aadda296136b332c95996abb18ab1665dbc6eb0f7e89923651e2e133373561eb3085a2ea578aec4d94a0631a4879e52e59d0e535e976ab09321e8dacd7a6a8731270f2ed56bf9698432455d56122fca7aae36504598c9559762ec39aae565fcb62f53)))
(checkedBlock 6 8 8 0xc6bf08dc3cf2a52464ce82aaa1e4dd5523615d37b1c3e6aab16355859ec7558591b9abb4678a53c93743c878579bd555633c87aade2fd))))
(br 86
(br 125
(checkedBlock 7 7 13 0x15121f6514387a12a50c9849370cd70a9c51ce250d755454f3d87b545d61207353aac932feba86322d4e878793f26f030116631aa8724cdaa7648f3091564990e2c67324d4e1923cdb447d56cb063163389cd56a76397f0e76b167639bc3d9b3526e659aa53456eeb3f858d716639b1c2adfe26cbf9ff55638cd2fc6690ec76a9c46b9fe2ad8ecb0a19ccb36696b2d76590cde1f2d)
(br 107
(checkedBlock 8 8 12 0x5fc45c3c2ac9387c7485a1e1263c67b0f8e9171930f21e38d9232de31dbaa14126bf15171b263a3f52d85858aec8b18c589bc66a46ab24c788cb3f5563f5ff3d87d548b87910a50cf2ab8790b768599770f1c6c922ef10931573d87a6e3a26e70c5c5d88b658ff9ec3c3fcabbf8cba9c2e5a12d85aacf1031aacf22ec16631aacf2cb9ec3dfaa510b559035f8558ab65951bfcf61e48491a6e1c69f1c6938ec0c4d818d628555916498cb9ec3d9335)
(checkedBlock 8 6 12 0xa0d4ca318c1669714aa32b88dd053743ce61da99789bc599925ab3c1470b76a6a3c5fa870911e54a2ab0b7696b1c36317f5145e3a246a53c4b1826e1f593ad55fa46c07933a4497598cf4f6c70f9aaac8da2e325621faf19787129c8bb2dee4d485a2f2d22f1d5f8ff2428bb243dd213f8c943cd44de3efd13f858ab12e478bb43b5485a962f2d25e2962f1da990b26f1713734cd478852bc63efd02f68f754fe1614b5129a32c5a94b5bbac2e2f2d25e5389bd0e2f1d5184757f03424a8aeaa095196c5e7ae3)))
(br 62
(br 119
(br 90
(checkedBlock 6 6 11 0x29c599c69f26cc91212fe1e930b35e86593626d7f0f499176493e236cd9c852b2cbf1263250e4fa6e232d08da4d9646d7e0e34b92d49b2cbf8b8b326c979ee5fa4e231d)
(checkedBlock 7 6 13 0xcd13d87af4bf10f5997e5ecb45f94e768bf27ca75eb245885fac5da09b2fceaa913eb318e8d9f61e46587ac59a12e38d3246d26bf13238d1b8888dc3d0aa725a4dd2d879118dacd7b5512e13787bf4f22cb1d16d25a096b3126cb26cf35987bf58e2ba653c52d0fb5390f4b566795e832e231d64a940fb66c3d4e2aa13acd87a5c9ebc56643c87acd7ed5))
(checkedBlock 7 8 13 0xb10eacd166ed09b98f0f3c992a52baaa94b4e6da2fd17a8ad443eaa42c264b1639670f1622fc5fb1d335518e38966bd2943fd37878cb88ad65a4250f10f38afc09370b3449afe1e0bf326a30f9ea9daafb10b15311aa854c454a45c65c2c12647b2d63395a8c90e2bf4dca71e22c592a526e53936b58e85892d3c54ac77e8c913685ad464afdaae3))
(br 90
(checkedBlock 8 7 13 0x2ab0b22243eda3c6a31d2161564dc3c65c2e5afb0a37f828ceb272a5a8c5c2ce9b295970b9691726e3ae312651d362cc95b2c264936591b59b34ae91b52e169b76887132bf1965984e6a71743ca9c6d26cd1f6878de1bc730de87a2263478935d8889e423d92f721d560ce37c3c66c5d66a50e3b3a8e29b378787baac9321e32a1e229b9689929432c52b8cb693252ace2e6f0bf8b9119b91b334bf87a4c4da2e4449b7baae3aef)
(br 106
(checkedBlock 7 7 12 0xc710f669c496cdc111a394331e1f2d38afc17ee1878a1955326a30f9ea9c43a2e2ad7a46c1350e42d1755cb5922757ee3049c3d2e26c4ba1e930498f70f66accab6392d21e45c3189649c3c45d9b2d59a5c4b50eab5e896bdc76a5a4e8da876490f21eb306d4b61eab25a25ac98da6d7eef)
(br 82
(br 101
(checkedBlock 6 7 9 0x43d532d13d879da1bdfa7911771b249ea367b90b28eaa28e5a2da42eab113c854cb4f728e3a3dc399472d25625b116b93d879e5faab)
(br 119
(checkedBlock 7 7 13 0x1942cd7a2eacd63cb48e837dd4fd5dbc48890f7e831dfa46c378853184f11c413db1eeb0f6681aec7baa7a9326e8da7ab325afb5e84f61f1d5d9e442dae565fa5be3a1e4fd5d9233f52d23a2cce314e5a52dfa14c859e9e57aab21e2ec38cf311968bb27aab10f5d8f755c463ac9)
(checkedBlock 7 7 13 0x63a6e3854ecd0f73c445d464be22c98e88f8a75daadfae321e216ab76859b365a0fd0fd4465aa94381943d29bf4f2bd1160c67921d5647455bf546c710b88a3a4b5fa788ff31d1d26678bf61ebb2f88796d88cb45592d88c7455bf66e43ced0c731956445931d2822ea18d667987bf54ed7)))
(br 66
(checkedBlock 7 7 11 0x42daec91562ad9623e87aadaefd09d33e1e7db34324fd718c91fa791fa0ab43d4f758e9942a54f3d1fa4766e1562ad6737878fd0ab24dfa7953d55ae4bc4e8fb5387910f8e99566cd0559e61e84cf5debd)
(checkedBlock 7 9 11 0x35c49992bf0fb49acc878e142d11968a929c53afc7ea1dc61c50f1c242dfa10b45afc43c87499e4e2ab19a08b319c57ea91113f4f6318fd43849c3d9aa76baf46b8d7126cb10b2175551afc33cca21ed73eeaab366823dde1c55635cbf54cb470a22858a93f5c623a859c4fd25a4b5527ec44126c7548a9049afe5a713f5570f6bd557a75))))))))
(br 158
(br 74
(br 113
(br 138
(br 96
(checkedBlock 6 7 9 0x4110e9b0de24c6f3990f090b3163ac9e64e29d9212657e46af46af4439ae0f6d721d7645c47d17acabf234b843d0c438df17097468bb3f974790f23991f4d9659229c6ba6ca1c9df6a5)
(checkedBlock 7 7 10 0x234f110938922ab24608d43c8d56bb08738922bf15a488ab07e9ed56915da942bde22bce2166221e4244fe2b4f252d0448d0ef1a183cc845289198c6f48d0491831abc91bcae20e22fe6f3cab6b2f193af43c84d9062208526d5621d76692b279788539fc9b1e44da4f094896749c4b8f3594442ad7a2acf291424e2c9))
(br 130
(checkedBlock 6 7 9 0x161283331ae0bf6b992f7558bf2ec2adeec90ab7bb5d0f5125a7e87eda5e228eaf2f6f7b089bd84bdd54b0b5ea323145a19230fe43a94c935ea317)
(checkedBlock 8 8 12 0xbb60bbd510af1760c27d57ac42ecafa8851de44fd44fa59468af2ce58caad155e0f2ab52965df1126e504ad83e9e6c3230bb2ac82c90bb2ad1e295662aca549cb32d8b8539ec7da440b2af245560922cabc9f46af448afc8f97e2ac79236463fd1796aec5293757d992aaa88ebb0c8e8a5d64214aef26e5a4b5230ab4b8bb438ab21c7b18d4f5f99b2622d512e4ad569192312284aae3e2945891f35d1af11fe91aad76fd)))
(br 125
(br 138
(br 147
(checkedBlock 7 7 12 0x3c6d207956bc6b34314624cc91cd5658c49abc09364d14e6c15383ca12ad163b895b9ba8a2bde2bd28ac14f8a082c8e279b8a8a049de4aa38a7c5e4de7378af4b1a8ac159dac4f84fdad66498b8af453b25ff4d)
(checkedBlock 7 7 12 0x26f4d51c649829f19e1e52640d567f9e34f18251cc90b167982ad46890dbcff2df37a68c909ac1529cc644ce3fd374cd6f0895e86764a9ca2afd1a1673709fb88c1a2a9c4dec72bb58649826716278982162ff3c5ae19a52a46ab0c63264291bfd4e246ab5fa36eb5f049b34bf07353a6ec9bc86486bb2dff75909e3351ae35e421265d64387a9a8a179b78c9bad05fe163acab5e343))
(br 130
(checkedBlock 5 6 7 0xb1acc51d450a8a9d3f27a1c8cac9632c7278496b2d763326a31f)
(br 106
(checkedBlock 6 6 9 0x2ccbfb4975a895114ac196c3c99a960a348d2c60cceea57d2fa289f244f10b318c649ce1ea716737a88a528e5296433e6ea38c14fa6e5b11)
(br 102
(checkedBlock 8 6 11 0x4dcd7055dd68290c3c939276487f8e6ab959853fe82156ad0b379851a947f8ca932ad5b27708ff43cf315653b2643091929688d8f89d12da7aac908a59693751e8a734d8a29214cd5619c53aad4a9b10e3fcc648533559e648c91aad792c8bf1e6af256ab091aacb22466364a9ce28daf8bd1562ad4e33c39aae6f2b04d9cd4ec90bd208d22f491aacb2d7a885ce575126e7f90f35d568d073559519bb266b11)
(checkedBlock 5 8 9 0x60c9ca887fa4e861ff4735ca3bbeeb0f1ae14a16649a7d5f3709b9e44f9ccb199d674735ddf11)))))
(br 119
(br 135
(checkedBlock 7 6 10 0xbd3c992f317aeb24217ab38b82bb2daeab12b09359cb5d612d8ba4d764ac6b8b335e232d55d4c2424465a93659e62ac6b8ce9359cdc458c175853a9447e224851f23d92eb5581e53e499213db3449824241319e53e4b556eb59b5409723d9259badaa2c71f2edfaf1)
(checkedBlock 8 7 12 0x2ad3719619219361b1cdd571f17e2ce6e55c9c3065a648bd02ddbe469f2fd663243065a8f2422368a3065b37658bf5d9372565d99361177410e66b992918c96ac847e8a56a95790cb557172563f4a51e2af1ee58e3eab658ab5d8a70c952b2c4fa2ebb15596a3e4dd1fb1aace626e2fc5d9aeab96c5d26057b19aeab2822ae962fc6baae5b17598c9798aaaac246ead50cb2ce8ef11562cdab21014b7964aac52acdaa296df2d28e27ca559d164711))
(br 107
(br 143
(checkedBlock 7 6 10 0xa731b2ca30deb33cc0b337bce0a9d16620a991664550f31ac59621d7632c454ad79a6c31a8d92f10b0d8e462fccb5195326a7e8bd246cda8c44aa96fac9711e359b1c548a865d8d53879bcc61fa7b15c5344d8897edd61e6f5992152d43266a5bf490a0a20acb7ed462eab)
(checkedBlock 7 7 10 0x2ecabbaa461166f2eaab59c5c7f89f9b864b3642166ab7e87f956bb0feb348c3c6aef396c446597626c4e9e2b3378a71febb40c78accf64dc659665dbc457d63658a9abf2d07bb98baa96bf515dbfcc660c296a6bb0be338f663cde18d4eb3163c3863afc8d570f09f818a55992355959156b3287233cde315))
(checkedBlock 6 8 11 0x14b4548ab245855164c150f057a355a23d92051a3473568a364c5cde43d9f371fa43cc9828e12be2af10ad14ac9a995119311416c648cb0a8246ab4a1aa2c98b8b1cde1eab)))))
(br 86
(br 119
(br 135
(br 120
(checkedBlock 5 5 8 0x559ae908216d293aa8eb1265ecaae0dd74706f5588549b5eeb1d1d6d5)
(checkedBlock 8 6 11 0xab474aaa3b372ca24642526850ca2b85719526a5b4849d5c9195749b5eeb290b321ea69b8aac2491cd450ed248d0ea55597594b0421293bd929bf929ba8bac2464b350a4dc659765986549ca41cc632ea533caac4795623c91aacb2c1528baa45ab410c98e8d79a8298c60e7752c9e42868b2b8438ae792995f624c6415289924ca52f279935156a559d5e6e62455cc152db460a5b6523a6b84b556328bb32cb33c9054b75948eb1753caac66acdab21))
(checkedBlock 7 7 11 0xfb0ab8eb24ab871b24b5af6586c6ab8fd54b48499562ad67373ee4e2f3373ee4335049b2cf31e68f38d9224c938398ca939bb35f649c59cdcbaac249d22790738fbdc93a1d56a506332d924251d5584f916cb07324ce365a5c498e61cd9671b24a084b8f239b2cbb90847cb582ab528e325a5facc90aadab17))
(br 125
(br 138
(br 161
(checkedBlock 6 6 8 0x8b08b6ba4eab0e3909829f0ffb38ff3c68e27e4e711aeb384596f1178731b5de2163670b14f91631b5dfecb12349d822e6b3ac727a08cd08b304b2a538e42a7)
(checkedBlock 7 6 13 0x57563147b4d340b2319e5620f264d36421944f9e582a72ce306de53d47ba8b1d1d4fb59c44dc71a9ec616737908b8a8e3fdce7128219d4a6a848dc54114b2146a9eeb5f03fd3752e26ba1c67f9e43c992a5bacd4b395b13e4994f6717153d8e9a1469f1e2b31260f2388498fe3b64a7d462c66f29a224911e4c63895c3993e7f24d67371e6559260e6793053e31a9ed727))
(checkedBlock 6 6 8 0x26b3714a18d4128721669271563c56737122a713515659c9ea2716ac3c8f8b11c31faa8e10d2448791b5621b43fcde8970b354a49c9bc866b09))
(br 113
(br 138
(br 56
(checkedBlock 6 5 10 0x4b48d3242365a17bbfc9e47590ff9b83fecf750c94ba6f6baf9fa0bf16723acdfe4f711fe306d62875d91c845d63a47eda49c46abed217af30ab0c687c3c7c6483790f7f5ec9eb2f1)
(checkedBlock 8 6 12 0x1e42355e234bd3cc8c46afc438318875d97a69469593c857853dd4af31a34658234f2a724e2a8a1c8cf2bd2caac24cb21351a1664ebf48d04a08348b28d578ae8ab326db3708daec8cf32112e1e5ae4de463245586343b2d378f82bd22536e2bcab2bd1593cb264ef11235580f2910f2a555af4fe4d826cf2a5035cdd0a287233caac13679539438bb24c62ec43aac50ebaaa9755ad6dababe4dccbbc98d1ac1))
(checkedBlock 5 7 8 0x3566e8ec0c6595124e5d6a2aab24609799aaab378ec244b54a25d374b5ab17))
(br 107
(checkedBlock 8 7 12 0x2469bc0c116cb2ecb32ae5b1717654c242b1a9d9654c3cd7d76ff3182f4feb332c5995b91aecde48c1bdfa4dd6c48cbe31aec91921121529e4c6a755c3c40c25d62b33793e2c49148d5627c9188523479acaac4dbcde3151e21e2bb4394f0871bca689242cb48c2148937acc091b1b2c3ca24de6355851cdc7eaae2e1636598cb30f2a092358e6eab16db8ab20f3b696b50d9663649590ce378f2cb55bc62b1f)
(checkedBlock 6 7 10 0x18eeb0f0b3398919464f0e651c5c4baccde0fd51a2b1731cdc21e2af112b8797558e2a14afd8b8504e71703fa147166878c54f297598b1cdc919235062a2823f6a29152c5cc6ab)))))
(br 119
(checkedBlock 8 7 12 0x2ec2451d55b242753ecd06bc76221cc3ca82b32ae12bd26e91921648cd17ae1968b0af6123b4659768d274c923a91a5abd88d146585397644488cdd66798790f09baccf3112421e6af2eab0ace12cd7d91d0af39c84539760fb49a3c9ba467d9cd5f11648794443dc7988a441ae59c3d17a085d9931f07931b5cb388bf42eb415861225a870d7969e622bd035eeb0f516223dcbb06142b26431d55a945c56619a52ace1e0fe3c87314e63afa94bd2fc87a5a52ace22d5)
(br 125
(checkedBlock 8 7 11 0x2ac88cdc18e22a732c23ee152848a757e23e18e4f5164c144e96649c93a9d7ed508d49e2a47d450a329d924cc5453b557e29c9394ed52428aa1e6aa4c196420ae3ccdf370911e4c6a793849ec30970a9566cd127559274989f152936b85c448c150f38c9d664851106b31aac829c227e4e9320a24c9f3c905488b8c542bec30538852c25c2b39b835ccd24288c24c68d2128a94590d0c908931cceb6a884c7e0b510f3578f3a88354abb1c54b0c26823fc57c554590c9c84b854ebd)
(br 107
(checkedBlock 7 7 11 0x10f0c97e92d5ec44598f14f8fd558fd648599573707b87956a75ea145d87b26eb3079a8aee1e2bccb26ef36490f3dc2ec26e1ea7298a75985d97c43d177eb2c7ea9cc67955a946494a5e966242889c2bd1173ca955678c544d94612e3860a995981c26f1ed67054e8bb26457b25e23248d20a9d22282888cde2a18ca742af48890a7e83798d7604929aa4124853798d7a0deb309e7b8573c9466365a95571f)
(checkedBlock 6 8 8 0x2bcab10e53956631510e146aae0aa90bf4cb3464a1e10f599be6e1ec6f1cc791053dcdea91639b8793262e7b98d56a5))))))
(br 170
(br 125
(br 138
(br 133
(checkedBlock 6 7 9 0x1413c478a6617539d9ea63c53e4cca3a8d8ecb1fe5286f2ce8709722cb39ce5aff588ac94b2d78a54638b1aeaff31e7212eb3bfe5231c7fa5259e660e7870e64cd2767a9dd6e231d67565e271)
(checkedBlock 7 7 12 0x8d14a64bc419d1a1054ac11372c6398733cb3cc13e9265c460a549b841609c65ab12d6606725b4a5ba8a718e53ccd9a4ceb230ab1dac60ab3391820b2b10a53fc63c8cb2915381cb052a2445f8bf48ca4e37546d7c0c7529feb19687f38c91b1c91a52a7af865a94930fe26dc640d261fc94a4d16d70ff48ce2c7a782c8e2ff25af10b1b48c12c6eb29a380da24cab45da562a0b366f43))
(checkedBlock 7 8 11 0x2a22fe1248d512fd220991267184afdc215ccf27235d370e61c4c6a7b1aaca8c8c1cd8e162488e36387c7d9b35147a186ad1dc22c456d16e15b44989331dfe61e5f67859371564d50e49afc4d8bd24cfa52b040cb39bfe8e2ac5fcc6936b8cb1667f9c58e334a5213794d5519bac426c9313655927371de31a5d9a2ac6ba8e1c4a39ccae935fb861f2d))
(br 119
(br 135
(checkedBlock 8 7 14 0x35c3185898d5637b1c489e26687f1cc3f8e69102bcd522935f89f11b2ba4c244ca1af231229336aac2528eace6e6f588ab30427cab9a98351e3ab13cda423d76162bb3789b4387f1cd5f0d70fee10fe3ca441e522ed294c62fce65712d4a9626f0e6875593749d4c949355044d956c1438e125ac14a8870593f90e39aac708712ba4d7e4a448cde26d0e558bb32c91aacc646d27351e61967f35d2648c2a8e29355c75628d)
(checkedBlock 6 8 10 0x9baad621cc71a457e2fcaf90eab0e223a8d58849aad2227cabc1cde361417686f8eaae3f092520bf66d848d97eb19a95718e95bc65b0b))
(br 143
(checkedBlock 8 7 11 0xb3038b1d535da1c6388710ea378c5463c2c23b75a985318d1a21c9c9b61618e8d8aaac5e98e7e8f18a82c557090bf55c566e3f460cd42ac87a19fa2668746c552ae317518e8742e1238c638952455643bc5fa0e39c8c78dc2c11a55d8eb2236b1aad9b0f9a83799a2c51aab166cf0c9678b1a973731d57098e860962789f438d649b95d19f87306c78cfc3dd45670e3c71f63559532ba28c1654a8dbab1d0f4315631cacaad6278bf62acb)
(checkedBlock 7 7 11 0x42c14c8f5d9160f246b2cbb318b332c4d52d58aecde4a45897e1226766cd47088d58cb5570f143588f37890317e1e66358ca448d62ab46c547e8bfaba161925fa9c5fc0e3a0debf0849fc6f5faacc1216f10735f86598c37a55828d8a858bf49aa5b1b18248d62126bf8dc7452926122a37f8931260ab48d7e468d5f8f112260a36930c9a084da3582ff97c566ee3))))
(checkedBlock 6 7 10 0x47c4ad4b77c84908cb283091e2a0c2e3e24635491a951b2111fa0a42a6c25deed07bacb2b0c914bb69174abc54b1f9c8ef42cbac7e52fd2469591b9b93724f0b7d833458cf2c739c2e3f35)))))))
(br 128
(br 86
(br 142
(br 150
(br 149
(checkedBlock 7 7 11 0x1962647959c6c7bb8c52d66e71662fdc68f86b11b3cb34f74dadc7b8b39b8bb26cb38db3c2eebe32dee51d4d2eb533dd369a898db4a999f6509b18d4a49d3e136836789732e8771a5bfc529374f93546d9e29453435d966eb766bccb68a52a76da88b5296e2294ff1df3709b2291a136653cade425f88b0791a56ef3127a1bfd9a3843ca6ca526a52a34a6a9e4d465966a5a99cdeeab)
(br 141
(checkedBlock 7 7 10 0x1265bd449797f69126798f30d69b4c92f24ccf6497e55de4b882ce97710f3a7a8e2fec779b2859992f71474988f2cd56bfb4cdca88f72fea654e969b8cf17e9317eb72ac54d3655bfe9f3119e31dfe26c4f926b50c645aad9a15f5bdb64343)
(checkedBlock 8 6 12 0x1fee316e7f9561ce5b98ebb32c27cc77faae660cd55a97271c72f79d3c4d85ba6dfe3dcff5596952c3b95347a9654d4b4d9799abfdd65354b12f08b55b369e26ac7a59947596b26b4b359675779cdc39c4bb1eda38cc7a882aeca2ae96eb14a296fa296e29789f24c498feab66bce4e1469b2ac558ab0ee2acc6a347847aac39cc63ba8e969a8cf4bc67a8d36eb32dff431ce28d560f7a9aad961475d16350cee58cb8d2cc6cf13752d4331943738b3b5aadd629a3debb370cd59aade71f)))
(br 155
(br 141
(checkedBlock 6 7 9 0x2ad2117e17e8dbc8ab16e4557e8d08d8ab27023dc92a2ac908f4991559afed34d1663d4245676911e2456614aa7a19e435a868d55855a94679c655cad92286a71662351e1e68f136b33cda56b59)
(br 117
(checkedBlock 7 7 11 0x14a4993546b045648fa9450ecaff6088aacd9aab0ff06b1268f9faa5464d44785198e4f593c92f0cf4695649d658225caca3cb7079a3e7e93136ab66ad4116a3259633193215392c9c165c09e5668fcd5565bafc035da67aff06b4293d4dadcc62dcff051bfcb731c569a26c359353ba3426ea64868647c8f22b435198c54d1e936788f47ca987931917150cda191631bfd56c9)
(checkedBlock 7 8 10 0x4c89aad53e678a54d556f71173fd9212131b24f74d8bf3265616f1727a4ce9aff0f7a9cc40f3538a95393acc26e434355b8c1665bda6564d8c726a244529e64eb3a589b0d68d091939599a86d529e45b8489ac5b859d2cfe7993b1c3c8ea116b73289113649cfe7952b35564844fdee0a26d1e4655586523cb3a5d744acb7668ab0e64d8831ae4e9f256cf3c89b60d656af3)))
(br 115
(checkedBlock 7 8 10 0x5994f459370305bcf606326863263eeb13550d4b8f8359355fcfc53d0e0650d1f99829687032969e8a3122529e687271ee28c4894a79a183c98e3f33beaac5b8795594a029697273cd0de652d4f14655d0ca7a6e06c70c1a193d52ca5aee56ff)
(br 165
(br 100
(checkedBlock 7 5 9 0xcb256658c74da7c9312b4f8a34ac9591b98a86cb7f98c7b8ff75a0613e49b2c9b8db3c47d438194327aa1bfd971711f146334da3350a8f938971166523e25c9f34a14e24f53147c52cac81a3e938a58b9ff433f8ff4ad1f2868fb1d36ab)
(checkedBlock 7 7 11 0x9313149c6c4952b7b93d4ae2e46d2b9392b16775c9e6aab25649d2647c75cad9e24c9f4e8a192b59a6299196478a1a3d66cf08ba4ea3cad669f29e988b6ab317a1a4e3632d2b50c46d4367cc5fe0d6511367510a26ceab31365199a6313626dee669b4478a1c9cb32f8ff0b3958ffa1a3f273191a27cb34d9e556b5))
(checkedBlock 8 8 12 0xa53994331c6c50e362374320d9e16f2b147136b79589b2de871b05bd3416e85bacf6564f686ff31bac4d81ad8e9b33e9e958cb26c8ab34638c72dd3721a1c0c4585f98e262a545c5cde5b84d9441e5363dc798b92d3e45c7fa2f3f12e4d8d626d4f3349cbf31b8c9fa3653d67998ff26e5649d1b12771cad334792b137332564acc62a72b53ce71b9883889e98d0a9b2668a8a52069b909e43f8a723c47a14c621410a514f8c6794d9591368538b3686ab)))))
(br 138
(br 147
(br 160
(br 125
(checkedBlock 7 6 12 0x24c6331c51b2450dfe085558bb0ae29aacaf98cf369063438f3619ea942febe2fec624c18cc743a945fa36abb489fb5428c79b5aaeba911aa8d98e31dce35464abde6095268d220c5cd6b1d95c533ca945fa7e8da4557590a5418a3319613fd26146c91aa8da4de60da338fe690c69fa3691166319e556cd)
(checkedBlock 7 6 10 0x7a94a348f5294f36125a27ab2ddcf3430c74883f9a4911618f8b7a19e59af32ce16e52aae863bc55d0d1f998e339c0da7948aade6bb2a627e861569f5987f8a355d0cb3d4e5aeb0f32ac21cc97995355c7eb20631b512b52cc4796650cdaab668872dc4396ee32ac45d5347a4c55acd7f1b))
(br 150
(checkedBlock 6 6 8 0x52cd43aece1f68dd6d2b4f68f7128638c1e51e59bac106872ad8f43a992b1d679d0c638bf8dacc668a563bee8f69)
(checkedBlock 8 7 10 0xa1c3cfb1f63ee863ae6f5d2a69783ae6f531f7471ce559f6a1d66bb251375994f7d9534deba3ecf325ee31d697d4ef20a555a5675cdc4fe421a4a553cbf3cbeec254c23de62adc659d7c9992b3aea70f0e35795f2d6f39fbeeb3350c97194339d7650dd62d2334a5b090faca3d43558a52ac73abc2b2d5878eb7396b57d350eb2c32b38ebf59559e56613e294f3611667f8d5b48bf14acdb0d1c18263468c9718648b327cf2f36a84a97e672d6c930a296c27955d65f73d)))
(br 127
(br 161
(checkedBlock 7 5 12 0x13731ad44584f8c73313fa6cbd36c912d0a599cf592ab25b1b0950d26396845adc0a234d054e47aad9a4bd374f41569f99a5f410ab4786954d372d64bac18e5e4191b558498c624c5a4f263a6cbe1e24c2ba2c4189b8798c234a3ace79879069f2ac18c8e9aa1c28d56c796b2c18c576821a4c1a6a7ca0a9ac7998c10a50e2ab66b1e5a32c2ab1e6afb)
(checkedBlock 7 6 11 0xcb4bc26b67b189b19e8fa9cdc2ac8fa78b79bccc57caba7c6c0c99eccd2fa09672dc2de7b33968b716e535926b9bb8c9e89bc8426d2a638ba8e708d53ddd773d31ccebe4dc283759e90e141afdd4bcaeb4f10f5b4a961283753192163cce6afb))
(br 117
(br 155
(checkedBlock 7 7 11 0xc92be11b355fb9c90896d0d4a2949aa7a4d54d4f4d295af9355f8145375f66aac358aec84a6cbe862fcc612d3f9a42b9e422c2a9e532bf59adc0e64dd4e866066a50d2b13624df647d4d2a04b936797dd4c4b6cf43083a39619a89b978fb9ed8cc6cf)
(checkedBlock 7 6 12 0xfb0679e66ae704f6be2fccf9acadcf530a7a9a5a0c09e487b3d4d599aa664cc584f3354b4add042ce8296d0e3eab1565b8324bfafade562dcafb242cd6ebf97b8c96992a08ab09b3197eb7af8a6a822cd7eb797896d0c1929ba19675f16ebf14e5f8cf12643b353626c630c69fa1bee8f1b))
(br 122
(checkedBlock 7 7 10 0x2eaaed0c286ab998b795d346389b2cc5b90ebb2862de56aba9ce415355afc2acb781c86ba2dc5b93267ad49099aab9c8cf23466aac5f8bf46ade9b370a1c0ccb4f8469e4e37984598f030bf2365ee35b8a9a862fec71716e79c7c4dd3645c63dd6873355d042ad8e32ca1aae6616f530cda9aae56718b75052b18f2f7985d556334bf5bd4cb4d1c3c8b75fd36372d)
(br 172
(checkedBlock 7 8 11 0x47828a2c0f24723e56634dbcc558ab1372f03ca6daa4fd571f798598ab8fadc5985bc7cb33c97eef19245d5355d0e37411aa1c469163a19e5562ad970f13650e6625699b54a3c6c294c999b1de60e2c92567909b9583ca6e3743678911c495a66791773188b4cd0e21de621c3a99c791b41c4289e54e634d91b1221c50f3363d0d56fb)
(br 167
(checkedBlock 7 9 13 0x4199252b1df665a1c799969f1968d9f69315395896b24e2ab10e46d3e27c3ed2d3888da7cf28708d9f6c755879236c7679d5922ac8f9f68752887a0625b538dd0c54c43cfcdafb49a6c3ec7da950e3cd3e3cc79bed26ef11646c3c91fa0aade6b7)
(checkedBlock 7 6 9 0x12622d6f030969d536fb05bcdd3613659d05e633c45966b795897136cf266877db544dcfba38b7136fb9c8c919e51d0efba69372ccfb22e5bd0e831b12b3caa614f2b1417d86f59cdebe079a6c7c96937a092d3893726f413cacd6e4b4c90f2b726f4129aa0c5e86ab)))))))
(br 146
(br 100
(br 117
(checkedBlock 7 7 10 0x1372aea387795c3a9dcab2ae93a3e963cc93aae830b2ba3cc9b0ee31a8c578f318d46874e90b146cf27eacbcca5a8650d9e565e6634794d56453559429435198d571f127a9a8e4ae9a2aca9a1e824dc21cd224e873cd06b31b)
(checkedBlock 7 8 10 0x3eedb212a68bc6c40c5b50efb90cd418e55d2ca3cb6da22f1b4b6830b16d97a6e2974156490d749faa67992f2435352e076d8f8a3cb463d2c52e5b418592154c536435f2b2af843d3d5fbad06369b0931268f858832567d03e98e9634a3de627c872167993ea3282937d8a72162bde671a0c43a4c858af1e45071a557da8c3989534887428951f6633caad4b27))
(br 85
(br 82
(checkedBlock 7 6 11 0xa9895a0895398f418e8222f27197413687f14b439ee11c63209b4ca9118259917518674a9a4197538d865d062e46d2d8582972da9cc56102f8e4db590cb0f4319065a0da4b18e658e4a1aa653d8e65906eb418f84d99c65a1c4db1c41c9c2087231caca83273788fa4e99b1d0e5313705363db6a646eb254dd657d599395df6296428e424e5f4192d4843adde3fd2d272b8f56679)
(br 112
(checkedBlock 6 5 9 0x5649fa5b53166a9afcf72825aa54999679685fd04a9a832d93c2c2469a52e8212d36d345f94b43d4c9397f414982cea6bf5b8b50a244d06b31b)
(checkedBlock 8 7 12 0x32c42adc484ca969c4166517ba4429ea629c9090b46eb275639e4a5842e975da990bb28f33eca5c2e6a4f54314336c6c8d88710b418dabfbe9441c8410e44a8c63d06b1c9b5aa79ac85b9771742c2ecacb8e2e18f598d98e83271de2ccef8f94354e4e3bc43c9c93c2d260835064f0b15912a43cfdce4fcaec845ad666e21c7927ebfa0c7e6a22cb35bbac54e6e26e28759122b7afda49396d96d4e361e52d0f33524218e9b49e9696d4c9c8b796d063e2dd1b48450d260b51e4be43d0eb34b07993d062ef5)))
(br 125
(checkedBlock 8 6 12 0x1a5aa8708714485abea39e53ec712246cca5355351e5acf048994c779885d0446cbab1cca9143846de646d0ebb2a6af9e651e16c73ca942ed0e51c65a1ce74982eb433cc6d3e4dc9fa8e51e871b67bac6392f505350f3595d857885b557687236f3498ac9d4c74f8a09690aa8d995222167718cf28712d349222547f244ca52cf2f32820ca87488f2c70633cb054b2725a4b495528a6a8e1e6bb9fb5417e5ddb65b534394749c5f84cece49cee875d916d5858b50a0cfde6a9849b2e8e505472d6b2872fe36e1)
(checkedBlock 7 7 13 0x40cacc6dea52dd6236b3296eb3aa7c1e5aab721654cb6d1e363543ce4e42dd68fa58f346c18d465b926eb9bb3c22e871d685b3d1e12ab32a6bb8db844c6368192785896c2cadc6dc246d0b28216736c9e5a15b54cdaa3d045062e52ea73128eb38db85261170306398b8c818e1958f538636b32a642cd62a71b59bad6ebf0f32edc25745d8a559cae4e24e5dbcc274a1a7f35438c152bae3ee7))))
(br 150
(br 141
(br 122
(checkedBlock 6 6 11 0x2cc799671fb6d4423ccb7f85d9dcb323e50d3687334bf5b8b7121a1db557530cb132b35a94f4ad434689316e499676d5fd1c546b6a18b70daabb89472de5653d2b50ca7a562dcc7a1aadff4d)
(br 90
(checkedBlock 8 6 11 0xa396e8fcbc9584dd1df63de86ff1269585bd45d651d4b1262a6874dd3ca5d0dfe7d28624f4ba085d96e3dd4b49bfc3eccb7fa1c5ba6ea731049936633e84d8b3479f427d3619449499d55212663143319445983b954a928663499d5122ccab0c6950632cd53558a0a8ea1aa6635ba6ca8a8ea19561653e944754d941037c9ee34759a7cf2cd021e968d5d8874d8f70ca24b35260ee930eab306b3f84d91e6d23e6343aec49afd32e1)
(checkedBlock 8 6 11 0x12431966794db3c9f0ce579475fa4c18d2633cc74d895a86631e68b47b244d8714588f13e319669b3caac378b30de9b3c93e194bf498871cc1bea6711fe795589f22c5f87547a4c3ca6c3995338898927a1dc43dd2795d45413caad92951260ee9323ce608b51c39d6e82e1093a086347b251228e27ca398c872ae87710a9a6cb355d44459364f8b716651d5fa1a7cc632c658654dd0c4d8ee54cc71f136fb4388b0a645a1c31c631c8829b55d04f2a5)))
(br 143
(checkedBlock 7 7 11 0x2a66f216505e6c9127a090b64aac21ea60a885318e82cb3ca1d8e1cd410fb42e827955a94708f33ac4ccd66e18c992dc42c4790efb67b341f65da1d1e26c20c732eacc43aed32e1a98b69e4e103192b513cb3426c5bdd662708319e59b411c33555ad45b85bd4d764d5d625c25c9b678a6b356f377994f544368f295d34166cd79d045c4b795d4d56f5)
(checkedBlock 8 9 14 0xa3a9aff04dd4eca31e8e54d477fcc431c63d2df61c28324d7e31c558a324cab32afc55b8eb62fccd95c9c25f531f5d64ac4dd0c909f5fe176a190b90bfc55a6e622ec9b085a0d323ed26bf70855b1c3b98eff1973328633e6e0ab21cb74dd0c8f16e55acc55afea6eb16690cadea13e157534795359bac98c2c156cb85867acc4dec699aa6ab7d9bc5b8cf2dea61c2b733e6e2a67129a4dd43a9887166b7a09e5569b03a8f3434f9435589b136ab04d9e556a57d84d9574310e54c43d0d56a585b1d9b0f)))
(br 122
(br 135
(br 154
(checkedBlock 7 6 9 0x7597687156bf15198a864cc842ad2a23ea1aed0e24cab5fd041552a2a71f50d0e658ab5fa34a192b286cb7f863a6ceb2cc50dfecb4f8eb25631e86bb286cb07326e86b367953133accac9592b40e6220d4f1762fcc6639ce3f6b2426055dacd0d5679)
(checkedBlock 8 7 11 0x2d6dab308f8d8b6c6e861d7478fa1c60a8219e559ff2b1771b5a92b19f1f23695ace9a950ff166b71fea9aae564e83eadcab8db34639652cd1f9c8a9baca396e2debb039b8ff54c2cea7659587922e63953235576da1c84236b7a6875957270bfa6a5eb7488cb46dfe2fc70a86771d7270bf55865976e1206a1a56b73bdd68213a3355741196ff1d6559fe8dd956a50ca18ff658eb93a7c639437fb3ca1895d45436796593aacf331))
(checkedBlock 8 7 13 0xab4d42ae3e8dcc46795628651eda878da623fc21d1218c8d214a2594da2db1721cf2ab90ad455866aae360489033caaea34d0aba88ab03cd355703aec5c3c8796694d5f96b1b98879a06ab9a89312e4c91646adc1cc8b3891246854e3f352067fd74f2ab0f28d8819e6512acffaead643372663845fadd3317e19b4355c9eba0de99176b70b781afc9c8e1998b71663852737a6a5b93499870c0d273796e9a98d3a16e37944890a5818cd598c72fccd3192a69a893506331e6b33059bcebb273caae3f41))
(br 154
(checkedBlock 8 7 11 0x1310f231d220e6bb24d322547918e59ea2aca45562ec36cfc53d615d9dca88f2c743bec16a9b989ff211f604399686ab858bf17eab0ee45aedc23ec95aedfe2ac9987f9568f95aec4cd565ac5fd7448d4526fb0ab3cace4f0f21e7d855c3e163ec3f936c97987d9470b1921466f15d54576870f24885a8f2bb43d65f6f307f3489521cda3c83cd9c5fd744dcf3591e74148aae4e2ccbb3cc2559e2fca99533ccee2cf331e7632669fd4cc6bb43beca092a7b8fb5faadc31f)
(br 158
(checkedBlock 8 7 13 0x52aac999923242ce4eab4a8478a09a43fa4e7959aad4b171fe286ff16655c9cf216e2dc0fe59cc741a1aadff2b4c6ea27c4d9d67da4c2752621c7faa66324dd6c92ca4d9593883fd1731d0d273caad2a1f665bfc23dd67da1c65c5c18cfb32dfe790ca49d43348599530fe318af4195dd4f2ab52c3c13a2dc59b34a53cc9c9887319a7938e4ebf24e1ac8b7f89faa2ab14655c9de6c98b85bb34958b755c0c3c88b922294f327116ff95aec668bb7f8b31595465e6325e4ca4cab93bee1ed5)
(checkedBlock 7 7 10 0x46a831f2365063ecd01dd1b1f5d9fe23eab2cd9b0f05121c51831c7d0e8d5d863c6dfe26e26d571b2831f66bec3cca71562ae9f2b64871b25ff212368787da1f0b21eb748863bedfe45c5d849b84ff7dc3c638cd558b75fc6e8247d2143d1b1c6b708b13e19a9d319f40c6872553a698da6d9331))))))))
(br 102
(br 95
(br 85
(br 74
(checkedBlock 7 7 12 0x8dbdc384af37223270fb33a368f9ee4ad2146c4dd41398204e74d96c7ea24ad1f46dc20de8a94eeb2831b93d4c4dc29e9b2b49e2a40c96a8b2707381cae221ee6f11c2bcac23e6f032629588d4466e730ae9392d7bace375f2625363e49d3715f506b6a6cc6361ee8f1ce57172622433f45cb0a2327a29274fc9395b555310cf679fd965b0b)
(br 78
(checkedBlock 7 6 11 0x4b5414144ae7a24f3d3cb548d83f906c99591f46d177a92d82885c9c4696e93cf45b593316a9644f6c240d0b2172711b153032830b3acc4216879fbee226526e22ef59884588b3a88f98d1a659691724e45d1195b567a4749bc5c9896b9b9319fc6c216830ca8d9f6939f8499671b3eed63ecc727031a36b24756e47517b5cae8a71)
(br 70
(checkedBlock 6 7 8 0x6d27e9ed845062a40c8da068f3ee8b1108d8b781cdc6acae9a27b150fb9fd16225923a45d119e9510db594467e71)
(checkedBlock 8 6 11 0x1314f49fa830523a5568a96a828888da4e9fcb49890b96b252b389d44fd3db087f0fe6f0b63fa0481a168d91b3de3a8ba2c23a43d179ed4d9210326c75028f3881f7534dcb493d1622652167084f6b315414e250457d538da4e85cc5aa28249d41a29342ce3a18f1baa88dc760a713a8aac754522e5563b3d23a42c8b311274ac5bc6e829e90f45d0b46e62d51278a93127ea8cae7a282afc6c8dcdc9fa3727a2c44ca91))))
(br 97
(br 141
(checkedBlock 7 6 9 0x2cc4dcde1d4da505312beb33ca6c5ba444393749d552571f578f72bf2729a29b159b86fa0b85669525621c8b5b8811d46f1ea4c444d05aa82adc338df2759a743d566475414b545268871174714715c773acdeaaa9)
(checkedBlock 7 7 12 0x96d4c5496e2dd673714625a28e8b671450ff2d4aacd0228d1e08788d14adc153b2712d49d3a4552d1c34d9bc7c4a865c5e6213b4d8f9214545463f4d57c53697179bc0c13b67a2927093dad4da5921aab56622ce8fa765b0b2224562e4f61e4552d0e14ad363e44515b0896870a3e9a9525ab52c211e95a6c566e4848ba1f3d123156a89d40d0b0b2a5c5e8b2b))
(br 91
(checkedBlock 7 8 12 0x9110f6aa74398b315b40a8c4163a9d9384eacc2749b6b9675387bac9f85193a27566eb2be438d51e49d31a6e5e29b538f8eb11a9b2744dd7d179b8a289b6ad34599375f95c0c0b541cb4908a393c1555a285193f02ca8e7f5546c8455523316a89688b996634525b054ec2c97826ca72cd7e622a428a742354f5526e236aaaf90e9b8189d1ac9b49891145113416a92d7a82243ba049b4182a75671b)
(checkedBlock 8 8 12 0xaabacfb46c51c5c534a396c2ca991f7da3685a1c2bcb38d85acc440cb6169308dac3277d843bec54865455370312149df6a320610e24eaf3ad15057da4e5e28a52d3751c0e2e24c4e95563a8c4993151840a4c4852b49d06a922e25aa0cc67eaaa8ceb450ca4ec1616c906d93893ace3623f03082ace3610f4506d53c6ca2a7b277da4e5e28c256365354595ace2e24d271464fd45147554a84155551a056b2112624ea6d2d5551cc616d5))))
(br 89
(br 90
(br 68
(checkedBlock 8 8 13 0x46c549d44d84dd0f4da3c5491f46d366f3ab0c0ef5555f39248af09b338c64e4aa8f3aa4c23e8da2ea923654d1b96c9e7223e43df62a6561052a9ec209272aaa6373967a04485278282d8ce630209d45561937257277984d29695a37458ba3c268ea8b9cc208b22aa06720c31d22e3987b1bc638dd150aa509b8d82ac9c26e674dc6e7252d2b0c60a59798d4e1f69b99d371ba283ed2b33d8c938ce18d4e26e674dc6e2ad5)
(br 64
(checkedBlock 7 6 11 0x11f4dc8da424449bc6e8a1c2eb46e2b2f0f72831ba2897d15418ac9c8ba5a8e91b49cf61534511b678c72d3e9dc4a91b4f8a1c3d1f46e5a2a70f1571f46e72414ab16ba290513e4552b41b0bcc96a731b93bd447893974854f87092f2af5fb6c551d2732d0fe272b0a7dc3452c896a8a9f22a968a9a2a3cfa24f39070d9673152a659433c464f2d04767a2e45c9c90b273186770d152b2b)
(checkedBlock 8 6 13 0x45d27222f7053a7c93778ab13e4dd575f4dc6e8a156a58ea141d51e445364548a8a5cae2e297278889b4de374509b88cb53e3553125e3bc9b9b87dabe4e3ecef0773aa6e37452232d499f424c1bd0aab22a5420d263789b3a84ae4e8f136c33eaa41272f12b278a8759418da7c933b82b31725b474fc6c4b5312c34193aadea1c2ab12d679c255a548aa3a4465a9f95895aac8ea5b1b12d13f2b3a9555b48aa3b2b2232d8d9156ad1c96824cab33d8e2a8ecdd3679)))
(br 85
(br 74
(checkedBlock 7 6 9 0x10f103174448a9174468a9ec9c8aa1e8fa375504dcde2a5366222e88cad279e9e4548a91ee8323e8d9ccc21bc6740887cac9bc6d1f1158f9378db84237618a845daab098e7b273cd049590f47d1b2232b5490f1031f4dc958f78dd7d3654c418de3aaa4710ce4fc464f2d)
(br 82
(checkedBlock 7 6 11 0x22a2de831f20a21683270853092d1063fcdca0c5c418ff2734cf42053a7b8b09a48bd16822048b96cac3089bc14af90fa995f4de232d40a6c9b9159391d5149388b5bcb65627488a4488cb44287bcad1749d0f5b9c2799e850d2b47e5a2572d9b93a811e4a993daf9378ea153659)
(checkedBlock 8 7 11 0x9b11d4dd547a92b3d516205364d029a04a0937a2c449a26f053888fa564f66f0312ba0a62257759ec3ca291d9e84da0a0b2712ba2a0af726e828b7a0c6d0a9124e1031b20a96c7d1d4d91d4b44756f45958879e4938f2d59e91d23a969d445d279eb55053891d23693917959515650f49ca0c5e7ad51372831f4dc149a21e4b63f5327b172be54ca0a735f8792d4e41e4de40a4e1a4815bd063e4f46a8812deeb418b935ea9d)))
(br 130
(br 141
(checkedBlock 7 7 11 0xa894d0e244937599bc7452aa32d09b0eeb74e8c327c930f62e9272ab2f31a944bcc6274a21dcbab744d0414ca0a150223c8b26cb22a22dec32f49d3716e3dce4458f2428e12dce7414489b1132709bb543bb84b723f2726d053a0f67111e7d0a383ece64f5b3d83a9245da0a25526f)
(checkedBlock 7 6 11 0xc321e8b88fa0d12a51439689d978a9b0cb79b844a949124c9f03ca45868f2828ea764eeb26e5468612f438a8a5909371aa9ba6e3e2824996114a4fa0e86eb1414191d9bd2e4ef30cf9089ba965e26ea524296b3e3e159585395154af325ea3a4e4efb))
(br 125
(checkedBlock 7 6 11 0x10f49c93cb54504d9bc4c545504de9d8da2a4dc8fcbc93a3647d2b27b278a863dd48aa366f26e93a0e5b4752bcc46e6e46e4e09b87cb48a8a5274d59ec9c939371ba38f30aaa6e364f64ed597a4ca2a2a47d2b102204af3723e8da5a9b9bc236e126e8e4f52d4566e794a91f46ca3cb552cf)
(checkedBlock 8 8 13 0x2aa8abcc52e821d49d2569aa3aa65bc7c9ba3e28af3a38f34f89d5bcac16f534b496a75d622eafb0c9f12d409aa4eade560f58bd046acf52d14a534ea25eeb25b1b0cf9e8d5a68d5296a72b5b8a3cb48dcc5de3552b1aa22ea595cf433c934a94b2d0a3a7cb7a691b6791b8bcc687751d64d8d5446563551b3d5274ae8206f4ab0c14f4d8da7e6208e3791b4f91b67a5488a965a13e5b94a9d0a513ab795b567b5f3c8cf32c27b4761bac6a8b7af840b3c205223554ab7a9cad070f)))))
(br 83
(br 85
(br 74
(checkedBlock 6 7 10 0x2228d0e646d0a88d1424f1b11aff24e8fc462a790b24f4f21334ac39c6ea67b0e61262a794d895a2214faaa6e556be738dd144592b39cf4e2c9)
(br 50
(br 169
(checkedBlock 7 5 11 0x115118a84d98e3a792343ee8a4751b21e8f98d6e0593ee234564a74819558d8299a43f87da375f4d946220d78786ad063e635ba44468794d92b27f1b45895a3693d84a0c7c8fa449e9414c46b9f73d889e4c640c4dc6c1ed36fb6389eb545463a21eb79e8fba2c447b92111b157d89d87945415558dce4b2a5)
(checkedBlock 7 9 11 0x24f452868185967f4328b371439f8859bd56371d2365164e2568d89d2463e6311b31c756f6b12b9e8fba29550633cd844e5617d915a1c9c88caca7a564ae66a1c6e8250ca2aaaa1cde3aff13749df64de3626213b3d7dd8e562569fc750f0b74591d31c6e8609b234873f13a1cd22c72867d98e675f))
(checkedBlock 7 6 13 0x93d0442a448aa3a4145bc750a27a8e91b476aa82a152227a5116e4f592d54153a2068da56b74688d1795c50a5153da7aa23feab1d0fb46c4dcce8a4ae7a50c9e937330aaa15371b2372b8ed7c9ca2a5463a206416374f4ae8a46c8188d8dd3c368f2475210431ce6698c6d0a9baa90f3267b53529641e555414da4751a2353d4743ee229eb548d89e98e1ef50635bc153a71)))
(br 125
(checkedBlock 7 6 11 0x1c282a945aa0ac91464e4888730ca4498e37455aa1c70893b248d384f65848da4250e2a8923690a4e7724e49d5f99cf50e08dd0e7249d1146e8ab531bfc3868e4165e414e14289c93718e8b1b11b82cbd364cc4dcbd5e9308325e4fe36935787323e242894ad1a831219f865978e142a4d6acf)
(checkedBlock 8 8 12 0x8aa3e8d92b47c44c6cc62a64993f1b8284ae86ff13f1b87b2c126779b8772d6930e7438d8932869ba6213da99ce5679879530cf93d14958a31cd6e49d2737133073a9927378a8cf8ebfc1364fcd6b728695a7ebe33ca633c26e869f12b4dcf226e7744adce62630f28e67cdd271b5abac1d653536790634da756e33c4752b4de8a137551962ab7648a9a1c95b84cf111a0d14a19364aca1a1e831b0938acdd6b03)))
(br 101
(br 90
(br 85
(checkedBlock 6 6 9 0x43d4e3e95bdc8f8791665612d32c7d2b4091a45c4d11140995528f00338d93683538f887a3e754b8afcc5332231f4adee9b)
(checkedBlock 8 7 11 0x95a5c1dd462052f0b0931d463338ee44452cda18c77af9250e47d0f21e4e6374747a6c19cea498937f88922e6340aa44d84d9b496a56634788f54881256ff0e64740ed1502235fe7712b7f88e863a2cae2e8f0f647a6cb224c4b52b40a3c3b90b186a94b82cd15362051e75143a291d2574547c5c4d911969454b4c244488cb502873284d8ff23aa2a3cc6850c63394346d0b414ee4390526252e87458bce512a5))
(br 85
(checkedBlock 8 6 11 0x9b0e27504da3f418890f3dc31c6e726522e8fa1e55424d0a3aa6e3647c1d53647d43554cb1b9c90f57d41137550e27999b1c9c8ff46ca6c3c414e3177a91128296a229b28a8e9398289326e5a46d1d1272daa9c4ea2436123a4ae8a9e89724c7f9267512e3ed1f63a065a7107fd0e1e8f8a9b1e36256a1d162f390c746d17a2c44caa911f31a562a4a9abe59152411951e47c95a5c166360cf5f87814ea6878fb1d36a5)
(checkedBlock 7 7 10 0x45c235131b0813b91f44c2e0a1c2384ef2f0a2cbcef0b7d90b13e4dc3c8b89b8d91f0561a94296164450b47c24ca585b1cea4b51b0aa99420cea9f0eaa596b1e1e2167f91b0ea18d132d63a95f642d1746c8fb0c859364791742d1b4988d89b53e667d4fb1e0aa9)))
(br 107
(br 85
(checkedBlock 7 7 13 0x1372bf4309596d4c1619ea0ebe23ea72747c90a5a1ff112be0ce93a9c84afc566e4442bebf159991593bec9091d11b159985b953618f89114a329eaa9019ccb3fb5adc2293a3d552c711a9f9388d23a329eaa94788aa2e8d23e8baa409f88d3e5a505ea9ec9d2a11d2c3159fccc359050b34d2674143843b24b733c7d36f309b195279c8c728650ea616f538fa6e5b0b)
(checkedBlock 7 6 9 0x14b0b43c4dbec329263ccfb4190342d36c9105499394b61649c7d84dc7e5a07b3bc9c4dc7e0a9d79abc27b534d89b8593703bd4e5a9d7591d23a4753a851e63cc9f449371564927093939173724e127279bbcc93a7296c2e0ab7))
(br 77
(br 119
(checkedBlock 7 7 12 0x3ec2952e64c2c6a8a57990b1ab1f43ad451e162668fa5de6af15f54ce651ca3d4ca9d7cc64dc96d4e1e25e1de6e9308614531ad43e8b20f659aaa36bf331332c84b5332cd5451463afcc5924e61f538d90f21e2d55520e5a878593f0baa9b2da2cad1f27221489236820853e8ca4fd5f46d15931b099d6e3e2d4a687d1ae8a8d8dcdde6b7)
(checkedBlock 8 7 11 0x2d42ae6f030ab81a56067a9a9aab9bc545b8a1d1ca3a0a214a1a26beb75a9562bc4889346adc1dcde1453e10a772356eb515f2dd1aab9bc6c5a851ccb4329b2b1478da6eb56182058f432a627d53a1cdd5619f2b0ce398891f4a0a7281318a3c0d07435bc3c67812e71a3a9b2d2a70513728f1b54cdeb5618468f2951221e69721cc740d046392a4e43ca8295408e35910e10e8163d4d5615355c6c2767e4fc9fa06b655bcc54d4d87889204a8a7e83a0c0d6f1f))
(checkedBlock 5 7 9 0x27c8ba4ca2a2a96a0424c49cb61629420c23e725b4091b49ad5e65145293346d2749bcdf6af)))))))
(br 90
(br 142
(br 95
(checkedBlock 8 7 11 0x2cca9bac599374c54749c6c598398c71f4ac1de3e18d669975895a34499329b81b9c13a9b81840a74991312ca4c9b8d88d2244c90326513311374fe3638e566b28e18ce3a88e1a29695166e98889236aa5975adc8b870cdc9b8b323ea7277593581896d1c31d2c49eb33724b4508fcb6a64b66ea2994a883fa76ea599588b879a3cad3726e1fc3ba64a9a6cf331137153a39d536167470ef374cd54a58a5cad4f938aacb52ba395f26c4cad22668ae19ba3e36c3)
(br 101
(checkedBlock 8 6 11 0x11b2372f156a314e4b8d645d1b12e5d908a508952cc5ef5f1fe24e3647d461129904cd55437f9dc979782ad53a7c6c0ca9952953618a555ccc5293223d9e1feb5d3d5355cadef2d047b0ccf2ae068d92b2ce777f9254ac32a8a8d91b619ff438b830c37aae67670ff98dcc61847a955646cff3bd3c132635791711eff15246aad4b2b186478b6cc52b7f8bbabf314ad1f55a6def4b2a68f88d9c7515165e59ca8c7c46cfa8f91b3b94757d1f4f99855893a3c6c60971a28abac85598733a8c5e8705)
(br 89
(br 62
(checkedBlock 6 6 8 0x40c7bcac27c939b88f95c6c8da563ad1b4ae6e47d274ac7bcde225b49d1173fa3ca1c149b9378d91b51426ca737a5bde4ac313a3dd374d92f297272364dd0c1ce753ce4e4dcdd26c1)
(checkedBlock 7 7 11 0x4bd2b2571b24e236409765b4325621479558accae374b2364284b8ff4b4dca8cac2373109d3fcae967928aa583bd2d693cc95862da30e569d15605da1bd49a947a8cad3e499474dd3679609641366f28a26e5e674c94b25e8bd142ad451b5288dabd9e3dc1ee674da64515372da938f74b7b88dd1d3750c0d6b3273cc958689))
(br 83
(checkedBlock 8 7 12 0xab1fe079224c639aac558c69b8d8558faf771d7c50ca1cbde62ecab0ff5dd3e661c2ab26c4d95743818bb2ac8187d1026b798ab3ce420faf37bd1656e70f7558eb156485271b678b70f32ac9b7ba420934d9e6aa5916e26d2624c49bcc52a6cc67d60cdc71824d9f5302168a735b93e55d0dd64dc8f945b3a6ea7ccc2ed6e558c63ac9b4fd0de6136799574f2f23e8499e68f1e67daccdc1dc5d98d6e2ec3eb8d3e498895589f0770fa63afadcab4dd0e3705)
(br 113
(checkedBlock 7 7 11 0x8bb24f704fd3e369985d98717a1c1418d2e45d460c6a555917102b716e9925693aac0c7431be2e0c7055b90520b173ba957622f430a1c164a287054cadc92c9d86891fe2656e50c51e663cc9951e37559094307b184fb4f51e0a262a3c6c988619b69f337b8f71824c94f50e0ab7979052ac27c777b91b0eef74cb0c48452957552c8619441848e2dcce633eb066e9b)
(checkedBlock 6 6 9 0x5454728f4b1567fa8e237214bc23637055bd0c55a8e4156f1f1560fb1b5b95d5547d798ab3c92b29651bfcaaad24aeb31b61cdc3292f2ad92ef))))))
(br 150
(br 95
(br 112
(checkedBlock 7 6 10 0xf22168f54885d450223e365d0ea4391e42d1b23e858b324e37413c9032508facd0b21e8fa5685b0c9a21ec30c354e1e30e3eeb12f8f926fb077499855c68b0b3284399477087328ef1f15351cda3ba3c3b8da9307b26ace3699)
(checkedBlock 8 6 11 0x136b326216695abd27a2bec5991f28b2b26353319114d8add151aeb11b7a82ca04871124090f112afcad3a63025a166b51a65d6b712b24e85a368788893a3e85a3687408a928a9516793a3e5161623e368713175a1e8f840a5c40a74a2a5656632e8548a2a04a93297446d1fa091f42c4d91e59c6e8e9890ba2c94ea2a747262156b72726b1f11f4c6a6a2cac59e8b0b16da39272dc9b989270f61b4ff6d8f87f16ea3a6c8f9589bd542a47fa5cc51f3b93749d5f11e3d9374759c6d32c3))
(br 101
(br 127
(checkedBlock 6 7 12 0x4c47d26e42979474708f8dbdc478fa216a536847c6d433186d4da1c31a1e13250d4a44a1e1767042d0e26c23c2d3355978af893a7bde362a6f743e86771678884dd1e4250def2b)
(checkedBlock 8 7 11 0x15343ca1a6aa9c7c0fea90a396d0e9ba997714b5f3bc6c95a5e7192f12621d37478dbac958c326e3e859c654ca08c326ebe0993b96d44b0ea6f78d89b29414b534d89b3bd0b44a1c1124dc6ebe446a6f755cc48792f036a3d575309926e42286994152614b47db50f478dbd47d9470eef7057d45f72f88887257571322064243a0b474be1611e52bbc9798ca98c3afa5e770c32aea697861a649b1864da96bef70fa30d1e4d89b23e5619e4ccad661f431a3c9b43d1e3745))
(br 89
(br 97
(checkedBlock 7 7 11 0x4dca5a0aeb38c82c3c248ada9741268f54d6de1d7359baa71f0b2ae3278881e5826f4449aa64afa6a0c22a9f64e811477aa62a291f0e66f0de2b91e3fd2e4e5d4a82645db6c7d4790cac8294107d256e32b11305938f50318df7195c9c4adc230b2b93ada790f64ae8b21a3829513532b6a1d04afa3ea39edef1b)
(checkedBlock 7 7 10 0x2647d0fb2711b4c84da644f89b4ca568a3ebac3c92b28f1b2e95646c790e646dde5d4cbd4384f25295114379a3d320f2515029f1ce99079c9d32f512b4cb84498834ca94babb12b14b95c6e4e2647ba5f1b1477bcadc23cdeacf))
(br 113
(checkedBlock 7 6 11 0x1051d67fa549b2aca5079cbd4b2714628c8dc154a1e48d4dadc28ca29fe952e92728e978a3c2e0aeb26e4168e9792198a6e4ac907727c98a6d437b9531e65d90825d3f0b29e50c27cfab7afa6f1b82b0c5b87f9ea7990846d2731b0d2ac1)
(checkedBlock 7 7 11 0x42cf33244f9537aaec3295e989eaab055c9495c441ccfb2f758446a6ab989214bc469313cc6d762544387d97bad8223c28c63448ff2a71b4cadc7f9374ae1e4dc43d4c9092a43d1e36294872dc7709521e374724a1dcb74cd4e3ec32425592a43d1b16f1f43879c84368fa872568e2a69bc6d1f3ce5e21e16f5f51e37430ee30ea71f82b05ea9b)))))
(br 78
(br 146
(br 95
(checkedBlock 6 6 8 0x1d432893369445b84ab0e627a9e449cc64aceb5b91b06f3694b28b2b31b0daa890eba08e73ac52d1b8fb0eb246cfb42ceb166c3a29ea81)
(checkedBlock 8 7 12 0x5196455a9c4495f414b29b07d3a8829d429e0aa52c90521c82bd455a0a1f47a9b50e9b28b0411249cb2a315642cb782badc63ec4acc6f305d1e6633c8b0c14b2a55387d0ea590873c94b11f44d6505318791252a146a525e519d5052cbac2c8a74a91bafcc536c91378288296418e6e7952828663a082249ba098ebe224838bbdc50636505438bc15c6156a5c5d2b2571b23e95cd473a6e2be511d5ee9b102294f211ba0bddc629452c14a5905514a2d2cf628a2d10255296837d4495f14b1795c9d66c3))
(checkedBlock 8 8 13 0xbf044d05ee0a52ca247d5194152d2b5997f170289f443a245b9ee594d87d174989f63ea1d4e598511657f1b136146b30a29b3e87da9cb313749d86bf44c4452cbf4c8c316e7995628d871f04d88947d64599332fb6c6e72f50a7939271c67dd3c5287da29eaa78d823e9e16e7717e8d9bc6c598619671b42d7f2747c61844accbf9384cd86f58fd76830506a932c35f87da9cb310b26586bf0f25fcae1e1e6222048297ec34c40a6ab538a341536a50709e5662657e4d1945658670a563f35))
(br 70
(br 122
(checkedBlock 6 9 7 0xbf4bc9525e9985f93417576954cd0450c8dcdc21cc63fc9b554cc8438e822fc5d0aab8c9a999090f0cb97c84a59571f03b8c68765c6e736d)
(br 138
(checkedBlock 7 7 12 0x156fb156e309f4788739c9ca7d362ac5b95739448a74abac2add629d0e273554d8bf146af4086b0ce439ce9b099305369f268416362fcce9b2726a8d55fabcb23ac9b1022249b9c9331b0bf40abcc14ad143090203ca9cbb6d2c88706343a6c2e96465a249aa5082a5ebb1772b538594d897bac4a9271b5fb843cceb2254e305365150512ac17184be8a4bc2bcc345286ff9c98d967d)
(checkedBlock 7 7 12 0x93a945f9364d17e2fc9b21727888bf8b83ecfa359ee2250ea71592ab2f439ee9b2fe364dcbf071a16bf57857d5536591c618c594d9f6434515e15671abc9b269170af5fc9e8a1d65fc9dc249c3555f213e8d538ca7a3f1b4d41dc817dc86db05)))
(br 62
(br 174
(br 146
(checkedBlock 7 5 11 0x93a169327ca30af518794f8ef384386971715b52d5e3ec1c8f36ad2cf32749acc42c85b0d4633cc354b2c67947415d620aeb28f27385f6a707db550e15fa1a6f031f69bcccf230c709e49f9826aa1e964dcd5216af16e4388728b06421ab117b8f74dc4dd5361c7c2de9e0f753a3c2e0a9b)
(checkedBlock 7 6 10 0x42c28dc71715e538af4dd37210cb2e91f9c83c8792eb0c4dd261fe5ba6c29e6e9328b0642f509f2bca793853936792bc65a045784b937334dd86e314e42c794db5643050af5189b828ad9f6a31d659c164e0d54dcdc4dc4dccdaaaf16624e9b98d2605b98ca3374db064315))
(br 146
(checkedBlock 7 8 13 0x12f0a2beceb97a2e45e36770a961a241ee51e36e14f87952cac2bd4664926216a32a58625e8714ba2c5c5191ea922e43a0b0b52b2c8191f758a393fa9c7c9fa8b2f7d8eb38656565058da9c8592faf8c379a2e50d3f82b8c50d39aca96296e123e40e7e1df4b8da1ea61f73946c2a71f46d0f4b3de8e294739d43cd4a324eae321679a6270b565e484b4c6c71cfe0a9b)
(checkedBlock 6 6 9 0x15f4b09321d4e4d87b90e9ba5c6c30e8b0527e4ac2cccb829aa60cbe8a26ccb3ed1b15ea31ff2111b1c32b538e159996354c14dcbe7315)))
(checkedBlock 8 8 12 0x4843ad3fa989f17ea5b0e8f251d642cff908859962fd1e1d536c38fcd4558bf4789ba6a4de4ac307992aad361ab1f49d3910229d572126693c54558eb5387ba6eab355372544d642429b216bf4c823d56448e32fd52c309fa1c738f629ca27915f88bdd569b92cc44d5150c347c957ee12662730fa984dc969621e8fb0c2a58649531499314cc5d7e2870f11726d567fd2c799c62fd8629d5630460932794dcde421d679c9c658226872171c5c6189b79c7e0af5))))))
(br 106
(br 78
(br 95
(checkedBlock 8 6 13 0x8b89359c6c25e2dc288b32caaebf45059aac937d86da9d36373112b718acc95458da162dc859ac7d81beb7454d52585a8c416167d93d414b2930da24a12e6a6d388719bc3c8de534a8aecd442e220df03454f4b2ab48c9c24b17296a08ab9ac7e062bf69565318dbd4063a0c5e4e22f2503dc87a9aae6b1f8191f29b311454d6cf2785859c94b6a4e28b37137a2c9d67412da1272dcb345a0cc6365652723616f0f98d34aba6e5664e15e1f350324b7af9ce4e87cf48588f8bd1656c3)
(br 89
(checkedBlock 7 6 11 0x137283172829523e26ce19b9591c3418d93d0894f54a7a91b70d064e791c251d2f5047993bec27a4f4f510263a0b0d2a4f49a92b9eb0c4ae6af53cc3c878a1d64a394f390578891653737a285b92a790b79ba25c3418d94115e1be724dc3d6bf5ba281fc6f61cde831b3ee4f05)
(br 83
(checkedBlock 7 8 9 0x14af743d560c6ff7d91b49e0ac11c63dc112637ba0b1b55adc7b84dccdfe2ae4e26c55c9de626cff27a55c9df62b32507d256634d07d21e5e0ba7b18ebe1f49526df60fe4a89b43964af8a24c4d28955d1636c9)
(checkedBlock 7 8 12 0xc9222535418d8952a2ac9e41e48705943b1cb781d063e42c98c6d925044dd564e56f1b828ab7da6c45c2564e2562f4122e8dc158616479048c9e82890f58b837bd4319392869bd14ee9b8dc156e13757e8a5152510f1b4dadc21cb292936ab2be3dd17998ab4948f2564e11cafa6e82adc82a6c958db0d92e3))))
(br 70
(br 95
(checkedBlock 6 8 8 0x22f2b28e38c9397c6c1272faac2c1bca34c91b12a49c2c47b8d5f271278b855cd6068dbd451885a8cdee1)
(checkedBlock 8 8 13 0x12124293cf44d94f452caac45c4391e4ac9d0509e94b1593bedc62368711b52a5505116999393fe370f1398f89aa8a19e7aa59392b11baa94d09b8dd54c72f13e459110a51a6c299c54c73d7fbed4ebb1177191b4d8950611650e0b3354f5e6a724e4548aa433327b274392109f47cf62e2572124e99a573d24e49df65547dcf66653e368753bfd7623628c57e374579a9d5ec909ebecb72acaf7183ebdc9522a90bfd36c1))
(br 62
(checkedBlock 6 7 10 0xa70f50a595cf52a14d9592b9eb0c4ae7af53cacc7093d3c94a0a6cbdfea713d53a9582fb1c22cd8705242045c5e7ac35295e49ca2bfd1b12f7fbec578af93bcd4ec9)
(br 54
(checkedBlock 8 7 12 0x4d85393326e9b55c85ea3ec42d3626e73050e324c49ab2ab9390b9aafd22c10195372109b8fbdd56176f50f5909418fa6c93a9e0a49d210f58192785cd485cc57e99055bd42fc7d97e1eb2582a6cb2916090511b47d76619f6414c71c298bdd569b1761870555a2443e6a4d5ea2569ab0dc212b1271ba0b8430e1e14e938dcc512bf4c887aac98879415eabb14e7d80df1b4dbd60ac108dc95357a89b30e6243c4c5271b70afc1573561b252b4d)
(br 158
(br 46
(checkedBlock 7 7 11 0xf282acc49c4fbed4e91082acd861435d9670f0bb2ce4f057a90f45c53c9c51b0d92951861fe635d89392b49e2e795993350c95bfcf322a515518b85d91f1793b8cef648f30f321e505fe4bcf30cb5f9398ce153aec3865e22a7993acdf6a5)
(checkedBlock 7 9 12 0x87acc9b18620a7dc55361ea70a2d7e2429b59a644d9921bc25c7961b25561c277c5d5e1eb212564ad870f186073779bdea2bdc3171863d9560e4f220ac1082bcd2b7a9c2792bcdf2759a544d91e648e31c67daec185c6c9438650b2176fb10eab308f48b9565d92760b252aa5))
(checkedBlock 0 2 0 0x0))))))
(br 122
(br 95
(checkedBlock 8 8 11 0x8fbac55c0c928c31871f9ba631b0ab8b893aadd626e8baae073d1d62ae372d27a23eab9090f055cf6071709aaae071f25b1ba6887a3e81aac819217188b1ae36b74ca348b84dea6ab16e4dd471565bd4e5a2cd5397c3c51d414d5871f75897c749b89ba09534dc4cd066a4fd535056e24b5324b3726ea9cd449575a988d2ded74155c7c27a6ba596e52c494e7372ea92d0557178192f4dc4dd564dd3f5bc94978b7a984cb0c4cace8e2bea9aac8fadccb2d038ab2795592d27e655bcc6369d)
(br 130
(br 141
(checkedBlock 8 7 12 0x12d30c136a78e92a9f0b361a742cc7d2db59928bb2aaa7127a1acc4beaaa18c1183599ba6e3a51d431375196a945d9864fd6e13ab723ac39b8c32ec9b9554dc4dea32d3e863d6d371dd3ab771830cfaa92aa1535b968774b6daa5658a3cb49792f5b8c72de8e272a289912a4e94b5f96d6e4e7b599bc8fa6ea1a7210e26c8f18eb352d4e5a14f4f24e14acb8bd0c5554f378e93723ec7096b1e3f5323ea9a9c4764eb34eaac29e5e8b899d568e24c38d4eb704d85d3bd0e3a9695f9ca95768d)
(br 139
(checkedBlock 6 6 9 0x46d14ab908a52a2a9151528499575154cf4608a9235574399b2c4688da887dae854b0c54aee66e3)
(checkedBlock 8 8 13 0x15b0ff4b528b354b1c1bd3a29cb30a59ba6e42c11565b837d4c275265b93ec16b823d824ea7cb723a54d434eaad6618eab18227cc755cdc29c4f98e29c9f4ea0d82d714b6393d27b4b1452957623cc7276966f23aabb384793a832ae86b379c9c2cc9b25ab7266c34e83049d5ba6e6e09796a4eb355c7c468d796937087a998f1f18e2354ebb0a0a9ea563b2e661ae9385bdae86ab031aedae538c325a2764eab59d4c538a75589b35d6e61cddd70f)))
(br 135
(br 74
(checkedBlock 7 6 11 0x9b27c3e936933c875a3d2d5289d59b04a0ab22a479a688ba74264caa91161366560a94458714eaac4e9560fe99529e67a2cc9b4ac8da564e54d5491b4f5375126695cd4a99411fe55de66a48452dc452dd5390c12bea9a654a4707923a7d374396b0c4b52b7f89ea649f27a8b89e91d32a53c896c6c479aeff46829d163ccf426b33135afd0c1c50e53d432bd4daf2d1432b94e4b459e5b336ba3556bb)
(checkedBlock 8 8 13 0x13d1672d27a8514e2dd669d2da5045397661996659e8b30cba3aa6630ff65966991972f9687fa2ebb46a9414a4ea6c29413465166669d4daad8e11f14b433e93a9b3ac0daa54d86d47aad82136a911e9d618a708329d564cc41d4c9b96a944852da992d99899a9e368d5da1c4b5355587113d38a6c9a92b45c999eacd864f4c318e4e93d8bacc14e4d956bb9ea1455859937531ff3d5d8b31fc3387d0d732cf48e9b61a654a11e55cf49e9667d12f12b9ab2c438afd46429b968c30b2ab9ea958279))
(br 85
(br 150
(checkedBlock 7 6 10 0x47c5190e8f10e8932c63852c2fd0dfed75188731c93ace3618630d0f5318ea38fa74a0955137515069654d1b1831f4391d2972714154d131f51826a6453cc18fcd418e9b8fd4e42a509bc6ca6aa659e6b1f61854e3ed726a52c9d7695)
(checkedBlock 7 7 11 0x1368e9354767ac1234306668ba745291a0be61b5d3aa311213235e7a6d4d8d724a9ea6d3a29c9b22e54d5992a6a26d695663a9d638730671fe9f8ea6c4f536a5609e422e8b15e3d1ae799e8aca6b254ea544e63e8a9254cc65a141975350e2e1b485998d793c567a266d728693acc10c4b43946087a9887a5a6c4dccc4a9473961c7d3b41))
(checkedBlock 5 7 7 0x187331e72f28f2b1362958e27566534e395851a6d2b182e37fc747582dcc14dcdde71f)))))
(br 130
(br 78
(br 95
(checkedBlock 7 8 10 0x117055cf4ad959157258ed4e4eeb156fb0c38fa4a4fc92d05459692d1321a6c33513230ec345151ad8aba78a9cd64a912d6ae8a2926c292d064f0b29a2dd27ac94d9fa5a4dc59adc558b75989149c9c23cb7a7ab223c8face4ec3a094749c5592615e93939874f15e30d1e24f4159cde8a16e559874f2e257e9a23cb3accde3b1b)
(br 97
(checkedBlock 7 7 11 0x27e9627ca59bd5727055d3d179c8abd0d1f968a7865b0ce4418c708352d84cb3506520ec34193c2c4d9578588594355ce42a557338b847d7c6389f5b91f4f08f8b8731fd6f434de36e31398b8b1cb63e8d94b286a8a4a46e7246d6b5c48dce5453d8eb125174f247cdf1ba0a245594b3d88357d4175cf64eb3)
(br 96
(checkedBlock 7 6 9 0x43d4c418711955626c5b94a598ebcc5589e9954afb23a15737157438d81653e830ca27d532caae4eeb2361573d93855c6d3643d1b1572712716f378e92792855c9e7a9175acc9e8b327ab7879f62cc9b09b52cb43b93649e7b1d7981be4a3290610e594da9616d7)
(checkedBlock 7 8 10 0x11b13626d6f1d1f626de60b0d2cef25858834b48791f9fa6d565643ae4e9695f929f42add71d5bb5c8da4e1571b8e851df7272a6ac8ab8ec6e4aa707ba7a6e26c7d832c9de6ab5389bc6c4bc5bcdc9b9bceee10fb1265b87b37c6cef27598fb0a7d2e4ef342daec7))))
(br 82
(br 142
(br 113
(checkedBlock 7 6 12 0xa1aec6589b136b799bdc2de664cea222b59176559715e50b4515751a1c5c30c57d36c707b1cc8e31cb6b7a7829cc71974d94e3badebf331766387718c6f2256f2faa94700c6775da16b2a8c5c26eb2469172f2216e35f3bade86167635c42dd66a1d6463899619715bd566f1b)
(checkedBlock 8 6 11 0x13e55982eb02e99445aae865554526693aad8229f2763bcc4cd561e75f0fb591e65bd566e27c31adcaba1c6c558bb2aea614b939833703d9574f93b1de6d7044a653da8863cbca1a7a2aca8d0e8b270b1c9eb2aa8bca668a2e2496b327a5cdde630cab2e2af8c08de77aa8a18a75b9dcc2c9eb3378dacc97abe2a6a6559518f9510c1478a8a3d533d27a54ea220cab2e33da2d0e2e55431c774998623d574f15627e8e2b2a8a24778bd0e36cb))
(br 158
(checkedBlock 7 6 11 0x5db8c32c38ebebb30666fb08323cab79855aecacb05f630c799868f1e6ab6b885584fb286ada3cab59c9c2ccb730dd62a6c132c1d72da9b0d1e4cd430d796d4d570f0ab51470850eb2478ca770caa9a2ccd964cc9cb5dc717)
(br 150
(br 113
(checkedBlock 6 7 7 0x15b26ea7bec2de8e30cb79b943a2811ebec331e9f1b10ba395f4bed20c76bc2e8257e9e2a74328e18f4785d06db25)
(br 107
(checkedBlock 6 6 8 0x136f330c54c36c2d8243d0b61a3ca18c3a784d9344590b5d9953247c22e870ba085dc3d1f0830de895dc2ea6ab24e4bd27798619dca585b30eb6b1947a9a6e16c7)
(checkedBlock 8 8 13 0x63d9c31ecea9db6830b1474cd8ea1c3c25f5b6395b50e8f1b18e31c97083268814486320cca872aea71f25e137478dbac50e160c14dd1d438dd14999534bdf650e1e2835331e3e4bc14d3e49d1cafb0c6190f538dd3c31e5e8f9458d91b514a984c96d8e8dc9cf62a71f08b268933cc6e8216418e5b4c904399562ed02102bb4c9353615615b93c6cf75125e077b685d9bea2998dd148794393893d4e3e2acc2ae2266da3d1525d8dd0512b3)))
(checkedBlock 5 7 9 0xcb18e23663a656116607acb4cd165f2118e4851b61c9450e424d4ba26a5d658771953535d828d))))
(br 74
(checkedBlock 8 7 12 0xab0e3468e325e9fd1455c95d64b455cf64ebb1d61d6496168f46dc23ad0b21687a3e3ed0b93cd556bf23e8d85f8df1b59896c2d1b45dc6c312149de622a9f1ce499594fc9df6758ca2730b23f354f52d15e8d4785985d539874d4b63609b27b27599bc236eb5393d599747da368ac112f26e85aac28c54b8cf68591b4dcb386da9c9d56bf75896c9d0b0a996c6c858f74de362a48aa8b3d8bb8d8613679a9c92a4e9695936aadaec9)
(checkedBlock 7 9 12 0x9bbad1b0af4085bc9c73b842de7eeb328eb71aec2584b3290f1c72f7593346c892168db8d5ecb1d63ae3a23f2d46c7d9465d70828e4e49c9ba366f4d5d647c831bdc29932afc5151b4d8bf11b6597e7323d5e4cd172368fa2f1d12224e3a3ed163acc6bf558af2fc3b8c64f96e9b1964f91b27c4de3a8fa36b74d9cc4fa3c8b8b724e635faac9a35c6b8ee9b087a4eeb9aaaccac1))))
(br 82
(br 142
(br 100
(checkedBlock 7 7 10 0xeb236cb0bb7fa9c53936718a707d60a6ce37f899a06d7619e44dd862668db0dc665bdc28692d2e0609e9febe5d2b2a891ec10debb7189f2365168650e7b2126698bdc4f48f6088f1954511f3d54d2d97170ca27485256ef2c86d08322ebe5953854ccd2b2a6e34785928aa8aa61febe630c685448479943fa25463bc3f9ae4f55977a240da41114fe1944f5512cbdc8931a9c114ca2673d2ca6cf2ab)
(checkedBlock 8 7 11 0x63bcc79b0c619829b1eee31ee31d53978ef4cb2c4793d564a196f5538d122cc6b9366514e4db05ee1116ba246388db1cca5a53d18e60d54b29b2364f490d5582a72d224e9d26e7a46eaa4948544accf22cc6088db1cca9b22438c8fb2cca52d270c665a6512a31c64d88959823e9f1b4cca9cad96f796aac1ddd627a79275e6559330f32b25647e66a1aac97bcd762973715679cf47bcac8193747de7552868f93750de63de572d1365584cdc4ab9b85594393a249b639e566e7))
(br 158
(br 85
(checkedBlock 7 6 10 0x116611166508bd6dae5908f26c30994da112d729cc9304b2870bb32c26e22d7368bb32c31b5cb3448892cc7094e4d9b44454e8d2c9e46b9619b8d79393635c8babe4cc9c488e615e731e8691ec993682f92735cae3d3cbbc99a357609b99dd43cc959295)
(checkedBlock 8 7 13 0x26cb72068bb0c6583ecac95acdce51ca98af306bf3349df63acc3093a9d82fb075c9d2a1d7273cace6e731f687a2e21d173cd9224e49cc6fb19687609273cc65c5c87a2e53c64d666a4aceb93a55868f0d75d9d60addd4bbd8421d360ba976eea731d7e662c26393aedf650c4d6870f3ed96ff15350dfe11ec324e2145d976be24e5943bfc9785391f5f93bcc6b88b11abb3052a3051f17648799770a731d7dfe3ce4ebb305f6e3))
(br 150
(checkedBlock 7 8 10 0x1fe71b04a18fba79c619c871c727a98e37faec30cc76b996555371fe9bdc43ecffa1ce47fa3e3ee4f414493626e2ae86ff0aba9c9dc6a30eb3cdae50d4f11a70a259639d6614f99b1d1b2aaff070973c4d56722ecb33fce1b4d4d3650424e875da546390e6ba6dc72f)
(checkedBlock 7 8 10 0x99304137034ad83390a34bd2b1e566e718e3fd82fb0979949526655b5ccb9c823cd7439944de4232c9b38e5e32cfb319f435d367189b38cc295609351920bbafcbe6b111f612f329754e21d97390633e8f21840e36bcbd166543b06da8d))))
(checkedBlock 0 2 0 0x0))))))))
(br 122
(br 130
(br 143
(br 121
(br 89
(checkedBlock 7 6 11 0x11b2428dd1cb1c8c6195646c8dd1d631af5ba88bb2ae867f24250d2e53890a36af0b15465afba3aa44b8a1ab741175a191ba3c855144a6c4d840b343f88925d0d3d55a36b712913237b557627529282d57d96b107430fe534df63558a6aa2b0d1e3727)
(br 77
(br 90
(checkedBlock 6 8 9 0x544b0c84969414c895608c1a89bc51cab909214b582a52869f887608892bb031c621c773fa08b12869fa6ea69211f6c2a0984c6b7)
(br 68
(checkedBlock 5 5 8 0x13d16d9fa5b4116d0af2de36cdaa826f6b9fcb4cdacc845d8a52756e2ec21ce2c35484eadd0351)
(checkedBlock 8 6 11 0xb1cdcb3a8e1832146d2dad93d25f4d51ec615e8112d268cab114a4a902204d546cdac19fdb433502488559034d11a49588852944b54a42a058351053d9ea21825bd06b6282d5182ab99858b3c5da823066a306b287236b79f92138c2ecc190b542dd9b1ba3dec97ace5b68e4bd4d51ca6a869b866c852da3b3d620de4d46f99d9c378a52348da5a9531d1d7624296a042752e7b14eab16b56c9e4852d4a9bd8250c4a60625cc7472c62a321b3cdd6e73)))
(checkedBlock 7 7 10 0x9accd562dd378db0c2a67e3b852cb4486b3254487b26aa19dc5654d99a3655e5a874aaec608b12958609941cfd6e55b5ca892949d0212940a35625b893bec49daa4d6367b0a09353a50481cf4a6c9c38cd4daab608a0927a38319966a9924ea8a3649d5146cc6a5112b723647887236a892daa8d08da449aa4ec136aad76a7)))
(br 93
(checkedBlock 7 6 12 0x14ac71c260a9d171354688d2565a11a9ac84438e139ccd4e254235629b67bec20c956b8419214b512a92550e152528774ad443f8ee43d0c26d62264a9295061dc2ea1d2b5361852a0c48443a545b50e8396aa42a4a525a9ea56a33327a90a4b438b93f06355a256ee309fa6d0e3b811a9b29e7eb7b58c711a4a93553aaea611a9b29e8f1b060cd6ba5663a4ce7a264b8a544c92ac108d14a89acb865b23)
(br 97
(checkedBlock 8 7 10 0xa5099dae42a912e5b943117a8c0d335586093aa8c0e9629a38ac53318f034dc7413a2752b5355a364d4a5a5cb7598a8a6f3346c3789d2dd8f6b0de274998a92d6ee6f43821dc29d2a4a563d4d370f12e4d92a264a892396a544a95d4b4b74c92538d367d588c72dc4b6a638d6e7b2ac38d129b528ab15621c5891c22471969bd3753296a18715866a0b3accb5c3231354f4de4944f5c26ba583f90e224df534dc0d3ad7)
(br 85
(br 145
(checkedBlock 6 6 8 0x15511b0923b3315d84d0c0cebfb1a6687cd4879222750f5f8a716e87acd833d2ba16eb3386b215721e8671306e21c535385af2d)
(checkedBlock 8 6 14 0x2cce30730be83a18c117e5994e912a21b5821c2a9304544be33a46c6839ec0c9ba42107374b6c65644898f359984eadc21f59999571234f9aa9e06cf25219e7a0bf38d466a46c9a9c41826d4d8bf0da9b81a6737206999358da9c9ba861833738e423049ab1e6658c29c529029b36b04234a9408c19ab1e0683aa86726a872ee4f49addd0e4d58e9b087a0a7a2f35110e4db066aa70b32b29b6394f1b878638a8ccd4f038e84ecb5af5312d50c96d8d7e266305519ec760717))
(br 125
(checkedBlock 7 6 10 0x29e67410b3ccd626ad449ea6a1833d17f35aac8c13693acc5752d0fa4aa4562bf31cf620cc712d46c8daa5c6bf43d1c60843c0e8e1028304ecfc3a8c140cdc378c140d4d06af13748ac53627a9aa4413d4ea5ae141d1d66cf)
(checkedBlock 7 6 13 0x10f0f650d6f2d2867092d4946aa0d6f4b12d5b68e24a915bc6c6b923106b7a58258e16bd2c29c8eb1e5e7b26a9e89da5b3c245062744b9324893a5f06397cf631d2925a0e968dadd6631c6088763d1c2958f1d08d9b6aa18f518e9292a2aecdc534c1d866f4b46e8eb74dc0c3d941545361667b588a3c6d7e25c6ba0c51e069b15594c6d6ee3))))))
(br 161
(br 101
(br 139
(checkedBlock 7 6 12 0x5b61e2ea8d99d048dc942a30f2eeda2acb52a4b08d721ea630c933ba9428c9f0f293589524dd4a7dae96b28e6366c84a39ae84a1e43e673d0c1ac846cabba983330a9295161c5835d908b513e55986a909f2ad020e232a147d07711e713991b2fa3526b1182224411628d42a96a31d)
(checkedBlock 7 7 12 0xab25eb115633c9f9b8870b149b5e5f2113e558d758846b3c9ba72ab13797a8e719569f9085a962cf2ae3b0328a9c8e3ab8a519a848a32665ab114a28d6281046aed62e3439370a92c6aee34f84fcdd5723123182cf4b9ae0970ee935a92d47562cf0e622cce2c59e2c53f472aa14b6fae8b7db682a8cbe6f0f0c357c4da7e6e294b52c49f1622c57e4fa1e8f1b))
(br 95
(br 91
(checkedBlock 7 6 10 0x2ac43d1645c87a2c459066355c8c3993645d570324a5bc3892258b8e3a28f1d9392d13a712b61cede5bed62368f37878992744766e8b16f459ae48cfe46eb09b96858c944c90220424cb2b11c51b6d8e9372a31d49492ca5231b)
(checkedBlock 7 6 11 0x38c469324849ec8d2abb1ae3ee8e3ae1e38c54962bb8b854aec4c8b0a55d61cc6308d48a2dc62349e8c12665a955dac6468709b81839b5df624efb1760fab145c6e8e08e9c4e6e323a92a7f1b24abb8ba4c116b18ea2e2a69bbae1e1518ec5e36c31238792713749ccf23bb88d88109336a5483043479c61f530da21e5dd5d17234384692abb046aeeb65850f9ec8e2eab))
(br 89
(br 65
(checkedBlock 6 5 8 0xceab5b8b754e8f0f0c1559d628e528814fbac3f9821fc675baade72714b92849521add7431685177270ab3f9774b60cf64717)
(br 146
(checkedBlock 5 6 7 0x2474725e46e8ea51479191b8ba7491a064862e28e9f30cb78dd7c60a4e5663624ea3b06731d)
(checkedBlock 8 7 13 0xf31c71d12ea38cf55c3c8ea9638e431722e2dc93a3c6c8d8cf878cf30d3a1dd324851b12d40a8e8ba4f0f1ae5a64f234f83f8eea50ee9922e8d91b87a469f5a896a46b713e3fa361fe47272421fc9193c5d5646ca3c8c4865ea3c3d1724e8da2e24e1e30cb791891c9c5053b1755a64bf5b0e608f2731927478c318d2e48d1b25a90b5c90a7b1713e45d2361a5ebe06b2aa7c4fc5c9ea429692d55b5c2e84f9272724f1713f235d99d3295)))
(br 77
(checkedBlock 8 6 11 0x1373c92ecf14a36a3ac12d42ac9ba7d825dc798c16bcbc49956679511b5833790bec5f56d27e6e5a8ab28f211571d608c115f94a5e2368f214756f0316b968b733e3a33c4855661976871565d986d717747a98ab156c111d58b3cb5a8e51d5b7994781adc6789f99b0e6f0f0c35d84f89f3b82d49627d39529debec39b84a91a9f2d246831a7e5a87a39371399289f096619deb64e55b9bd7c3195b206b6ae33746d1d6f1b)
(checkedBlock 8 7 11 0x23691bac2466d55a442ae9f4a84ea46ab2431d8b8b71595463b1713e4749f3bcde36c31478da2e09fa3c6c90c5c2a49990c8c0daa990c951246c3b896d5d0f231216190e5593d91c5d2abb09f45cada5323518fb4992745d56106eb1264788f27506fb609291165952981a0c91aad6e43ca59571761848c91a352ab10919184b50e4b53f3bc8dc6a51622de4e17c8f11631a0c3988791a561e1234aac44492b218baad76d7)))))
(br 155
(br 125
(checkedBlock 8 6 12 0x4eb1c58ebe2766ab112657ec620c9327e8ec10ab126b129de72714d9c830522a7a395614d9ccbc2a536658e312613c2f31a6c499cd4f474f80c6288b52569b3953b0422c236eeab53b1de71b066ac4c16b8c7334c14e4638a724d9ad75582558229d6a836789ccccaed7c658af5182c86a20e0d26304e671cbd3e26cb50ab2bea8ac536cd14a2c4a50968d53b1c5294e54499ada6d4db05e721162558715389f28a4e45ecc7619e9c2a7608b12bc6b881d86c657481a733d70aac5393d9aa7d9723)
(br 107
(checkedBlock 8 6 12 0xc3162bf2acb71822bc6598d6211765ac44da4e8bb05262fc49c9d1755893093b5c9ca6aa228c9344c5d6eeb1362429b6089f24c5393ec109320e96b713e0e29d29d8eab93bcc30c2ba9bafac41f5621c55f4eade4a2dc5b982a52a257d473c9475454a7d09326d6217baaa656ecd908e1544418834588975ade2f031824e56e61853a942bcde2fcc6b10992344ecf5473f94653addd64e430458cfeb129e0735052cf606e165856ec6aecd48e85ba659b211c3392525fc9d5723)
(br 170
(br 141
(checkedBlock 8 6 11 0x272a916e539364d4b73bb047d1624c89b608a914eb7428c1181644da9915f658b7539471835f4da16431d093588cb558ab5389f24cc308f24ce2ab186bf29d5224455926a75b9332d6932067992151527471619a899926b10472dcde99909844c9622bc79922b7186b1379dd36cd15e2ac2be8e935387992f51d2655a9c9b6389327cab15623b4749ac5962bc51d62932ad7e1220e649dbce38eafc40cf345926718933ccd6a70591c661529622bef366a6d6e8d)
(checkedBlock 8 7 11 0x538c14dc84528a52a6a714eb717fa3a6d820c34d996a53e91a3544d97e147bda0cbda6d6e9966c0c2ac679569b19e49a9ea62dcab1d655a9ca3b2c97977a3a6e061f46698230cb7334c1b5a6de62d64cd634dbcc6197e58d6e10a9b60bacb1a66cb8ec3c4856e0eb5b838a3556cd1e6758b7cd499c753d55b054e122ab1622ac3eadd222422456e7d4c822d62715851aeb5f8b12bc9cb0c9f0e229582849611876f90cd460b859723))
(br 179
(checkedBlock 7 6 11 0x545411598e9414e55187b2c658ab32d1d61b8c5b899a3d5654d2623ab712e499474ce3acb8b84d95153b3c26c8fa9aac6789caa3535385a9625923d96930a52a52e5f91747b0e1eeb053996334b74dd1e422fcab197478b8a0aa2cb14e558ab30d96544aed1d372187c0c1625b8c12dd26eb11a5b89f102b793aad4e16e58c94528b53c8931acc49e58230cfa468b15453f66c84566c699c7536f3)
(br 71
(checkedBlock 7 7 9 0xc3282a8c5c678619275387899c762eeb2ba4cd475465a31e4ef30c392899b2c99e2e2f030a518d9626ca395f99b2d3e58470d6551039e0d97474995604b46b1de62ca4cebf451397088b93ee1b7d6463d445a858ccebe9a9392731d23a9cdbdc227d5fa89dd871b)
(checkedBlock 8 7 13 0x103077619271b06f61845c3c45a456eeb16e618679dcb530ca8adde6494aeab224ea6af92fa8c860628e933ccac95fa894d564216ef511e69cd7ceec328a3ce8e30c9ca8af3ad90f10af308d408e33912691a8ade369b11657887ac59e0a9294ca97099c5d1b8e9dd8620ca2a429cc8d031371b23630e1f5104b5489b5893961b84de162474ef1b498258de2366354b1d3ecb05ba4dd624631a7c9785c69b51a3a4e362a291a7ca893991ade060d61c4e6544c645ac4a695293b1c45adde6a7))))))
(br 146
(br 125
(checkedBlock 7 6 11 0x136cf1765484cd0ebb4dbcc162bf2edae35c5da1c9c8b15866a355c35d53c8c9a884a5ab103d926af2a624e7e9d58afc91926c16bcbc6a9629a8b10bf43b86464d52d13e9a8913069f70d345296229d261b4b54b53f6d8dd1c9795d5849ed7c58d3541266c77982c69a2944993e9d2c6bb812f24e6cb1b0a72cd4a29cbf14a58acd3a2fca72cd262e6a70fa1a4ae9653ab34fd868f27)
(br 141
(checkedBlock 7 6 12 0x4cc4cd7679d7d4b0b75384d84dac5875f02c6d31d9fa8eb77191d4e4549795856270d1d965f9f499a9632ea605aac6d2b0b8e7e56493da42aea630ebf3918ef3a7849b2c2a49aac58e1ed7ee3a3a3c13e9cd6e4e0e12deee13a8eaaea614a7bafce69e0e19cc74b6cb43854a4e849d3d5e3863b532cabc89db0c9e8eb3)
(br 139
(checkedBlock 6 6 10 0x2ed032a648d539e8eba3870d051d51e9616e51e4eebadacc51e4270b2c48d031574b4fd3a708ab10655d6c5d9575393b5c9683eac67e51e42484b192113a2048952d06b72d0836bcfd6ee3)
(checkedBlock 7 7 11 0x53890d6c90d2d66c70ab6ba6635ca7ad8bf2cc2ecde27556d7a98559611619ed9e96b30a389d49ac4a5a5b5de72726a11ea9a793517eb3a6c71adc5f85fa6d86294e32756ed79f8cb2fcb30c759bcd1d97c0ca5aae09fa8eeb5bb8ca3afc70b2cfa40d3929eb716f47598b0982a51619fcf45f98615661ca4e29d0719f56225a9fb8cab5287b102eb2ad3ab7385af23))))
(br 167
(br 141
(br 83
(checkedBlock 7 6 10 0x4e4afcbc7992f4f9571d13e156c7798f314b1d27cab59c9c4751e12c7b3e93e0f67d5faa47199618ee33d8e332d3e07d6397f2f17e31cb643d1f47499234e5335586b14a7b272932ade68d2462344987b9f93e7d71939798914e566b7)
(checkedBlock 7 6 13 0x2bef35887154b1c46adc7192655897a4e4e25a8e9352925f5523b3f5b84595222c94a5aa93d96ee316e274b1388c747a4e8ebf0f30fab124d52708e1294c32ac4e54a2945293aab79a8e5f638296732f09d5894a19d33472ac932be9187ba3a7c9c8c196a564e264266529113a4c929488a2a445287b4e9332d4e49b5b5bacc2a32f498afaa72d14a4fcbc528a9cb47dca5264fd1edacb))
(br 145
(checkedBlock 7 6 12 0x6bacc2dc2673560a9de6719754b460cd4e149c52a52b759d6c16f555f93d1825bd554e4f425271c4ab2bcac3356b8b0cd43f94e4d6c32724e1ec93a065a9eadd66ab0ab13ec16b89f1c34713e254ab1719ea7cfe28a94ac27b27a96a7e8f2759848a2c4fdae49e8e7b1aeab5fbeca2ac271a522f2c11ae5beaa35ef32104b559575bcaeb5e43619a9335156112d52a1c468d743aadc2cb)
(br 135
(checkedBlock 5 6 7 0x1ed3e55b2c2ad962ac53d4e7231cab18e599974790c0c2ae4e4b4a5c9d66f3)
(checkedBlock 8 8 11 0x29c2bea9b2c5494ac79c8cb0cd59997391c649b5e5efb1c653870a9c589822c4a9186a511a5494aaba8b2e663845494acb1c60f76b538b12a49f152a565d465e0a9b06aaa714a27e8e2be9f2ea54a963a18ea50c74faa429c672ea87a9aaeaacb0e30fac7658cb9c845a9cb312eb9b2e8e29ccb09f65b1ce38ecbe43032962dc63a4c19d4b41acc6396b2cd82a755857bcc20d8e9f0e213a8360a4c49aac51d26bf15b9787f7989f2544993e83a3acdf727))))
(br 158
(br 145
(checkedBlock 8 7 12 0xe308d2c9533912a94ae2b1043eb6a7085276b6b335d6e0afbcd3953becd71561477d98d3a27499255aab393b0432c2ad8257c4a97665dcd6f37bee72e114e1f4c117e53a76be2fca3a9c55b2c52d3ad7818d70a51669d60d7c658d732c4c8996093aa77db867211a5b976bf03db8d2ad7058a3446addd62c45dcd44eb85f6a79f84c83b9ecab13a6314a428690d2714ea7d82fb0bb4c93a58853a149509920c9a9d60acc588a720d82d70bb468fb2ac3ed1a36aed324a825562d74eafe4f61)
(checkedBlock 8 8 14 0x30471d44152aba88619822756ed738e7e544a8afc2c6a2e3162608b3ac6a2cb97c0cabaa2948a735de6156d751c79956b0aec24d3a52956c17dc9c99860ce45994e6bd46a654cf34ce5a0b775afc4996ed720675951adacc16eeb59b565e0bf35eb61ab5b59bac126c16abce4f0f025f5149d2a5445bcb44884fa14951069d2458327adbad660934aac49389309f2dc9ab320d3ac140dae1632d1562c4c123a2c424c6f58aa6ff5147ccd9635c1c6a258cb4163695e4a9054a3eff515dccdc717))
(checkedBlock 7 7 11 0xe3136c70a752858952cb3e8cb2fd1a13224d628166cbc26de632c3e8bf469396685fa34cd9aa9e5e1aa4c8e22657558ca419653aecbf18e1cd7e5389365ac51a1666594eb166cd68f1b2724e5c2196a59a91a1aea32bc6aa9c53a72a90d729d6255cd59b23)))))))
(br 135
(br 152
(br 60
(br 86
(br 147
(checkedBlock 6 6 10 0x18efb19eeb1e6b319e29de64cd237faec9983ced735a89431356396b8fbcca18cda0ccc5f6b723ae9510f348cbfaed047fa4743b28f317dad8f39b9bc99bfe9aab)
(br 154
(checkedBlock 7 7 11 0xb332c48d7626c52cc6a5063b7a6596ff286176ff7d8bb91a1c5d8a763bcc29e3628ea7638c728eb7bfd969f14326d8e18e9b1fe9198d4e46d212d7512d6b1c7df6ab065dbe5e3fe8e2c6eb3ce6e1064dcdc7fb2e969596532e86cf)
(checkedBlock 7 6 12 0x12b2367fd342aeb74b2363eccf32d565294b7fccc639fe7dd1c2ce2e31de622e65c6cc7528c74f8a526c4aeb2fb558b32acc6aea29afb63895aad3737a6d9f5108b2eccb1fe91a1c918bf26e6e6598d6232cc7528a39fec718e167b7d356525f5d0ef757fb2d3e3fc8b9fc7fbed561669b9741f665d756510665dd5560eecb4dbfd9f43)))
(br 76
(br 127
(checkedBlock 6 5 8 0x26cb509f3e9435ab2c32c9535d2632c93d6d3d9192d574318d729dc37599aec1635d3895d4f66a59d5d27a6728608f75999439eb5d36c3)
(checkedBlock 8 6 14 0x29c5fa4cc31deb314104d254a7b5d35c21966b94f33af8d70c75fa194b50e6a32cbf09777acc9ea9e460956693a711662461af6fa1bbc960c6b34e994598b3938b3a5a86266cb3cc49eb632e96b3378d70aab391936faab1265589f4d8759cc399e69b67845ceecd1474bc964f9f59626c4d8aea9b1777b2d6a2ac4da06935f94d282be8cfb5d756528ebeaca506bae129619e9baea825aeaf3561cdca18998a791bbc30e6e13eab29d9b35aa8bb22ecb2cc26d5661dac9ba5e3be2e9302ce5ea7b7cd69b1b))
(br 166
(checkedBlock 8 7 11 0x53a7c4aa4e36b31362ccea2fb274d52aab14e26e9b61861a6c779374d94f1b0514dbfd3e0de33a54a70b329cfe690935987f166ef4794e09a8729d36515587d976a72364dd867fa6c4394e4aaadc2b503f9751e4d88dacc658f32cdde8f11b4dcaa1df3337a6d9a1568f26c59812d969f30c2a8b377aad1e2067995639b854e85268cb1c2a726c32d3e45d26799868f0ef5f93612717658f325e9353c6c53816c63539963549b1cfab1)
(br 186
(checkedBlock 7 7 12 0xbab3246093a19c52aab0a7499172ad1e2ad3629cba05994eab91df446ddecd126619562ad66156e153c750ab1067956a78e8cb1c2a714e9f2ead432ca71335d94e65bfcbaa5063a6d563bd662cd6208329d56c712ac37085f987511665fbbc61b84ba1865f8c33843bb3d36b117e45c6b8a72b6bf9ec8efa48eca1aec309624c77c8ca2bf8eaace29d)
(checkedBlock 8 8 12 0x5952aab09aaca2feb25155a7426eca14e9315d8ba3cba18c9313e3191647526a714e1e667c766e575fe9b3e8c3156bf26d3ab12b252ea22cc4d8e2ab66848d62efaa9212dec6d6457d6b61976598b3294b54d89f206e12ac63bcc589e6cf53d463a2ac9aac426aafb0cb17fd44c6d6452853b3c38b0d3a48438d45637d9e8ef23a9b1267f8bb53b8470a943cd23778e2116a714e7fb2cfab114e50d3658899b848f94a9b6194b1864986355a0cb159a76ba85)))))
(br 90
(br 141
(checkedBlock 6 5 10 0x54495d6416653bbe469787794e87336bf550b729ea791d945888ba4d7e658bf9b94f0b1afd454f1d0bb1769f2ac47b0c56d36b7958cb17661a55fe1272f3fc49add4f4d)
(checkedBlock 8 7 13 0x14d2dc871621cd2a43cb4599234a8cd256821633348d4e67026cd2ad216862b50e215622159a2b52d0aa2c859338d249cdf4d4adf4b2826d625fbaca1956cb8e8619576b45d2fae92f16e33d1749956ad19e6197e99d36a233c5b9518ba8eeb19e8bb2c99947a1b0e5b3718653458d0d9612ba6a66bb30c679626189503ba163ab1a1b2ea24acfb25658a6c618a8caca6bed769524629b2ba88932643e9673f89924ceeb1a1b2e5aff1362ad5a4a8ab20d3221c10e63759861fd32bf28895265629d))
(br 150
(br 95
(checkedBlock 5 6 7 0x70a865bdad171267596f7dd1c6a94355d561aa55a54a18d5ab8d5ada65762a455ae2a3a66ab23)
(br 88
(checkedBlock 7 6 11 0x9bd34ba8a1dd5ff470c36b93630c759f6ad0ca9b9b84ccff39a6c2492b2e88f38b0d2a971321642a49a32a6449e9a4acb34cea29193350dfead3a8564eaad26449ca937d352a12614339a46bb4ab5ca195957e668f19a9b0932668f5488f3fb2ce2ab)
(br 74
(checkedBlock 7 6 9 0x286ff29438aaca1a468d8971fca96a851d261d6673792767b54c2b30d759e66a3871a8838aac30a9686264d51c48d8a6a6e866154b0ca38a8c8451e8654b55063bc91aa2356b2a6aa435ea2918fbac9c556bb)
(checkedBlock 8 7 12 0x639aaa91562ad865ba743ccbaccd8e2ac9b15f99a46835da944ccfb41879b1c499e641956bbadab432c4187f65a642ae9991b5552196ff106d518648c9b020aa49a835d8afa8e41598831f596995287fabe2becb2ecab91d3cadd1c7da369589bd5de7512d6afa8f4356c841f6d54196e136ab388558831f536b74c813a9f41c9c41adc558ab156835ba644c92620d6e49d56715688d856d06b36a8750ea831967155c8c4dcc73a8fb6ad1c0aa5144861a64fa3ad3552cd))))
(br 170
(br 102
(checkedBlock 7 7 13 0x12b48c5b956c70b32ae46958f32cdded50cf2dd8e14e59bac9abec2456f2b6a895adcbfc8c6b96665a575f04999d062c4ad3a8ad38838ac50a30251488a72468f93448dae9b955333555d8c24ce21f6c726a4293538aad623cc7db540c6832089a9b4e2ab4cc24598b3798c32468725e932dc995f9232dc59936658911c54f5f196538f39bcd5571b)
(br 86
(checkedBlock 7 5 11 0xc71e649cdc19e91aedaa57cbb7f87da7d8e8311b17663dae6a2d75167aac5d8f36385d98f1f67899aacff2eeafc6c4d4ff388ff41b1df687067cdccb3996632d261d67d9cc7db1d2e246659bc919962cd233f9547511e8526a4cd9e7155ac4558fb46d262ac55bad1b5b85bc6c3f8b74587f48aae46bf)
(checkedBlock 7 6 10 0x6d1deb30c31572336afc63951558b36aa3618691aac6d18e7d4394d236995faa42edfe0679eacdaa2a31d099328a944cf5561e67db1c9189b1526a8da831562a2f34cdaaa79eaed0ea50cb0efa69759192b6357d9aaac998eb1e68b18eab538a5a46ab46d6629c54ccca8a667165c750a26cff236cb31c24c7aa691b4cafcfab1)))
(br 160
(br 78
(checkedBlock 7 6 11 0x1e6a5ab77d27a5f859b34bf1e691a9ca3650144c6ad14eb730d0e20c650b716eab539365f5662b4a1a3eb3246558ab7da9cc6516686183f87f41a64c6515fd7414a49accc3246bf0bf28aae860cacd246bf5b8c318ea7255c375)
(br 86
(checkedBlock 7 5 10 0xab2fc575639abec27df65595d84c9c4597e254bfbab8432cc7528bb3edaa5b90955a4408b5b891a0c5ba6a6d55afc1dd6e0e69908520cc6ab9ab36c616f318eb5b8fb49d56cd2fca192fb7ab68bae8ff15f66aac6597ee112b47cee354ab53adeea51)
(checkedBlock 7 7 10 0x13d4aaec91afc31ca1aed0e15b979715be868b424618835b8bb166b76a88510a6d55dd67aa51aa0930ce6f1d47d8e66359b54c213663adc18d4ed508a29c65134a2ab1aa3556e2469594eb70a34355dd5222dc338a7ba8953a86314e5d5364d28aad32cd)))
(br 50
(br 190
(br 168
(checkedBlock 6 6 8 0x4bc2c575af85f966d597cf450d0a0ab53a156229d4b1d18645d7e9796b14361cf45bcbc59ac50a09b5897f1d1865995b5fc5eea9d)
(checkedBlock 7 6 11 0x19a1df1dba9235d69f650ab2fc77c8eea25f5b22c8fa5e56cefbaa769613655ac4cd29455848aad9a2ad4b750bf5492152a2c30cb7438b32dcab668c3156b326d6222e559c48b8c6995fa76875d25ea194f25e91d6c8b94b56ca5ab6ab91bbc245562cd322ad2f48d62528c32fd2345d3b431665d8b3122ab6682ea542cc539672355a1562528ab26c67acc539361df4b59adc4d841d2d66c34ed7eeb3d))
(checkedBlock 7 7 10 0xd593d1c57c9dba84854b7551eca2fc90a94276ea1568da9d0ab1a8c743cd5f15657d7723a792323f6b18f5fa58a584dac6675f09b29d625fdac59a0679cbea35d0afb5c12b75afcad8612bafd45761675f1635d54e45d674714e2640c4fe45a9566f325e2ecc30a72956eb3afcacb295fae8a50bb2ad22b7bac8dab3d))
(br 78
(checkedBlock 7 6 13 0x66a2424cc319aab6b8c71564f4d8cd5397e710c32ad7e8316221c12e339c5362b67b59ac4558b33d94ecdae88715a4d966b1a898d5445458627c398ce378bab3afdd67a4d0ef156835643355616655b35065fd76861568319e4dd862b4ab6396e9b1279187f41accbfa588307158a6cb325ea712f81afea2630fb419620e2b16197e8f)
(br 86
(checkedBlock 7 7 10 0x56c65ccc7dd3c45d23558ab3eccb7fd0c2dcaba683ed06d50c65bb1c2a873286cd31aad23630bac8e9ea5849afcffa19437da2c9196e384b7499351962ae6e4d54f4d7dc6c99a364cd5616e85484bfb58bb11639974ada1c3e8ab42ac5e640cf31e649bee5e2ac2ec7db1e9a8305db1d9e5b8730be18d966f55ac44996ebf0f3196635899e1cd032cd6e17f1b49cbd2351)
(checkedBlock 7 8 10 0x1975108f55935522a2cb196a71562acff478ab15691598c70ce38aad4e4d58a1459823ea2cb31ca68914cafd627d0fa0e2ab4c9522ac2ae474f0fb4d538cb20c890c72aebaba934b28891f69abac6d22cd)))))))))
(br 144
(br 155
(br 97
(checkedBlock 6 6 8 0x8b4ac529525584aac4b50955896b4367b2c589520f2714a8831f4714cafc4ad4b5594312eb16785a99b3950ea69b)
(br 121
(checkedBlock 7 6 10 0xfb498c7458b711633df6c74192706f2de831f14139bed56ad1825ad16317510e7558d82a2791275538b04b5ab6b775839d6c20d8e60dadf6a711d58850d5b13f6b33aac8f86d28299aaadd9a09fb7d555b28e4f12d409562ac58adcca59411edf55565513c96d829b)
(br 129
(checkedBlock 7 5 10 0xa70aebfd969f1f69316a9b23e54e86ab16d7f8acabb43588a1c5cab5f8b6abb431564cd556e8b0ab5f8932ac4bcfa45cab46b2d6231c4f48d42b2d4a2ac5b9568ba0d5b5112e3fd3e27cc627cb74189f17e4f94e6314e295aeb7458a9a0d433ed2629c14aa7a9cf429ea6ad5587d13e1f56e529b42dea65b4dae12caaaa642dc3c99c6fa9aad36c1)
(checkedBlock 8 6 11 0x3aca3a2e32e3614bb68539976daaaa32f14e56b3df693008e7358a6d9e132bf29c33c9939a6cd75b8b729cd7498498935ba6cd755831a9c136c153a4c398831fe9316a1e55a73538b107337926ad4db3c6081829333a6c39982a7b5aadf75309f2ac2b6daacb3df62fc51cc69b12e418b12dd36cf19e26cbf02be2edb510ce39d6ea6ab758930235c2674d88d4fd1c14a49ab6a21cc6ba4ebb170b112e49ab4e64db3d9743))))
(br 161
(br 85
(br 107
(checkedBlock 7 7 9 0x638be99eb610e1cd1230d2a57b789512a8312d4aa1d775f042a0c96a55761c45f27a9521c5295242a0eb72311621452ab50e1cc45acc39a6cce21421c4f5da942ecca334ce56cbb27a65062aa58a145f6b61cedecd2b621c27a2c93b6ab4e21e4318e6bb038aec7396a1c5f896aa4715d95ca08f26699d2b53)
(br 68
(checkedBlock 7 6 10 0x76a1cb725a17d4ac716a31cb752acc8d8975a87911a7352b2c32cae4f4814b8bb43a5431d0631c6395d962ddd6544848833cd764e0ef639965712e950cb2b8ef5b877996a56393ce632c8bb3c3c87352b1cbe1f6419cc529e417c3891a4f41aed0ead)
(br 44
(checkedBlock 7 6 12 0x850ea1e56a19c768b71fe3ac142acc76a3a1d5622dd6a9b09baa9161367f22c24d23b7a5cea2a26926d0a3ecef43877a1c63a6cf2ad136438a899d6a2b68226c5d9c65a17c9b3ca5426dda26ccb8e87519a7158819d268326d6a2fc5b98e9b4685ba6c8b0b7aa8b3ade306db3548cf2870c73a8ce4385f98cfe31c873ca3454d415b90e8ba4d5a1ccba8692349a197174999c46a1d2a55)
(checkedBlock 7 6 12 0x548d546932655f8872dc60b1c2150e2058e4d4d85aa04850a0a5a5f4c9d425cfe5b9171328318ecb31994548c1408812aa969d53231c1946325a5c5f532504a26742935662c44d906510be8d25a17d627512d3a817d7e5bd045bd54aa991064988d24c83106875d9a55a21c9ea149ea5ab10ae49cce9906721d266906699d3242a052b7916b6396dab821d2abf0e69ba98bb136c74d5f671))))
(br 141
(checkedBlock 4 5 7 0x14ac315f4d97e17659d7ddeb71264fd1d17)
(checkedBlock 8 7 11 0x30c398eb4a9523ac8b4cafc2dccf958b775acc23479678c36b852b04bf30d0e1cc8d07d6099a835ba6c2dd6661854a0d2624ca50e643ab51627cb724d362cd7614a7326a8727c20c9a9cc9b56b3df60a508e31a35369f1c235e2e9365b1c2568316e8b08b77bac3888d21cf224c968f2cf0e6b721d06bb568ad2ed7e22e95116991d64f49e98d2a9709f3f89f116f33adde2eb3d4b52a7909516ea52c8650b25687518d2a2b53341152568c14cd545766a2de463acbbafa8f2dbca0d66d5)))
(br 158
(br 106
(checkedBlock 7 6 10 0x2349548d56bf073a995f51d53758c1132bb2ae461168d2b6c179a9c4f8499575509f779e4825488b21454a0c1fd06779e54a0c6611a49a8c11e6beba964a8982a0891d7d755465a545753c9052a07daab0477cb4779e532b3)
(br 127
(checkedBlock 6 6 10 0x30cbb19e5dadc4ae065da9c4ac832461e696265510793fd7e5695618a92eb5f25b235db5c1ae93018d2a41a95ae53d4d76fb09b2354a5452d548174554ca547d2468d0f2234fbba9c562cb)
(checkedBlock 7 6 10 0x1358fd5d5b0bf32cd710a214fe294f2b3aba734b0a5254892b6a7a1425ca7779e5672302cca777dd6464d6ae033ddd660b7598856bddeeb23ad8a52122cd8357a5df43063e47d6e1328d11a710e647cfb38a557e1fc6710a52add6626c215522ec195525b9054a831364e552956b83ece2b1246c111a3ac8260a954f53)))
(br 149
(checkedBlock 7 7 9 0xb35cc6b89b35d6e46d676d0b7336aa594b2d55fe166b78d9750cd4d981add546058718753b36ab65a9ce46196e23eb71754ab5c62eda15b6dbaa9d560772dd76ad19a8fa9c10aa75bacdaa2dcab1aec31aecb16e2b4954b5aebb15154d36a7046a9cb7aa8ab6bd6dff41)
(br 167
(checkedBlock 7 7 11 0xab32c235968b23ab68adaab0418eb312641bfe962fca7b583c91aff658cb083b5c7cb355cd44d6a624dfefb096b86825945399659dbe6a32c2dd32b302c9af8b5583fd7655ab5c341bac8c6596616ab318659db4a9d56731b)
(checkedBlock 7 7 12 0x56c3febea7010e7155ab54f352a62648d838a4dfead9ad2c5993626c936b9393054e1e69aa9e361c2a70c153996937fcbc2db6b558bb083b5aade6296c3176234539076b5584cacca714e15abb3050e21d6eabadbce8218659841ace062b45da9cb379b54ad8a7aac6e8e0872ea737dd044d8c721c9b1824da9d5626c4d8a739aadf612a4ddb46394eab8dcd6a71f))))))
(br 150
(br 88
(br 56
(br 168
(checkedBlock 7 6 10 0x4392b39aec2ad8e1567321d76fb1766187faecab256c3a78c31263fc99a86ab4aaece6d71ae5b89512abb4fa6c2ae6e1573710e15d5743a991753ca39568b9ce3618ca9a4ca1aadf6bf1364f8734691b4ad3728f433189f3fcc33a88da4c5ad1e49cce2e24c9523556cb)
(br 172
(checkedBlock 6 6 10 0x35c9b5589b61c7c2b71b0e65d50e618e14dd4e3f470d711e4f956cbaf8cb1ae24d97337092b3ec48edecb9ad3c32ebf3d09723ca9aae6a25c23e36959f623c9f24d96571ae24d9630cc14dccdc337)
(br 184
(checkedBlock 7 6 11 0x2fc9b23dd67dd4c1f7631962dd376b1f68da3e6e3ec39a343edc2bf1f624d1acbaad1c4da4e2dc47b2ebf3d09330c46aec39aaea69183b89e31a748d28e24d762356e7327d3607595d8609d263ad6f531261178b61d1c18dd64597655c46b5d57235f87f87f55c8c31b1646d1d9743)
(checkedBlock 7 6 10 0x26b4717648d9654dae32c658875d956d7af91b1c2fb32e8f4f155133aadae3a9a89356d33a9875afc7987d70a6ccb196fba3cdc658cba3abf3d17e658ab6b8ff4cc5d997839a8932ed6f0d7559262fd6f5ba987093e9b2fc9b98e7fb2e8f43))))
(br 44
(br 168
(checkedBlock 7 6 10 0x24cbf13e4eacc5591b2765e9b2a64ce5ead2674d0ab478eb5f87d8b779a2c7da4c49a6aab568b3b0537370e65997e1747b1cd763ecab136558fb39b3cbb568b312626cc6fb16621c674da7d829528e9ba56a196b9992b4dc3fd1e45c7949b8424dfe1cd4d9b943a39fc51cc651d1749a37062b4932c7372cebe893638937fd0e5ecb)
(checkedBlock 7 7 10 0x29e54e877514faf9559a89aa54a3aa69a9e48da1ab45b9362fcf32ac4e94a3ea4c52a6e6e1e4499f43c89352cd4568fa9b6589ba87354ab04095a6cb3afcf43985d60a9b434a8af83faae46a39477fd0d962ac75afc39a86cb0eb5f93665c766f71))
(br 188
(checkedBlock 8 7 11 0x15659a6432a6c49d32bb08b11639a355a48c48d0e55d0d7e22c9d28e99598a6d445bd0d364d03b91e7f2e83bd0cca2d43b9745a8ba8f1564d0c147936654088b1559a87f1fe77a1a649b0aba1a3cea26c4f9263fd364cd2b47d44639ff433e8ab0c64ccee9b23c266ab3526618d2751126559ff4346b2c2369e3fcab9e8246ab4ccf54d9394d29b4f9a87b126618cb30ccf39dac8f98c4adfe23f4745e3641a886513229a49264aa3a94d40aad1b09ba8bfe8695)
(br 32
(checkedBlock 7 8 10 0x1531560eaab478eb3ed27370eb2aea6950ad23cea17efb246a6b2cfa2b49ba3c458939b94f12737659f6b2e102ea3e9a12e47ab4ea2fcb3116498eb24cf30fec347cdc4f863498c126f4d47b2cfa0ba7f0eb3ed1b54cfead5352b51)
(checkedBlock 7 6 10 0x1d6bf1265db5c2568ea6becb4a9ab3196274754d826e6f6932854d37ac9d55a24c9b0bf8da643ed262b4196e2994dcdc5666e29ea6da666cb3eb8425c9b274ca1752a0eb3ec9b9bd4d1d3e8752b663a6e7d13695a68a39e74f1d624d9622c7324df626e673726ea68bb2cc9ba9cad5b51)))))
(br 96
(br 74
(checkedBlock 7 5 12 0x478ceb326cc6991764db3c4d976870d775a862cde629ebb32e6a4dcff4da4c8f951a183face7ac319e7982fcd7a1bed2609331a95960771fcf2a55d831a643fa4d6614acb11b3facd8621c3fe86932041356a992be439e6a54ddbc0827f598411962edde5952820dd65dd0d0e3ec266cf43205369f)
(br 95
(checkedBlock 6 6 10 0x5da1c1f75350cc632c832ee460ef919ed669901c5ab471c3537d8b31c456b8636930998d84dcfa991664393750cc69d75adca1a2e1064995cb721c56b86a610620cae339941c4fe43a7646ab)
(checkedBlock 7 7 13 0x458fb49b5c27c935684bb854acb09f2b69d3f8cb31acc24c9f65966204a54d8d708b52818ceea54f8a549b2c568afb2cf352a6c3553eb3a88d55042ad963ccab4da967a294ad196e1156ef1c6b2790bb106ab8f8ab778eb15abb6b8f313b330eb52d4c236f3ad8b38f3b7d66665651ba9c7c2b46525ea39b6da54d0638d0d3687)))
(br 112
(checkedBlock 7 7 10 0x31d7611238aae46d70c755899871a9a6d86246a511e38a6c7987799a461128315671a9ab5771f08f0ba891c43a8da1cca9a0d1251c55d4ce2ad5dbec7d8fb4d8ad65cbca991f918fb04996e594dc6d6a1871b041b4a655232c48d0ebb1f616636930b24d4918fb47ea75938aad5abf)
(br 160
(br 40
(checkedBlock 7 6 9 0x2ac9b5bb340f2c7418a1b1d3626d6e3344c9e424e8966a0d669d15633536335de286ab65ad45d9f62a6ab8f823556bbad8c732e5e20c7da4c41aac24c659ccee2ad069913e778eb5ba244c84ad5b6aacd3e559e59aad)
(checkedBlock 7 6 11 0x294c309b03a933434da55862562667a955d84da94b516b4365bfc5f88b9e497a643ccfe49d4324efb24f2b31a5566d518623eb766854e3ec34a8b51334b93350cfb66aad960f35b32c25d869512a24eab2a64acfb6aa54820e625b548f0eba1a5619743b798d12cd598ab3ecadaa691c7c1d6594e8b5a69325d49955d0d7e81))
(checkedBlock 7 6 12 0x4e94a2dc1aa79adacc5289724d6acb978a518630cc625d5667a9a33ca1a56636aacc11aab478a1aa695b3cc331867caccba6ad52a1f69d1436583ed1b499656b4d3557e18e6bb0cb705ad538f953a1b0d56bf11b3ed8e618d75d849aacc34a8a9953a1aac1d5178db0d7ea91355589321c43aad7627c99976ab1e67d8fb1e62aea71f5da1eb231c63b2e5e10efb2dc9aaa654e86ab5fab4e351)))))
(br 154
(br 56
(br 168
(checkedBlock 7 8 11 0xfb3cc2fd571d1e623e373719e35d8609b7db3c2edf62edaeab568b11335d98767156d776cac5fc2ac7326d625db3d1a15355c76cf1f2565f86597f2f7d8c3039a9ea6ab26e53bce3e23f030ab30ebf2b3cd1f3d0a7768ed2fd520a7236cb8ea14499565d8e665893126a707355926cb42a356246cfb0fb49956bf10e4ac9b3ec31b2d3e31c5db559e1974b559e421ccf399261f68da57632d73355ac55b55)
(checkedBlock 7 6 10 0x56b0453d1a23695d8eaa1da54c97a376356d55821aa2fc7da1d575570d6451e6e5646691b4ee0e862b491b351d15b1baa91b1ae2ad1f1d2db2b09db6d0c54c679fe55e0d5b552661569da1cf5823ed1d46c35d5635d862ecfb56cac1fe3ed56b1246bf56d5425430cab6b936b14e841956c12367f89555b2c46d0ebb246bf56d0dc369))
(br 44
(br 88
(checkedBlock 7 6 8 0x59b3c4699b4d2869591d9ba36237370c63cd0d3aad07b1e443a547a4ac77d0c618bf26d57374eb049593d328bf07b2aaed1a23655afc33ce649956ad9b91d1378d87f0ce911e556ad11e499560ceab2574d2aa359751)
(br 96
(checkedBlock 7 6 10 0x8b2cccb0ab5693611eab778a52869d06d528ab4ecf506871964f94355937156b332c55a6eada88cb11d42acca51964d8ef286cb5284bb2d56ad0ab52855a15673db49e42b50e236ad2369d4983ae6e571068724e43c8d56bf13e3c89598d3a176871364994a4fd0432c9b27d4a795694113b5113a2949f0beb36ada67a95)
(checkedBlock 7 6 12 0x27c354f28daac2568247d235f8a5a7a8317f4159a742544aa7b4161879254559aa256a33d5da942ad962ad7e24c5f91b66aac6597e8d1761e643aed4a2359e50c65ccd56790ab4a84ccf2ab6588f95550e46ab5fd042ad764dd7e33c33d2a1e4d7a5aad97514884ab2c5d8fb46d262a29155afdc2ad)))
(br 188
(br 74
(checkedBlock 7 6 11 0x11f4f4a68c146c6bacf5395848ab49d15a1fc4b9ccba2ad0ab11c212f2b46cc6c11c2236995889d609968769030aec5f17e658495d9cc33c25657398eebb569325558a3409d31acc61176916a8cd4c8bf154215966915691568d5092ad10224a758341)
(br 88
(checkedBlock 7 6 10 0xbf11abb13e91a36b31362148d47855153959bc26ea6469d55aab075558ab428910ea2ad0a489442ad0a0feab3ad555a29ea1c74ca31c50d8e2866755d8c51eaa51e871b12631e675146b2c7d839a455a328a9a36650672687f32aad0a2ac1dc8b65c8c930c72c6a8d4df648d9632ccd8d98d1aa7)
(br 86
(checkedBlock 7 7 9 0x19b4317e97d44978552757e0aa832759a9906922d1b438fb46c7da36930daab5fb84559065d8a719e46b2e5e555231aa55636930da348a2ab5f85593b4166a443b91b08f368ea1fca1a3e8323cd2ab5f841aeca08bb17f1bb4d0c5d9571f10a3ad550ec1)
(checkedBlock 7 6 11 0x29e462866d8dafc8d88d418a8a354e234385568da657ea91365594e23d8650566354ab1434cd057e9d015435d066594e4d55a6448a7682cd166538a72e84caccea2ac46c53c7c4194f2355afcda29c55cf45992f1e655cf54e414292b50c8317e9ea9d3ac1))))
(checkedBlock 0 2 0 0x0))))
(br 142
(br 88
(checkedBlock 8 7 12 0x1de2ac7988155a9ea2176ef0851e556a723648c91d548f55b2e9f332b21563fd3733a880f28f5dd65de1561f56a4cd1546d6424d1a55849a34ff97d459743091d0d564d8ab14355aedde26ceb11622ce211a4d1947142aad4e0e285286a8bfd973d032c9b4791b469669a3ccc1d0c79a86c11265bc6eaa14e52cc347bcc3ccc3aac6c5b98677bac2dc9330cf346eaa1e47d1223c8c13e91a59a6a6c6194d498c1998a3d5636cbb48eb23699b2cf307938d0eb337)
(checkedBlock 7 6 11 0x9ba9ca1acc5a85a88d63d0ea2cb09b2b4c30ab568c306daaaad36c19b8599374daae7a4f5370ad15aab38d0eb20ab15ac7a7ccc31ccf4d9672f0c34e84d89b5394aab60cf6a279032d27590933accb97d46862ac26e06618b77585bd2d4354c20c7160c8d569d9e860d6409b6098d6e182564e76b14f5355bacb5ad21868f50eb22acc3aac6e6ebf))
(br 138
(br 160
(br 96
(checkedBlock 6 6 8 0x2ccbf0c7599647d8d750cfb7fa542ce5e26d7eed24e3ed3e3ec3eeea5952810f233c8eabf55ab45b91e26d562ac4d9654a29452a3d2b3d)
(checkedBlock 8 7 11 0x54e4699cf54f18e137535b96b48d3316f5355c7c759f6558ad294488a691a952caad974307f8e155b2d2a26448ab57e2aab31f665bfc9994f50e4eab0cb4f9563ec5bd55333766d8c568ef9e82ed56952fe864dc2b5965fd0e5e8b15915550e67752eb3d5d93d6189924e187375f8a1cde5f4d5a855ccc4f96655c9c5a9668916655dd49966832d3f371762ea9f65bfc234b20ffa1ccca7877dd6872317f2728aad5a79))
(checkedBlock 8 7 13 0x384b116f2b047a1495234165567958863ac463b06b33308d65cbc669c20b2795882c4fa126fb4ab06e33705555723ba82dcba46dd54a1c41971757dfe5d535590fa4dd1ab184a964669c4958ab919941c6464ad1e8dbadc5622b25654a8f14aab60cf425ec74695a09b2cca1871a9aacca46a459a29c46a5470cbd164f4d72cc9e832a6c5392f17b54d4b334d9f455ab6aa2ac9b5aa1c5b47098626cfb7f9034d5aa558339))
(br 160
(checkedBlock 8 8 12 0x55cf50a5b4a54e92ac105b956cd4c9231565bcad275690425f4d11e55cf50a26e9f4f52a25f5d18623cab60cf54a17f5b17f3712b0fb93df5833d17e16e55cad836d4e8932dc2dd664ad7665c5c5bbcc638bf758c77d9235da1c7799649c46c8d7eab04da7d2a4397e2fd56c1569644f5862cccb0b38b9573d52893aad5a30ca194331df72723e2b687234389eaac294c29eb0c49c8d6aaed2a32cb70c7354f2b3978ad1e6b715a2dcb2c9daa144811f695b56ea09f2de872316f2b13f2741acd9a89)
(checkedBlock 6 9 9 0x2b33723e2f35710b7595d4c51d17257534783acfb97df495da53a256ed2742ca9556c11962fc619175f9c53a5d54d0bb30cba3e879cdcab429049b9379789b30cbba99c56351))))))))
(br 125
(br 138
(br 147
(br 163
(checkedBlock 6 5 8 0x2c2c1334bf29a3234d4f6e24b46469b1bb48c8d365227a7113e2fcad49c946686098c9f9ea9ec2b1)
(checkedBlock 8 7 10 0x2fcad5142b64a12abb14a46a9ed74117633495be8c12fc4ab35034d29e29c41b1c5693d27d2ac116155b368231cb51563e91b4ab044ab346387db093d5391b4aac69af314d608c11834d4f84995666d0466d342ad9a20d8f435696353576ff14e5593e2ad9a2fc2b50ebb1e65845f99a7f55acc2b6429fa78bf13f43aecab15a5da7e862b74304f9f5621f4cd2fc53aed320f2a70f28303e98d4ec1528a714ebb156bf46d867b23))
(br 161
(br 88
(checkedBlock 8 6 11 0x15d9b855b1c558ab459265715a87a985a8a3b2d1b4d9484aab5252a64a5fe1fed719a56cde464a52d25aad5368e7fb49649193648dae4cd2303c91aad94bfc0f2ad116baa365299d1d9627c4fa6c26cea32d234689327cfad70551f43f9164b9d6aa196571969f1566599e633c8c708b2bb2d1aad9bd842fb4f1375590f53307479687326cab24c872aaaec8e424849ba7b23b092b10e4f957234cc2ee473f2c28dd1eb21f427ebb35c9f9af6db0a342ea8b0c67907908e43a2d1b6db0ab65271)
(checkedBlock 8 7 13 0x234535293c9295351aad15a53446ce556cd17e2fd6a02aceacdaa91a59cbf94ab4e3610912555628c468ab9eaed4a32c20d0ec73fc6b96f1324393e55dd69ea3c8c4f9566399b3756d045d863ab59e177234f8cb246ad1c4c398eb6a355613eb50a55599e57646ad9b846aec27dc64389f4dad4ba923aa82359f29b6ab67f2104792e25d26ad678ad31c79a547f9e69b52852b2c5a94a9b27a51d4d5065a951feac8c790ab53e0e33d2fca794a5fab556c1))
(br 175
(br 70
(checkedBlock 8 6 13 0x6394e5f8c714ecd9cc6c9ca9a0bb4aac6b21ae569c435d5e83b0856b1c2ac6babd9a711ae2458e2acaf66a0c21ec25898e0e359485760da31cc6ff66a9eaa29cd70f3539aeb11064a8b16b85599c9153aee7b33161998bfa28a3ab44fd4738afcba8cd9cb5cac93f9093f5f85598d9aa7aa8ab162a70b16b89153aec588b1b0afe7b230b15d855aedae26caf1c655aec8d956cd53cac9089b2c2569cd6248455ac58e28ca726c578af41b3ca0ac20d7b0a728147aad9b37)
(checkedBlock 7 7 13 0xa38cd9c8f31e74792c6c3368a33456982c714a66b5d062945a962609f42c6b218dfe19c631b4319e54aad156cd538bed845696a27d82304ad58d1e4a2ec3fcfab12b25293ec19eccc94860a7cb133529a3cac9984cccf2131839b053e14a1e452c855ac12a6819550e2af40b3556102af06f6687515e511e642ad13e1455a4f4fac10f22c6a99f4ad39ac59f37))
(checkedBlock 7 6 10 0xa521ea71f12610249d345ad65e67f867a9c52b1ea73f19e3fe9a1212b58224c671bd9aab0af66839a356225ab19cc235272156b3ea73704cb352219aad19a81b083ce5aa50f2ad6081bcb2388cf21cf2ad1947989539a349486327e6e2344b38a656347))))
(br 132
(br 147
(br 121
(checkedBlock 7 6 10 0x772ac4a89e9c526af0a096598b552ab30418e2ab4e9215294d2a3355041e556cd135a8a8650e832156853a4b4724a1f54f4d58b1ca188313ab0a9ca6a568209559d1e5a20cb3093295c6950b0a64c64994aa79eb049686f21d5a51c59a941e4b1a3ab64a4d5412972d0f246d353d4a941535474f54ebb)
(checkedBlock 7 7 12 0x17e9d256cd0e64fab6a3352ba5959b4117e5442fcd6b19ad346097618d7f3d19a15a955d83192ab109e31a9d7e4948319aa75992518e711833d4fd1c4f8ad1aaa7304568631cd4e6bafd2657492d854d4a4b0a65672f0ab5f8a329cb3286ab157416695b53e6a2d34f09fb4d6e5a2cca329c9bac453887286635da94419769f2821769fa1aaebb23))
(br 70
(br 88
(checkedBlock 7 6 11 0x2fd3713728f514f54d79a9c5da54a1a8e1dc639bc4a8ee9589e7312b5398ebe25c7325a242739aaec3e9553ca9d372bab431ccf5693f5d8a726e67ab429e7e9bc8c3cd9e5b68e5b68729aa9532e323137a9a5ea3db65a23ebb9e9590e66399f55246bb9a84dce7350cf5693f2573d5d91b4de6a26ecf19af397c84af8730c63daa8d707aaf28f75b6ca6a271)
(checkedBlock 7 6 12 0x13755cacd72468dbcc8f8cd4866e252969c42a33755857e6eab3ce829a896cdc33edb3f1519b8cf9fcd4e32156b1c6794e4a4a8cd41c55a53c863607125b2156b3e3e15a38d6453d5a5554f2191aec24e5e15b4729e46145389ae53c8d56bf))
(br 77
(br 163
(checkedBlock 6 6 10 0x4d45d89f13e633cd4f2b19a4d55a2c4bf3354f5519a63cdc6097e59856953588b12b54e732cc075989e52d569828367c7c13ead2944e8ad5dac4f218258de458db65b25)
(checkedBlock 7 9 11 0x8d92160976f3162cf0791c441a1d8e20ca5d343990e6394f5367c7c9091f66852cf456c843cb1c29d6f398409ce42cdaf8c113590ab53e242c179890b040eb2d1e642ad12b5784cc855acd2be125239d431ab6a657de6b167cdc9e99a29cb3678acac4b38939bb34b393d5388d93f6f9bb05e65849f2529b88119a6553ac4399825fa4daf2f))
(br 154
(br 56
(checkedBlock 7 6 10 0x97d749e88dac59a46d5b55053a659a2c424cab6bafd3a46d5b7d17e2c45f6beab668438735593e7909fafd555b5112d5553212abb12fb689bcbd9ad75898d26f5d079a7cab2fecf9bd44ac8f34bedb2d1299189914e8727c938d89924c63a7c20d8e35c5eebe7365aac75926cf9bd555b21)
(checkedBlock 7 6 12 0x27cb16bc8c2b431d5a53ac443afe37470cd5394b0f34f8cb5599e18e9f0cb3caaccf20c84a5a455a133630ab27ef60e6adbed7c5690563371961e4cb568b6d3d6646d7f2f17e31ca78d8bfd0d259186689519aa758c6e8e2548da9cb38735391ba3acccb1aebf9789d0399e6422a2791323cc84679569165ab44e86599e539e55a20ac66e63))
(br 161
(checkedBlock 8 5 12 0x4dc2429f9bbcc5d890cdd3e112568ad52cdd575f1965fcbc13e41ab58e46d76236935fd1ca799620cbfa38cd32e6e12d94a6eb113760a7daf2314611ba3a468724a1965fca6aa4be5a93568bb1299791ba388db3471d752d91a1c2ee8e7985d55d0f36d97c84276db296ba4d62304495624952d6092d255774715a2aaad2d2276e32d608d55dc8d3e4c5210da4e95b291d6486b337252252ad336aa4a65a334336df5d9bc8d5671)
(checkedBlock 6 7 11 0x11b09d2b58f1f19a27c1cccb9092166aaca9926cf569532375f53563370bf0bf38ab45f94eb18dd1c27566194beca4534fa274f3389e5623546a8b3a39e55b2f))))))
(br 141
(br 127
(checkedBlock 8 7 12 0x24c286cd93aac5b470cb41cc9358cd68e52e4ebb10e15b60d7f438c743459350e34355b1c05f49a1d764b53915599c858e9b027caba198d8e047cb6a6732866316a4d52d5895a3385688b58cd470a6b5326a5c58396d0cae93a3b2c2a35f908cd9a9214d4c615ab10288b51447931ab5363344daeca98adafb1c94a4d1b2115a24c3888d21ca23cab6420aead588ab2340e2ad245566366cd6aa15f4d6a618c3ccd6aaad53662a7)
(checkedBlock 7 8 11 0x909ac9b2c64855acb2c2256aa9aea2cd9acdc658569369ac7d8e0631cd5b3553d4c6594e2b4a719614f555694515a53d553566aae6f2316f9b887304ac951b5cac9a90e3053f5553cbc16229d5a876582b56214ead43b2c598b323c9b126a70cb29ec28758b366b47))
(br 144
(checkedBlock 7 9 11 0x13315a14a9b60cdc136c18f8c73343994a4db066e31c60cde72266304c7a0a6b1f0fe26c9337935182a524cce0da9318c6753cdd5b531664d55a52c53d4ca996653d5356cd63ecf1ae32d0e4f865a5d5615a70abecb27aaeb066f23196608b514ab6b067216653b36561bc49a9c5fa864989367db44f8c149cdc24d4e43b8d5b2f)
(checkedBlock 7 6 10 0x5397e8710e3054e4d4e1598b1cd57f231559ba9e4e45fcd6c614d66cc53514f3d13526aa76697e60d5492a6258e6aada9aac5895a2ac418ab56a9c51d3ab31062c54e15a9129620e8e9d59ca5c22443cac41c5224184b94eeb58ab4569514eace6acf)))))
(br 95
(br 139
(br 145
(br 93
(checkedBlock 8 6 11 0x76ac4e102a6ab4ab5eff3d12daf8952443f8713785741a64ab1092ad0687bfcc44c52211b7088393cc53249d1a0732367ad74c55625a2c4a99eb5c549415691b5acc50f5b02b7754ccb5c31f0a29cd2a2c4938e74507358cf51a0ff27106d74c8489fc8b0e28d09eabb7f3fc9c7311a5d52a41b5d562347691ab113d1c52a1c51aab27a7684a8e2358951c487454f51a99159584a0963698a8584f2a091b15ba84893224e4712ce2e3aeab50f43)
(br 107
(checkedBlock 6 7 9 0x5845853b251414e89ea829d5b89925a9d61d6c2344ac852d49e7a2349d49e824b53d28325a58adc9c3692a4a4e22189d41d2e86ab)
(checkedBlock 8 7 11 0xa31458dacca0a6e8f89d28acd98aac26586245660c61d50eb11524e896ac498aa4aed0ceac3095708754c82648e756183ea0d6eb3458579868b1622c5228713257892a632d54a0d9747161929411414eadeb6092da6868713248ace3652d4116eb34dc4b68e386833116e5750f434593711b70cc4519162bae31755a5171b43d0d9622b37121aeae34326ea1a3e1d6522a650eaf2924296d6efe26e6b1df5bb1d0556ad)))
(br 141
(checkedBlock 7 7 10 0xbbad893a4e8eb308f12abfd64ada4d760b3bfd645d91f79a3cb4b1aa612a4c90e49aeeb7310c30ad5aa4e425664a12363949518ed0ca8951988b732c5bb8c16f4339aac2be7e5451e935694d8e8c30b4b0d162c527431262d31d61a3e8f37)
(br 129
(checkedBlock 7 7 9 0x8fa8649543b1aaccb1410bf512862a2a1d8d5a73558ab5447365cdc4dd43948932ac47c96b7929214a45b9562cd4349c955a4dc9ec845366f2904ea058649894994ad2756f256b92913fb696da8c7c2c652197292ad1a30d3b3d27aa88cb94d0e3b4b)
(checkedBlock 8 7 11 0x584a3da4a3d04469522644c926b50be49aa28d8e84ca1d760bb15d1a732ac76a1ca0887a5a4d5b2116226494a1c418913992943aaca0a4d5b0914d9888d6b87335c2dc8d39ab68615ab19aea1aacadade2a0e6ad05696b5da1c742ac9354ef6d790836a646b97695176b528e5aa34ad92755a7490a4e49c546435b37877a871508da9a872124aa1c9d5613a1bd22ab5bab6820e256aac23d621c556262ad2a4b143aec58986cb0ab21d5a1bc875d839ac5516b82a50ebb14143ab45496ed790d6e5ae3))))
(br 129
(br 145
(checkedBlock 8 6 12 0x55c9ec7c47c4188333d55573710e6ba9e494eb9e83ad32618910e2425222421cec26b33a35575535e6f5f23e47c32ceb4cd566e6b822d524a9411c53a751ae99618a72b475b5d0e0aeac679a7a9c5cd7f989638f8c111a18c439b55aa7aad5c29cf22b4abac31fb188d1da468811c42a9059a990714691b66a4453ab6ab3755cd4a0a7e12243dbe624fe7a6b883244569060e6ad08daaa0eaf411074b8f82aa73489aeeb15a8b262107315688b076910912659a2455a17d1a83aaaae6eb7)
(br 151
(checkedBlock 7 7 11 0x26c92a874b1154c94326e533726e1fdd650c94cdd1624b4124b5f28298a644f4546fa9ecdf22b6ca522b70eb14e8b32d5a2428dab52646c4dc7c3062a47d1b949cc758938d91645494a631b2429888b949c4e6ad5bd54538a8d3e9650c4dc7d290b5408ad2d6524cd556f1d)
(br 91
(checkedBlock 7 6 12 0x2865551b9894350451a364dd7e4b3f0489cd43b584188da4483438e6ab033a9d3211c73488835aa6ea609948899234732d5075311a334609b48d4884ea1c4891a7356aae821571d11d24537251ae26c2db8b2dcfea683a5c7c4a53a073488674c93f41a6caa8e6ab16a26d3247c38d55222ac8b56c54398994d8949f4996b839a2d5b21a9884a44ab26c4dc94758ab20eaa26daf2146ebf37)
(checkedBlock 7 8 11 0x13110e0de43a0e822433508d63a0c2641b47166a443990ead9aa9eab1f2aaa18992343f926ad9097726c569ce3e07376890d0e6aad122568992b41cd5a8d908ad0739aa363755afcdc9289509ba5a763e0d67f23e9d0d645aa43e8afc953a9b9b8496971f020552d7928970caa9098c95ae9d38cfe3ac3))))
(br 141
(br 138
(checkedBlock 8 8 12 0x4dcb318f4330c609024c8e350d1a2cd5a50c2b6aae32cd22b714f5b96996d4c24e3a9b85390f5308e9f48d2b5de9304cacea6b7aacbc53d6e939595567e4fc43c9e865142dd222dd1a16e6b16e8b4c858ae2b0a3557559bc8c255255996156686116b711e930a69f562c39b857c54d1e59db56247c3aacdc3590932656653c4aacd4358da4618c38fdc65a0933ea6c22e4649a341367d58b0c48902264912b5162b4910fa9959adeab47)
(checkedBlock 7 8 13 0x26e9314e59c8c25e9bd1531534a247c59d3d4394adc57c59c8d3a4a51aab12622cb391894a6b6926a94a36da127372369b4716e26eb73e8b146d5451ca2c8d1abb26a4d6aa11a236ab47498555274713150e6a51eab23439292528d0e21b52224c7322d1b555b93702448d5bd0ddf5f28693935117559bc8d56ad))
(br 138
(checkedBlock 8 6 12 0xad15626ea1aaea615a4cd04a1aa6b196bac050522b756d4d562872f51dd71f0875588d2456e2c4a282bce263aa84198cd7b0cdd27048ab64a23435a6439a446ba043e98c4882891b5556a2e6eb70ab398b72acfe156ad51c4aaed0e2ac56a1cc62dc5596f370ab1c6ad43855ab56f5715a4a5634745d0dd60952668e7b13229f295b9c68b28e9b8ad51d0ecb022e6f551174358baca2a822367a236aa117438e9272eb554dcac8874deab4356aaddf23)
(checkedBlock 7 7 11 0x15650c50cc659ac4ab30dd71f0bba1855cc7551ae55e62aa8d75566f35132495225551a49531125358eed74e8a7131389232511a26491a088b244991568daacdd5ab715606322ce28d26a2be8735e5a9558896aba8b094adceed74e88b12e4598c496de2ae8b71a1c16e43d5d16ab56d0dd723)))))
(br 90
(br 139
(br 101
(br 119
(checkedBlock 7 6 10 0x12b1622acb1a6cdca38ab21c56b068741047abd631d23a58541528bb475632513346c91956af9b847526558aba09cc2ad5a87a1c84a388f5c4a38aba5c866e566572d1239094199a36256ab146a51764cc5d666832a6bb37a665b31)
(checkedBlock 7 7 11 0x12d47a545456d90ab41656290c7439859318e31cd2e55929504a0cb412a66965024740df67719672bcc72d58d451f2b176568ab2c4a8a8cb22c25915b418a8b15463a2c2a09cc48c895d8ab56a1e4343143908a50898eaaca1835c766e931254756298a3e3648495c744c5214195b37a8856a4b2115a95d445dac4529477f87d1dc83618ada8cc65aa9))
(br 89
(br 165
(checkedBlock 6 6 8 0x1211c3290e1ba9d72d2362b6ab798529fc5d9de528ed0c418a89c35b948792045c6375b2a28317193855c6ea29596cac5d88ea3d5649ce167921102a91260967947b85861e4518891dc7f3caed4b25)
(checkedBlock 7 6 10 0x495314848d9598a8bed8456d565dd7643431462ec8d977431da5dd6e4227d2b13f3166d1470870d6c8dd1e4254475d1e3e17628b5b145adaee4627c4fbbdd757988c124f31153ac89f6095940d4498881a8b36572d0ef4f8204fec379856c8498a86cd55866bbdd614a70cb42059b279582e90a0e65d4aa7c8a86f93873908ef11ee196a641fc832ea957741))
(br 86
(checkedBlock 7 6 11 0x1311de23e6e9326ea311eab121a191f4ddd6cf10e23dde11f4312d8fa1dc22362dd2371d0c418992dc99aac2aeb6a9a672d39c7e4238c50d1e2ddc7250a9348549a6b2132e390a0c8f82ecb51e9598aec11e834f823dc33750d264dd4321c4194b479e556c1)
(checkedBlock 7 7 10 0x11f23ceb09b9ade6a32ac90810d3e559ce821e6731332108f0ba734f8834983b69a9955cc65abb15612d79846e87378ec842a64a9085d106a996a55861564c56f2d0969a5465052d5581ad1b414cc843c91a58a3c1328da09250594f974478eeb196a5576e3))))
(br 138
(br 155
(checkedBlock 7 7 11 0xab0f23eb0cb21653e9b0ef1363bd1f2b2cb2c2dd36719562b59e1deab33c58858aac631262c55667a1bfd97670b77184fd84568b3534d99e1625919e2c4932b92f43126ef65cbc265065689b2ad3e0f226cfa9f588a340b3430e562352b474ad12b1de46ce52aaf20695a3a2143c9a55ac15586f19ca99535b8ad47454d83557fb8c1565b95b5360c0d364bc166aaff50c918af55bbd9721)
(br 145
(checkedBlock 7 6 10 0x30460a0c11a954b8ab2ee4e07d41c856ee31d6254b7718eb5188755bbc8d9de20c957091b3bc4192ae133877aad2e0bb3da64ab1568da7c558ab46d3f4393acc3392e18d0e51c90aac55a1ddecb10e4f9562366314a4fbcc8d9d6872b2ab7791b2f232ec27d0b0b36bf5547d1a2043495640a3427d62609f4305571f5b8b32ac46aedc2a7)
(checkedBlock 8 6 11 0x1252c94365ac49587fb2ce3b3865881265df551036d978cb27eb2c11fe4ad478d892ac4972c827e372f59b8492a661664d89b53997031665393626ddef3978eb3cc2acbb156cd79d3e4e3fc718f3599033cd3665cbc27d0619af3558b72acf34857727a19431323351a33502f31865dd4c255e6618bb0da9b2b4133531e64cdae42835bb8c2068d49ed607960ab4bba98ef2ba306ce66c9c2056e8d79aae3f41)))
(br 129
(br 142
(checkedBlock 6 6 10 0xa7a8eb329c3b92ecb19e5b91f1ff2b5594747c1acb23cb05364ac67cbd664c44e966e112e4d96ec141857d36c3126cf03eac536b79288f0cf3fece19e28cb194bfe867725d974b)
(br 144
(checkedBlock 7 6 11 0x11f4ad47133374db0c4a6da4dc4dd1d06cb26221d562ad9ead0cb29e9e28e9b2cc4bd1f49536b732e9629c2dcab266aa9b30c61956cb9bc6c5389b9fe9f2369ba4c4194eab5688f9b47d5b8ff2a6ab0294dab71fe772cd04554278a73cd768e1bcb72b6a627c7d0851e4b6964c627d32ed126ad3bcdd36c1)
(checkedBlock 7 7 10 0x5bcdc9b883a5b8429c3cb86c75516e54d56618959e656dd539a0db408755936ad20d6e1074d2b5c33119e4dd4179891aacb756c9410f476594e2dc9b8872de96c113e79ac64a53c5bd2c29e465554d97cde631b)))
(checkedBlock 8 7 13 0x1375109b58d1e5b2b28650c93cae962624ceaae30bad466213251d3775aacae42830b1129aac845895590aadc60b7319f490962592620c12648677909461dc5958b0d37370c618d36558baaecab91a9ca1a6e12751031a9499206869ba8c1025e55132cad1e3e9512c93713649d0c4993646964eeb1969372629bc8c9885ae6ea3a6eaa51d4ba8cae42cb087a197630c3b8fab7156a5d0d362ed4e29c4b6a611f2d2d34311e2c536c395d1d971b))))
(br 85
(br 145
(br 102
(br 89
(checkedBlock 6 6 9 0x20493ac493a4455e6a2756e2b48516141a742cb313ca564f090511a54e13d48c7d6f03256214adc9e6256d5f0914c6bf759e833d7d1f1fc22c792f93e263753392149c5f3fd6e8717)
(checkedBlock 7 8 12 0x2dc4591548a0c2456e122b79b9552664d5438f98ce227d154189c961a0a6a810f2714ab5c8495721223643378189ec5dae9895746c4de3655c5696315c6738cde075535e6a272b0a7c3590f1b10e4a4d717a1b2c84838d563618c3190a22ce335063aa9ae8d5889d2348f8ad0fe4699cda992622348baa89908f946629d319c48fa456ea7))
(br 101
(br 139
(checkedBlock 6 6 9 0x15e091baccdaf3d1319592526244cf5af2d12d6ba349b95a9595b484adcb456e5b4b6bbbc8a8a5909454a492a534b1af217691a4245fcf321161506eaacc555a35c6bc867b43)
(checkedBlock 7 6 13 0x50d372c610c574a8d61622cd550e15c8710ead0f257ac5ae2b41e46b4b8792c4af6f0e2af50c57ac6d79bbbc9b843d0d5b0926a4741e6ff35988a7958338e12347f3c8713848d2a4d697091aa8ad3f91a23433c74ad70a9c0719ab04a0a624866aadaaa1e9e2b456cd423435ab64210ac19ed566f032429e93d338aac0d0e23690cd42c6aa8d095234cf3d539154b5ae1472d0c108738ac53f1546e86ff))
(br 96
(checkedBlock 8 7 11 0x1164b87f25e864864e079a19c50ee31174dd2790870a6b1f43a0c5890e087a5cb45d62a0871fe4f5d90d0e2eef13a486825053510b21a79039e87093312ce22133556ac44294a12ca58e828a14790967156c842966e0caa58acf6aa4d4274ad43d645bcf63ea71322dd2729d0a49c4e826c550b3d358ef22e5389ec9dde631254f52d8b935620aa3bd0b3d24f1d12e2c34122a90d0e2e243432829193ab4f2b3)
(br 93
(br 83
(checkedBlock 5 8 5 0x38438a12ad1099897511b1ba7c8449c910ce3cb862b3d)
(checkedBlock 8 6 10 0x297171094396e141ba95d84d0e2f1f11a50e421c48b90943a4eb122e5ba4e53c43d0d1b21568abcad3d24f4f07143a4e49e125151548490cf62f430ce4b49a87196a344b62f3d43c7d2ae309686f9ec5d524b4791438ba1c51a862123ca464a635687093c4c9432bf3d3c98c93a5a52d3d488afab73d50e43171254c5214b44884d0ce6590cf62ea94189eac52725743092d0d414d55a50d4f23f5396c2496a822d31508d8add6862149925aba9750f3619088723562679ec5d2ad7))
(checkedBlock 6 6 9 0xa71065293ab31161c46b46ab4909094e48f89fa1cb438cf52a0799ea5c1e4b14e95317598848b122ea31074ba1a74e10d6419212ea90cf438a4b2d8baa5aec3)))))
(br 155
(br 139
(br 101
(checkedBlock 7 6 10 0x3b44cd215459ad72b2ae96da8ad21e52908525c86faad060a16431d12b50ce62568f5781e4ad84d0daeef24295890931a6a7b336b91b10a2c6d3338e91d1069987158a3c389ff31098d3666d796aa44b8a8b8d0326673339335782d64347666af47921243712b31da19434b49e881a6ac29692da8ccdae8d)
(checkedBlock 7 7 11 0xc319a27d869508f668246961e75111b4390a0d8e50ca51de2147f9d51eb10ef399e58238c469accd5bab448490a5a8954951083a8cb51a23cb70becc52111e38cb55212a38c252d4688b5bbcd9a2669d29a8ea7a9087f94a8314a8996aa586d7))
(br 129
(br 143
(checkedBlock 6 5 8 0x1362a49ea5d861373d608204469cd36cd5bbcc418b11e53629cb1aee830c70dec13c8a92459a9baa8670e64d9bc26c8339add5b53)
(br 144
(checkedBlock 8 6 11 0xad17b4d9fe79cf4569e68d16e0ff530ce8d659411835f0c2d7ea28d282b6aa29cd4d365908e5b85ba35364cc60672cb26619d3346a6ebe574718b7126671fd3623ab6a743056acaf39a83cab6a7310538794da94c1a9861996a913542b043ca967a0e29b14e2a6714da659a29c66a6c4db1ccb4689b0fe41813c799a9fd975f1fe26a6b63a8c11c673fd9620c418794d8399c4d75f63a3431cfe38ca524cce538608f29b378a720c9b5bd4d5b55)
(checkedBlock 7 6 10 0x2542969b94a742de96ad1833d06f3c9fe6398254c3fd968d2521e69aad58852b0c5b94ac19e9531614dd7c4d94eb715a2445bab6ab4366c543353e338b13f866d55365bca589b66cd5e65641c66b552b21aeaa9b08d3044ab0eb211b3566a3ebf1b)))
(br 127
(checkedBlock 6 6 9 0x4f460c8461ccc668948dacbb3d0ca1a4214371851906a999b5ca19214f6664ae969b61890cac2521d6e32d58d0d971d)
(checkedBlock 7 8 13 0x17b58e7aa9b2c2c6d22dd1a5053557d6b5667af30c111e4fb34535ae5381bed68394b1de72718616f6b13635d865bd4dc71f2d246aaa4c466a3de62345658104d8e6ad27d6369afd0ca6866d7ea3310b17691a26cc132d5a23c9b29c1cce253a359b559ac6caf971a9850c47d4d5a2bed766bae4e28250d33a6ddc30dd630dc76b048536c171d4e3e2d35511a4a95b4d2864788f46b363715))))
(br 160
(br 139
(br 86
(checkedBlock 7 7 12 0x14b2ff532b2296435b19b2b0be28d064564a0e35d92ca590d0c8f88314b3312b2b22a10e832566622643435d92d02c9e6ea8aa434365a3471a6659d5da1899d3656177670bb4994b7992c9c2946f4492a1bd4656c11c9639d0e420a59089384d0c96cad96079ac94a872b6a194352c8582ef044cb6a621289a18d747e964b44c9314897d9a14a8914a4c859468adaa6bb44c7c798ef5d845aa2bb44d0e42b7)
(checkedBlock 6 7 11 0x992152d234469869d09d2958625aa55d9752152d2344696e9d6ba245297614b3d6099a8f037a152d60889528b70893f9e53a20442a459ab32564ad4a50d2b46b2c4ad66295762572d2edde32d1a95))
(br 143
(checkedBlock 7 6 11 0x71a676b021d5ac11277792abb71d4c1bcb7778912b42f75b4da0448acc49d0295668b324ead60bcc2dc95256efb594b5d46baae938a35b92715ac1778bb4ab8ea70909d0a543ab4a71679e8790594d55a87a9a6d8215aa709b6095a83638e12964e64a9b25613ae179a55862cc66a6c46ab47995356c946086d56946244ad66a0c2452b66a9d6f03)
(checkedBlock 7 7 11 0x59d4308da787f96e8db3cac56815ab7a1bbe9e25625566305de50e4231c9f2cc95a86ad2559a1664ab3459b067af393c246095b35dfe27affa1850d21568ad60b8c9ea8650d9aeb1437798e5b8b32b5822544692b4f66bce4f15)))
(br 139
(br 152
(checkedBlock 7 7 11 0x56c5d53ae332c44865a3c83224266d765a55534d1c656dae2f357186addd65635d2b0daa565cf49597dad96b12b2b166718cd1da9595d6e9a2af2b166959c75b9ec9c658a5132a68e2955dbbc20d4a27a20a0d524f5124a8669d432ceab1069548bb0eb2b58a569a1966aaa46ba7465a54e232c20c7179d6cac96e99d5c4a99a0d258de57faccad5b51)
(br 158
(checkedBlock 6 7 12 0x25446b2c38d763bc5aeaf1f12a1fd4ab3798952b6a99965d512a56bc8404e9332b39acccb328cb4687316439a352a12abb057a3656cb38ac42951e27566c1)
(checkedBlock 7 9 10 0xb12a7211962c5666b8f332cb3093254a5b6b5e434b2b615b5bb59672fb7f159418bb1cd5b79ab81c506d70ef5b6425b54da8a26971f1825e423471acd2c3891b5f171a2840acc8f17695a6c9d621ae8f8626d733b39c44788d6585915e814a95a2b446a3cb5b5c46b2ce2b1046b2c95a695a08fbfccce2cd0afa3c56e4eb38d87523446ab48908111e7946b2c378972bd0295a6d2ea32b)))
(checkedBlock 7 8 10 0xa9bbc29f294f5e7272962daaac8571a1927095b8d0cefa68951436ba4e2b4a35bb8ea71f18230553778708cb166c758d3e362f34d07158da53d938b11c2609634d05da95c2182a5256e3538fc543869e38ccba185fdae12163b5e9e2c687330d7a893352d51908d726626cd7a89c4cb58cae3a183430b731e869b08ed3c6694f0752787133dfd274363b2e36ff)))))
(br 145
(br 70
(br 93
(br 107
(checkedBlock 6 5 10 0x58c54ada862c6c20e1296166be57ba835c9ec2839ec5c528a525441c567a26a21d1796a5562e323a8a95f09558d3e5a2c42b71741b85391334fc958bd867aff)
(checkedBlock 8 6 13 0x38c4f6be22f45abcac116ad418b14a843bfd96034dd642ff2431b53d3c7f8890af908ad43a0dc610eff658612bc18d4a7f9e4a313d112568e3598aa12872126a9218d89ea45fe6b53d548b8b741827e4289023a1d5a710ae1ac714f871212b143a55c60acc6e8eaba1c5182c5c7751594f6d2b0a8a584e3bac54b0c6d0f1765d0c45daa2c4871354552d4f50e830ee4f52d8b87126a5665ab143a55c63554f1f))
(br 101
(checkedBlock 7 7 11 0x139584242a52c8e246d39486be70d5410ea50fa991c4ae35c5970c544868a95a7ab089eca48ad85af172aa4dd6150e2e29c21d438a95e36087aa8a0a7e87152aaa19438bc85c61758aa6b611154b687410a396b84506f221c1acaa990c75f386ab217fab42ab5f908a78d9454f4d7819475549ba7a7fb5c9b94551d37aa8a3a9f296bbbc0474595d0f438a92d27a96b5c9ba564f52d6babe2eb1)
(checkedBlock 6 6 9 0x12d27aaa93fb0ca4212d75196145a9c47c1de7b20e52d779abc28611635946ab21569211472914645a3e2c28b47e52117030918abaeaacd539371eceb099758eb56c409ad463ad4e1530341ca5aeb7)))
(br 101
(checkedBlock 6 7 9 0x2b4294ad08752b8e9e2b4aaa9457a7e6eef15b090ad389374a55215b2915a2a5873770c0c94a620faa59e92b4c65a5849ea96a528a9ba7dde14b3d4ddc212956a1c54921a3b0e8717)
(checkedBlock 7 7 12 0x25a4eaccad23e47ca0a868abbc4851f6a8735bcad5a4acb16b8a72dc2b5df17758ef256b725612e8709090d0daa50ddf1759b345393d47cad26ed714755c8ad7e56a77989bbbc51d5712a2c53d35d7cc64f47d2aed727a569576b98d4e5bcadc62dc9689d9e96e45ce118d2a4b53d77d2c4f95745517318d55bcad66c116e5493d2867125aa94a83fbfc4a8e2255532b6b816d174ad2c4acad66c3)))
(br 139
(checkedBlock 7 7 10 0x13d4dc16eb31873779d2c9b9c647c30e3f4b599372cd6e27c9ba96b777bac9b8a6870dae8e38551bfcdc31d523855b3199b2c5896e13e9511ecd2dde62c5c61529512ab1618b109d2c4bac31aa61aa441add6623cb3186a9151999873714a61b8d972b)
(checkedBlock 7 8 13 0xd716faed0c79815a472553659b545bb8cafcde8f2b16e0b3a3b0dd62dc2ddc74795c7c2ccc7a185bb8c16e52a6d82f319e61962eb8f830cb760b8e57150c12c4a1a6f1d4d8b6d444dc844dac6563046089ba6c4dd0d631d15a2dc57ed2b8aa27158cadc6ff)))))))))
(br 146
(br 107
(br 86
(br 85
(br 133
(checkedBlock 7 8 14 0x10ab126250e42999e44986d45afc16295244de2c74f55d392af3343c8c24cde055429226f23c48a1c8b1e4a74b2ae21e7221ca7a148b0827990d045896da08871c245a4e421b44a9cc7922e632d2662636596812a733cd9e8327087398731bc935064efb)
(br 139
(checkedBlock 8 7 12 0x12b48c48d22087254e65bd1f3cd065b530c97988524456646878f9774b09894b78a750e274166a6a59b4a9a152613128a14791e63ce9624ea6714589fafc91893a9d2d3d48adca5963a096da993d52d4179bf42eebe566821261c51657c8fe1cf321ae85d9c439a744f5594895d57d5938a2e725749cabe91dd490858b8ebe1c47978db67eb18485413c4ea32cf238a8c42921369213ccf6965b48ad645352216471b6bc6d3432c6a5ab611f2d5d864a14a0a448f718a9ab6a19cd2727)
(br 132
(checkedBlock 7 7 13 0x53ca596958cb0d2e9a58d4352eb327091162488ef3caf6b22466a2456e6489108b39b2527370399468524596648709233d28c478c6e30f7378c73586ba5bce4e3073715970cf47dd0c9ab8c64bce575f1769381c4b149cddf621c2148764b8e3f5303dca3aeac27113e8e8639aac451b850a135aeac22eca34d562712a69fb850e2dc18d5598cd4aab852323)
(checkedBlock 7 6 10 0x24e9faaa58927488b71232778d34428b7564f2488519d478a14789e4b1a464f412862b245b2478922a0c9de65b41e64f59049e825948a95f75f0e21623cbbc2bf3950eb2714389ebc4712c450ce3594289eadcb194126f694f5593cbbd2323))))
(br 100
(br 133
(checkedBlock 7 7 13 0x8f22c1cc93a9831e87592c656d63565c6a9865959459e5826f06f45926bfa08305610d34147a4e971703ece6e34f91e098944f23ecba9f12f7da965745897a42fb52c988e2bf49af44d91663893d04de25eb118f2124f411094cd37477d89d0aec70b14ea4e96f3)
(br 139
(checkedBlock 7 6 11 0x21c5053a9326e8b29626efd07ed656d35d2d461e24b6b32b0b6c84a1855296daf12ed2d16f309686393a3cafac69f95895aa6632a627eb73f0a327ebe9b8c75fd0d16e326e4989fa8f230d74b4f8b1cdc8f26e71cfd2751813d3298e6e8b073296871e5e29d26e13a6ba5a4d6eeb1464f8819bca995c81857a197b5b6a663458c3d0d26cb)
(checkedBlock 8 6 12 0x9b927a09274bde2eb2da50e8226671ac96d3c526fb1c638cfe5b8f114a306b2e343c8cac93f7da8223c7da8c8b6384d8f2a578bcc499c62a74747c43a6f2f758518e6719820e631cdd274710e49cbdf617a9f19651ac22ae7dd0cabcd5c687919474bd3724e28e461c49ba6e5f3125622d8e15b20a4e6f2110e4794b3ed37498fb51831d7d374dac5e70909d459212c53624c9ba2c5890a3c9212c6be2be9d43a6ea652cc714b4992145839ac5214d95f51cdde62dc39a7c65a1ca593e2c33543961afa8e4703)))
(br 95
(br 73
(checkedBlock 7 6 12 0xadc5c16248a3a50e5317a5c0c84a5efb0609fea6555410715e916488424e27724448a2ccb4b94857af48b7184c458d842c4ef2932d2c3a8b198cb4488a3414e94749c47a5222e9d1ee70ca4cb4b12f51c98d4d7b5526250c45d1dc62c5213848b9c21c57a384cb31a9cb4db0b)
(checkedBlock 7 7 10 0x79379cc37a4485a3c819c685a2c1bc950bb2449d8baccfe18ca9aec71c2d1eb11c67d8458bba1b8e2e212fb3ac84865489c2bb9194f18ebb18e8192d71a2e168710e4ac43bace629658d4b95c5d66212eb11742656425d6b34892d0964ed2d0b0710ba912bf373285d1c452e6242e82514ec0d16b7))
(br 120
(checkedBlock 7 7 12 0xeb13365bec2c4bb7da4c24d7627c93659d72f08b52bcc10ecb778bb528b09e53f2304f4c69191adc09f3e94a48cf2a3a580ff4b52bcd1652c3b8771e522438b1aa691378b1a4646b10e350c37d4d4b1632348adca5a4c3f92616c2d9b49195d5b686654387f1dc3b9755b50e4599471a46a9893a59bd22147472b6b1d04484df531474b50ca0ac3233ca957717)
(br 133
(checkedBlock 7 6 10 0x51ce6bb24c63899d35829f2522ecc748982a521226cc1274a23844ed365ab111e2548f26c4b65e8b52831e8e8f08f5d94b54d474d9bd621772f1965d8f313196ac58f4743897b2c50d4b94858d1ea6bb4999423ca38e69b3785dcbc2ecda4cd8f47438438bb1cd1f475e85e85ed1d8e7328ee34f93309b22ca3a1ca679b1c28f2d4db8d4a79)
(checkedBlock 7 7 11 0x15f277192763851962c718232c39b066e63a7c2c294ac4ca93a389f98e871c69f09f658c751bbe4715024e5ebd6093748c0eb3760a7c24e6e27e46b1aa8bd1c43bd7ac10b1d1e4eb111e49b865a246bb11e45af4a18732eea617539b1de629ca326a5a45d9c75da1a1e46b125e658851b57a9332891931a3b1c43887638cb26cdab10bb77af4f309))))))
(br 74
(br 85
(br 94
(br 56
(checkedBlock 7 6 11 0x55c99d3d4b12d98d0c4e561a5939a18911e699cc6235f24e8f931585398b8730f6398ce244732bb2410487338428f2e12ba4e16244b6cc623532164888ad85c22972d29e53c9d1e6c37598c8c71a9ea194349e0a4cc79cb40798f4e679938f396cde223f53952c9592171d0e2f59)
(br 112
(checkedBlock 6 5 9 0x2a63ec4aec220cdeb2792c3231e6159584f33d91c54308673c8a09845050a6514154ca0d3cae79499410cf5510a3cd86470b)
(checkedBlock 8 7 12 0x122a0a12fb11175d4c2c47dd4e121cc359274dce6f31f753889532734b2860d6f3a5cf62e12daccf496c4515919230e709091d7d633589139c5c4890a15c56646633c9533d8acc549bc245dcb4e71195bbc12b8bd04c254c71d6471a574148bf44b420a4ca7c8ed29c86114fb2a9a4190a2214a6106119c339e54b33b0869286a595548d2d16741d2ea6652a699a962677591d3e6214a590590be2b8f6339e54a3f52d98904348fd4b66221c4990e675298448d7e7183d8ce47a7a46830b)))
(br 126
(checkedBlock 6 6 9 0xa9cad1f073a9c2cb0891104a1a968317109afa3e504938e7534ae160e72b8baeca98e126a106b291828ab96159e4f0b085d850317a0b0c1c66a8fa2e504a0b8616bf)
(br 118
(checkedBlock 8 6 14 0x15f14f77c8c9591f2565fc9ea6244ef91c442a493b25d627ea5d853d9183c6db3958493a5b4d24e96a73531925d65b5995c5c4b5624cc90d4c45d2c10667246a19392eb21a995e834f12149e8296cad764aca5d3c40895a9f2188a4f410e295cb5860de33a6c48ce219c9d55e6761266968ce0abdd52d959cc4e52d209228325733378458f241244af5328295c9d9250490a834b25a48687590799094396cc57f0b)
(checkedBlock 7 7 12 0x283113c4368cb3c9432c32330893a8691d052270cf493927589237889cc8dc21535063e91d0ca58f1b1a2ea9c9ca185d9868258c2e5a122c327abb11f49ea64e61654c21c6fa9c2cb6c5d264fc8fd4c90a130b9a8e14b646b13689fc8c4fe4769564b0cd452c9aab36354e3e9b19245d7f27081a09413cc2d3b05))))
(br 120
(checkedBlock 6 7 10 0x93bad231969593d2fdd67d8bb38ceb979431775f3864679c549385db8e3e09d97a6de638ccb14abb91c1415258b8d7e1da272edb6ac4a9a9671a464e4fda1a957717)
(br 100
(checkedBlock 7 7 12 0x8bcf41167f4889b2be1fe2f3d60b8c40a4258829dc721304424aab1a68b113e9189ba9b067a216c12163fac65b050a9ac62e09358c5e16ed05fc5e16304618553d936b182a7402a7093990526fb1164ebcc48cfe4451538b8d4e0849cdf7370eb2c8269cd229d071398eb3ecc648ca7a8e8385b8d3ebd)
(br 95
(checkedBlock 7 7 11 0x13a930571bc159743a9172ed0505489170fd9aa7f0538843b8c3aa7552c3095896d4d771709d4b50f0b768205363d8fb42d5e7d1f691a172d12640d3685a7410e37a6c3ed0b2aa4d3a0e23dcd50b719b60ab110b085cb51ec33f8c31fa8b0c61fcde732567595c3f4e21843f6b2a19c4fe22c7e9ed22e3599231f6931270b5790b10e2b8fd3788b3f50b2ea443790b22d86499c53abd)
(br 130
(br 113
(checkedBlock 5 6 6 0x11725b2325ab108fbf54a48d0b58b0c484f24b4af272a0a0e161bd41282aca45fabd)
(br 78
(checkedBlock 6 5 10 0x10342d366f09a2c8772a9069f0f6498eb0e2f33f4de2ccca24506bd23e91a4e56c304b19e893b0d2c9eac32342cca20c0e3039b9bd36c3)
(checkedBlock 7 7 11 0x1faaf2c415e33c2dfabb304938931bc32dfa70cf62e2c4af85927182818bb2f4c31c2c1a5c5c54ca7ce430cc15297b57418bb2f4294935eb06970bb0a3c4f88b7985b6184fc0d962c4bd13e45c70d4d26c1206c31f63cd7a3ed62739e8b1206205f649b04c34d8931bc1bc3fa4cdab127a2cc9b136a537b04182389bd6610a4149af48489114ac1385099e8c196b0ccb37)))
(checkedBlock 6 8 11 0x27e7b5f15f60b8c29c6090a51cf29f0af22279779c2939b87b1bc5393f379581267985a74ee2221c288cf612a73283193f5915f2715e2835b96a8e93c2dc6bd))))))
(br 62
(br 94
(br 95
(checkedBlock 5 6 7 0x1033ec36c2c819f68584192624dc70b57a444791708fa5c2c38e2e85cb516a9)
(br 125
(checkedBlock 7 7 12 0x8b2a491857152e37994b1c72f8584fdc67149abc9789bc2420c79ac879b0c9d3322a4de428b798c911e7911665116e343888bbce1242708e1b099490a4ee349a9c45854a0e7e3850b3c8a9054c44e19ea0c3bce19ea4e6e6392109ea8e8388aa4a3c2dc69f)
(checkedBlock 7 8 11 0xe311eb113e27c2c6ca9363863a4c8fb09d72713e4992224cca0f3212723ae7e9171adc27ca38a9da529a5a4d6238e4251ec22736109f28eaf9cb8d070b09f256b7458a7798af75911060d86970b47890bcc2949f09fa5a4ec30b6392f42c5b916a910345a9c4292f4b62228620eb71728f0b90a7dc6c9)))
(br 82
(br 100
(checkedBlock 6 5 9 0x121079a56af0b09e696c38bbc48bb0426e064ac9cb2e2eb115d6394b3ac8ba46c3788619f67f15f0b25a10bb08e4594ea6d6305)
(checkedBlock 7 7 13 0x10b31c3289198cf2c12167e98e5b857a042069bafa16c79087931dc24b4639b43da7438c9b3693a0af9ccf44d89b32dee57d74b4cb48224c24e164da74b26f0c721652d3f4dca6ba2dc49c2c85a6ed20b68c5264d9b44da4e9d049b0c85b2c21667168729b36d76c27958c1445c8ba47057192f1263dd2c8b799f628eafcac48e0af71c6a18194623c9fc7ed86960f34b95c5d86f1))
(checkedBlock 8 8 13 0xf154b24102c312361bc47888b23ec245e16c95492332cbf4544ade24e5971714b498a9a6c4798e935fc2d62ed12d5f961758b12d25665ab0afe1624412696c917e28ebf272b0d2d86f17e849b0c37adc4e53f6196e13642dfac909b2a97eb740d8413675abd9245d2361bc43cc79d2d6e15f81adcf628c930f649c9df62c31f27eb1bcc3035d1276997bec9ba8616119d925bcfebf034d894838e8ea99bc659cd742889cb0c5f9c4db6912fa58939380a757be9bc61996736185ac60a9d)))
(br 94
(br 95
(checkedBlock 7 7 10 0x38c8590b70a3a22a4c20e1645c4b6630b558fb12d71c5c719177ec0c28f554b54b98c2d16a9186216454190b4593f1239fd762215c93126e3578a5c2c48e7f1127e7ecc556910b4cac0968f6195649d2e3a0b323c85a2cca69b08791171265bd4d2381923103baabb4b859949194b11649907532cb4785cb6629d)
(checkedBlock 8 7 11 0x1222c347acc549ba5a2467e28ee31266554c44978b1a5896b8d61a3c2c4753138cf238caf4883ed8e215c68754b24ac8aecc448d5398d86165b496c2c8f9331231591896b8e2f5943896a7f117b90b53c54e5ae322e859944467e2cb3f223552c27097d45eb2799ba16422b2aa8733ca7c871f6445e68ba169308ba3a88995523c88b88a92cf27bcdd0a8f58aacb482ace39fc74818e31c638d574390d6448d562aca5a7cfdacd850a27291d85591395a493aad631d4e88188f4a53985d3d2305))
(br 78
(checkedBlock 7 8 11 0xa5bc4859175196253d4b564a9ab278bf586ab16e40d8640c34c2e5214b4c58658c2cea126b1216b714bb0b0e2e48d0b28695a2e2634b85bf556bf1860ee9f2062529fa057eb7608fd0c1419235595f2473f618b73f4608f348d565fcfd03091352473f5f86f116ab081cdd3f45afd8669b085ba872905fbee8ea1d74a985fbee5e102bf918979435f9b6176914750d29ae9232474bb484dd2cab9cc756305)
(checkedBlock 6 7 10 0x3c4b0885d8556c914e45d4645d0b5584fe2ec9117b0bc488a5a22296aad7e2670b64961789d55242c959319192342ec21e4c9acaad62ed))))))
(br 125
(br 86
(br 132
(br 100
(br 96
(checkedBlock 7 5 11 0x12f21633cab4dd4ca995fa18752fe8e2f4499d65e4dd47aa9472c642d4e7b790104fa398cf4dac6a6274a1aa67397da491aa6a39032a6a39cc6797a9397d845e8ea2f426e63498af0cfa3a6e73479d482296b6cdd474f423cea413487326c4d926cf1267526eab38d640c6933e89b127499cd2a05593e4dd7c9e690930e69f242ab2b9650a242ab0af93a4ceb4d)
(br 88
(checkedBlock 7 5 12 0x4793e29d175f28e9ba4e1460f25d53bcc1e66eab11e0ff375194e1fca75598ebe7325ea38f3075458e66307f9baaebe9b25e38d1ba38a30e20e3433293550d472a9cc630ea3286349caae3afa1c4392f4dce6274a3a6e734db3c24697a8ea9a1cae146e713645bcc3f8a31ccae564aa26c7328cca8720614f233f98ebea5)
(br 144
(checkedBlock 7 7 9 0x20caf9fc5783cebb3751863a2c7189ba9a1c932c9d431d364f8e354d0e1e75d529e44589bd54e655431d34fe2a6a6cfc633e897a1c4dd4626d8e24e54e6e735589c1cd36cf3a8bd11629d36f324e9baac14cea47d360e631cd54e87093d34aa978bd85a7cf241)
(checkedBlock 7 9 13 0x12f51caf1464593d51c539473f438e31cd375f25e43b3c21cfe458479cc9b24e48ebe97a3e15575a3a1d461fc1feba22edb2f3e88b147ba9cca684d90f4bb69fd2a23ca6aea57d4d54eba7f348a9db55d2da5b68e25e9bb7d7c978871cc3aa6e8f753c9471374bd3f2f35d53879cbedb5f07397b3ce331))))
(br 60
(checkedBlock 8 6 13 0x27c27e8e87244639434d5561751065193e54d0e39db68f0b5e84a6969796fafd754b3110b63937039d6ceb355597a4bd0b17663bcd4b2107321e862f4639cc8726c3aace8e0eb471361ccae27ac93707721e52bb31d4a0ab9a8ba7326c18e279aa1ce22db472b6a3cd44d448d0e4dd1eea2db5b0b79cc87aec8c53702baadb47af89c45863a2c1bcaaab488bf246c70caab26acb439366d216af90b4a5532535faea9662b1)
(br 50
(br 163
(checkedBlock 6 6 9 0x3f9cc8726c11e7326d62c12a61cd633105f9cc9117ee149895529751ab61244949063557ee1439895e419e7f4d84998ccf398c71b51b43e056355)
(br 154
(checkedBlock 7 6 10 0x121384ba85fa1e9621eaa4fc9fa6f5515b55526cf909552964deab79709c49fa96aa93d24e9bd2d55bc95317e67d2d5598a4443aa648c438872ad22bfb187324c4882913d36904e6ab2be91a5e32c97a46bf36a1ccfb49812c6aede439891318915593632c1cebe85afd0e4fccb499b6aab1)
(checkedBlock 7 6 12 0x14b9ba7ea1abe26ea5aa82bf6358a7b370e173873a171f438cf3ce6f4b1e64d8f370cfefb2917a176f3529214c4b4d2c90893d2e635d27ea5d85272f15613755a447315667a6d62244658e626cdab143870cfc58cdd262445e569609c2952aa98a1c4f4aed0d0e4f5c257d5d98ac54b5327e21d5517e9796257d2f43d768723)))
(br 150
(checkedBlock 8 7 12 0x21753534aaaea17753b6d1c42e9a97849b3cbd052b1e3e0d224ceb6d9baaea721041398a19fc413e92708f3993656556413a8f321c39937aca46ab388931565b58e1567139a2c9b36ac442ea613758d4d2f17a55c8ed21a4bd29497a9a11e7304139a568e75bc8a50fa3a9044dd5671acb04127539b8a9a8e0827d1b66eb113755843887a3aedaa71093d2c2ecb310e8310e49aff23476a95632c73926bd9ba26b2e1)
(checkedBlock 8 8 12 0xbf27ca98bf97a4c978ab778ab24ce2c12164dd2b7093f4dca592351e7e870ab1aa55a1d76e12a64deb22ad3713e4fd0ec79ac84e224c1c34d4994a9560887087209cc18263904de7d13551ca3caef20ab2467f9bca559024db4df47c89d44d89b1265710ec73786390f434fc4d89339cdd56715889f24ca5039aace248855cddc2294e160a54389121bc710de6d4893f51d26bf286989c217e499145d8bb53b54e228e356174b143b18d5a5a7ee148a1c7b55)))))
(br 133
(checkedBlock 7 7 10 0x25b530a32b8ab4d890d4d4b43b1d2f2ea9c8d531c1bc58a3c87638a331d7aa596d1c998d554e5a16343ccc294b1d0497a675943cb6ce16a329826ace421d7e2a6b3a1c5ea8c0da9343afdab2da3b843ceb25644ecbec228d8e17f6127c399462c2ac9e458cb50ec7a384f926c10a324daa24d56e10ee2ad8e16755d64f291a697b0e649dcc24ec34b18e55d9c2fdc6638399075955d8e8327)
(checkedBlock 7 9 10 0x54d2f1215592f25e31ccba9c7d0f350a53c9ce13790d4d2f64a6c3054e4de5e282c952d232eeaa8bf21ec6ab1639ab3e3eeb26e484cfa98872468e484cf10e23687a09e347a193726f2326614d3cbc53e1e49997ef143d1dde5e495e44788ab48bcc29cc663563528ac88352d7dce192552c65ea45e74104fa1cbd0c19ea96c209348b54399e6615665ed271b16a294870e260a7cf361acd1e4f15)))
(br 74
(br 94
(br 112
(checkedBlock 4 5 7 0x12105599ece938bfa3d145342143d44d64f309)
(br 147
(checkedBlock 6 7 11 0x16914b41242105824889327d2138d64245e61c652d7c23655a24e348bce825942d48261573399858dd668f152beb291b27b37ac963121245129ebcc5fb269a2b31ba3c245354151dc70b)
(checkedBlock 7 7 11 0x4bc5395697d65232634726221e124268f0b091a7d8242e8214f23247378884dcf226ea39ccab30cb51b989470bbcfe464fd4b5165e24496b5424ea629e4745a3c45d6534a6c2c326375f12259d5f39cbc192ab438ab11139aec608c139b254f530af1632b9cc58e7b53558578e6574bd3e58d6f79cdc4f89f41813f6d48a75d624c834385396753167370a9ac614641b9e26225d6634539d1e12ef)))
(br 78
(checkedBlock 7 7 13 0x4d52227ccf13e67cac33d2f39e964f5699f877cfd2fa2b244399e5356b4788bac53448afed2a08b1304a08b327cc92fed29182c9c5a8a712f53a6d92217470872ad2278b257f31020b4739a1ca6aad224b491829cbf3993779a393d4fc158217f3101cc9b2cd7cc6c110e31ac59309)
(br 150
(checkedBlock 7 7 11 0x42c5d90b51cab5a94b31137aca5e25ebba991120ac1a38b524260a96862944468e9f16a87176ab77bac859214c477a42815d9372fc1c6a5a188785aed6214a751ce4dd3e17e730ce4fa6e8f0560c242b2a5ac642cabb390b46d054fa968238d621ce2c50e5588dac526bb1624990f475f87387d49acc71926af14d51e124155e9f0e742ed24fa958327)
(checkedBlock 8 8 12 0x3042cca760843c24e15fb541932f90921708bf162c984c1442cba42d0233d05758cf9890b46dc2b52da5b65e60855873539042fcdab11224fb0612304c9156bf9386d244589264fb05c21261ec93538eb3850928e84a6d3ec16a88597479a16811e71113e79c9c648a3bbe22eb1478889f324ab4da373128e2fe168db856b4d24e3242c92771aed0e444e324ec979893aec48b2556193116a9271379cb8458e8ea98ab51dc251c58d472c7594f9273760c260b3d))))
(br 62
(br 94
(br 83
(checkedBlock 7 6 10 0x21c4164620e8e9f75aa488a6210e4fc8c1074588d1dd6256f30f21e47364d1c0f3329934539cbe12ef29a27a41b26b2a29091c6c99795d038a4d83594c45a8798487182d868f2710a328574b24fd2f10e2b92747b0a14f2e1)
(checkedBlock 7 6 11 0xa33ac85abc5354785c9c9789f2b2f32b827caeeb0ae9e4af09a38e74bc498911e4af371372b824a3e5b477092f2c224e9647ce324e9aa2bccaea6216a3cb54385131b38eb20e3051464788f49825a3d3e79b0d1e4eb30de28ca92bcea08745aa59251d27093b8cf6a90c7379273da8c7387b38c9393abd22bf))
(br 90
(checkedBlock 7 6 11 0x27c3aa4c4f9e6ef42c42e52216cb438a6840e5e4943b253731111739113265e30511a3864a1c9f14ecf5492f27c48d2f0a3659365fd1e228777bac538a752853d1d2624224c31bcec2a7649475fc9c46d395994e2164d90e49d1d7ee1)
(checkedBlock 7 7 13 0xbf32431cbf0a7648bf85a06c21bcbf3246397e7158c24599922c347126c95fc9c48d4724f051e464a8e24e4e1269132612bf4e92724619309978935fa9d82d50b15383a893c550b79a8c8748493ac44d8a3ace4f056389b079319c2a76089ba7b2351ca920a4e4af43a8f0b12f4cc4fcdeaa27e724b53923761a3b8596a5)))
(br 68
(br 94
(br 112
(checkedBlock 6 5 10 0x156122a3afc257539ea5e5854d15f599b84199c6a91e9fa39e5663cc9e923a299427c6324e6e2b32307a15c92a5559e54f09)
(checkedBlock 8 6 12 0xb0923a08a74de22ef42c77896a5e8754cc421d5651d3e4c54e1dc8709143afc3d92643a9d524dc53c8cb083ca9cbfa0d1c28aa7918b3978a713e1cc8343a745f841a9d0f45a3c45deeb054d2f2942fd67479889f21c85d1459cbc95a6eab88875df092b2a2961237592c213e53c6eb34713e56552af2968217f099892f1e659a9442e8a5590b71abc6395709908559e42ce9aa395b5765eaccc48aa16456be45451581bf8f351d5fc2915b9c6eb21c71542c564bf8aa16abb1d052327))
(checkedBlock 8 7 14 0x29c385760eb0dee12eaee7a42d470c785d6459b865aa9156a3952425c2222d52ad763bc88d14a0a0b276494742ca9159a3b845594b48498a4e90d65e6c71c63850e38c49ce1339e4a089f1dd02a3131514a0b8596871e851dc6870bad1ec64c527b2ab2f30e3a0c146ab84babb96a94152810ef43c45d609b29daa870bb43aae62156a3a8b11147296173196ad44c566424295674b63843bbca08af88d1482c9c2ac9b29d6b3164891098a836391a22ab09193a8a21cab98b257e9d))
(checkedBlock 8 8 13 0x1272473f5faac2fc4f9270536a9c53853aecb37592d0bb989b536a90a760879598a3c244252755a457e2d2910bfb0849da523271664d97e2fc09f9ea9cbf26ef34760863bcc49d065997f47b0c260a9d2ba4bed210559b06b248464d8449a444567b59127858911377197e7588d155e13f4725e0e348d643cd868f271474393a08788cbd2339c599474748afc4f90513e43c8d0626220e8b23107474e849d4ca1a4f591564f80cec33f43c8c4990e10e49ce7593ca0b4742a9dd6245c2bd)))))
(br 101
(br 86
(br 85
(br 112
(checkedBlock 5 6 9 0x12b1359bc6c2ae590b29184b4e6590c1166821665a6d52d4d0f0b)
(br 132
(checkedBlock 8 6 11 0x4dd7cf2c909ac8cf248d5f2ae9b9e59331137498a9cdd2a1d49b9b5360c9209d48f929a1aaa6521654e3e556466d43ac44dd0b498f74d85566a32459a19d447ca19654a47d23aa9b50e0b28fa1c5554343c8c3995357c7b965373742b044aebe06353d0c3fd3c98885abe9aaa731aaa1e4618c5fd549aaba54d230a5a9cf4b1cd6f2475232942c94320cd6d2aa994294c619c7f2587bcc6be2a731379e66e91)
(checkedBlock 6 8 9 0x913f44a8792ce91439470b121282a5c7c3ccde0650443b1cf785a6c608afbdd3615f9a8a72c6a799c33bf64703236a5c5d231d)))
(checkedBlock 8 7 11 0x3ad26c112643cc44890b48e122868fd1e3607370a545548bcc51691096d1e3640c1b6ab0b23f2384a1d620cb172170921651ca1a8ea5931a9c5e36e149afc4bd238489f8199e126732bc24ddeeb8b92123a98c0c91c250b1418f8a0a632f81822d829ac8e128723a18290bbdd7177182a6824c6be566871714e53d0e2971d50e2f6914e4253143849c744990f318bd4c4a87321d3626284c844dac4a19094c66a87aa9474dc84a635f23a98d0cc6cf8db2425e0ea471647da3a7c47e8e9794391a1e2af1))
(br 74
(br 126
(checkedBlock 7 6 11 0x3c48587557aac579568bb843dd56c310208f85abdc254c3393d8fa632316785d0423eaf408579ef41489c298ce4489c245e832b55a9447a1247c70c8de2384918e122cb0abc3c5c261a39d491a1642d0e8baec915f840abc4d95f2b10943840c8d5e9f095c2485a2e91d155e7524556b1)
(br 118
(checkedBlock 6 7 11 0x8748aac24557312162169198a9429d56858b101debf3721d6210e9b55c0c55c2d863c49198c8baedd6c9)
(br 90
(checkedBlock 7 7 10 0x11b21c46d0ec910642d92ab0872adde21c95b3cab85abc48e0a1e27d438a98b8811e28daa59eeb05a6373745e9a3dc930e7111f45d07d0baa2cb616814191f10f1b0ae414ee43881a1d17609178d9f454e3e0bbd0d0f538d8ab8582b8732e8ef0b8bcb592c3)
(checkedBlock 7 6 12 0x3048bc2c779c258e82386462168bc465aab1595b4accb59225a1f43e9550ec9588833243ba941e53e6482491ea536d6582183474bc97a8e788c321c9f25ea560d0c909e229583350c971a360fac978aa5d6156b113d9bb0448d5343a5ebb08dac69b551434be9a42e5a54d2f25b0b5850246c96905622172d60b261246c78a5e9ba675526690961536374726e06957983618bce5c305))))
(br 62
(br 90
(checkedBlock 8 6 13 0x4554a28e95a962eef1921dc1dcea9b5887b95caba5e919dd2945c519068752c2c2167b3a90346d0b64891c450b1394b6ae0e3a9cb48dce471d1edb1752cc41dc87918889d48797a0a28eef8b99e24c49c5ca907721e5e9b64bac51849905478b13ba9455ceea38583ba8d5242c20e161de3620c46ea6c98fa1c0c1b69bd5f8187712b3bd7e373712b85a37473dd36c323614552c5c8ba4dde1e2408a352a245296267a3d5214f031e257dc638d4af72668da4c819478d846e075f7bb0d371d)
(checkedBlock 8 7 12 0x3c48e91f1c2a2a3b2378ac43c51d42562c908ec0c45d0b48abd9226c9190e6711b6188d98e3af1061bf44bd0e18c87afa6e068588da4c1fb23a2abe2ec958bb4859fa2668dd7d2f28697c2d4711754a17399083cc2413e4154894d2d47273537ec75622870b21699d54585fa9081e58f5996854e5b6d8dd1c106938b8aba8ec785a37397091b3f490aa488abc54a166128a40d2345dfa42d5e584fd3c87e984988fdb08e50a26f031d41c883050578416195d1615e6347c5d52b130592a5))
(br 90
(checkedBlock 7 7 11 0x42d1b444f73aaac0eaab858755488da1d114db0c61a423bc445365482ad1e8136b0eb2a29050c68708745e8b211ee43c454a21654b0c10eab85a6c8b9ee45d0b43a96632d0a1d963646cf71ee8dc5e62206a93bc4dd5f9985298657d56a9a5bde231d)
(checkedBlock 7 7 12 0x8f5788555bb4789563dd22415c2a910e859178e9417e81769b2a65a7ed0450d92a3c843790646d170831bc418df5922e91a366796d1d6618c8711751cde28e6facc6d76e1828af3dc3bc43b855e548813bca9256e11ecb4429313c891a1cf74adde121a2a632d2564398f4185bb4438a71be6e21cf7a09319c8b33de5664bf42468fb1d17519057bc7556a5)))))
(br 113
(br 86
(br 147
(checkedBlock 7 7 11 0x98a42b73c4858afc24565e71b5389d20c75a1c3e858c6cc6935b841c5ca0c2d46c919246d264ac48bac1669121ebf1b5b82de9a21c932de82918b8306f34728f3116e24526181b9965bdd1d530c735d8d0f4185afcaca164f4a0d662e5650b2b22b35356e631715396c250e4b4793dcf1059439eec1528aeaa6a68711e6b30904c4db4d8bbc4798b35e6c6564a1cf62e58d5985d0522ab)
(br 132
(br 100
(checkedBlock 7 5 11 0xaca3f374fcafa3f3d246af91f28f0b51cc43cc8742d46136f323e873c91f28f0b04dbce8e47ea73729a21675a383aaac87a9885cd485d1d533cd5483211261e691a164b458a30c631cea8b5292314ef310ab729ea3c2ce61564fcdcb70f23ea9d36147afc6c5a455d76869ac8d0eb1246858b48a5aea6b2343843c0c8f96243d4d0b11643c8d56c1)
(checkedBlock 7 6 9 0x7b9c5212442c44d69e16353a1a1e46bb04d89b58d4e6e3dca1a1e46c121614745c2d0e48d0b14f8594750cabcd646875889308758a7440eaa59a456e4dd4316f2b42c50d2243845d0c8727e1c6869125c8d56bf))
(br 142
(checkedBlock 6 5 9 0x15625e2ae7e915b92f0bd97cc45bd7d9303162988acc6c9e8ab58ce66e2d34d0891763dd56913ad6f3f28e156a3a18b1a9ce5e317)
(checkedBlock 8 7 12 0x11b2b6326871742c4e4558f14b50eb78b8c785d4c2ae2e272c922ea3cb616a3097b260631c55b26169b05fa1d3797937156bf078a5448afd562fcbbd04f143d0e4627a0acd0ea687abc8c21d3d2bb4354e472f5b93f4dc9f9219badc5b89321d37648c90c643add7f2f81826b21aaafcb719228d57570a364841916bd090a5a8b5ea1d7f478589f3c44c67e23f4185b241378fd66c618296a3ea626353060a3ea74185aac989371f4a9cc5921e487559312632f78ade2eeb))))
(br 74
(br 97
(br 130
(checkedBlock 7 6 10 0x14375c8c9c9070b0917589fa6b7757c2952218cb54fd0e373724699a3626612359b19dc99ac7538f8106bba9c7c488a1c256323aba1c4d55f15f52bce9e47cafc6ec6f712254e42505434b521216a1ce6b317)
(br 90
(checkedBlock 6 5 10 0x5054d90820af4a99e72dacc9cac8ee535471e7590f3acd064f0b042d26590ee47ac68a1821f562349374b5034d2f411e58d75a1c6d2d20976b21262e8bf409fc7716218cb125a81aca3e4f17)
(checkedBlock 7 8 11 0x159abc8caa9575052d5dc7c8a8a988cdc454de3cc58de71108fa7ac70ba0885ac443c465b271359ba463ce22f70a99182a9528724e8fa092796c5c9b90b57e4e204b18b8939531724f0ba387ea16af1029d2a506424acc5c95c44aba2e057ac9e68f2324e37a3f410a3c2d7a42c3b90f237ed5522bf1219693a13b1f26e93aae2224ef32ae1627e5868a93cf4938ab5868b218b89383c9827f8bcf62ac9)))
(br 132
(checkedBlock 7 6 9 0x11f1fb2323e3f6464464eab3042565d98e4621e1621691a1c3f57705588832ec82a223f6469155afc4f5820c18dd3442c915f9829d0858e35960855c2e432d6a853cfc711474da1629cab20c845391b25b23afac60ac9)
(br 117
(checkedBlock 8 6 12 0x13ef11e31714b0514a96c8c10f1f12d43d0e4619d2327e9692da9a3e2eab304939278595591afc78843cbc22b4347d0e96c8ca986341a47175d891a17055f8b0ab32310a548f248c5c919278595929ab49662f2d078d85598fa7556c917e4f9563064616688cb64e17f2f0f248c8c3c8ab649222cd83170bf97a5a51414e57d568b4791c45de193452434310552a473910541a4615c875fd1c5f95625f11ab896c4521a3d5616bd)
(checkedBlock 7 6 10 0x1e25abcc27cab5e848af5fb2317e55855bbe471117f1b2ae2f56a17b475fc2c14179a16bd5a89312643c2c438f658837d057a915f8871eca70bd85a8c5eaec8aa3642d463cd175da95921e6484e2bd1761657b1129aa9ab22f6830b059969414b5760b2309593cc457aa527a7e86f283594457e0f31111f1662258d1737d057a2821c4cebd23e9d64a455727))))
(br 62
(br 95
(br 94
(checkedBlock 7 6 12 0x5ba9c47abc519521d695c444b496a4228c93a2d568f0b579d475a16908c216a82a5a47d1742e434712d8590328f0b9092d88d5552833248d9458889358c7477a4e3ad6e8589fc7d5224c6f57851636ef1318da4ea2c2d6291)
(checkedBlock 7 6 12 0x1271b5bc254e24d5e911864756e2c4c347885a0c58c7526b51622046f6191b42d174152645c36a1275c156e22ec310e499864b64f1b25a82c2c5bbae8e1179395e424c6b112785a2222c8323e2ec31220a273afade5645cb2ab2b4927af98c9190545d271b24e45e5649e36c317f5a55f3acc61631b82ade3a06b5b884cacc75f109475624748bc6ceb78c15929d))
(br 100
(checkedBlock 7 7 11 0x85ac44faf45498297a0a4151720b1b42d62a510b4856a23685ac54a46c4588b3ba94b10ee2c4a59cc2ca982b0c10a3ca2290bad7a2460a0d643cbd054eadc829378da1620aa56389111bafa7458abe85ad4af8eb9792f2133716997909afd0c5a509afcfe07055ba6c99a424ae4e23b2f818b123690b56124fc9189faf96f1b1439189d8dc260aa7)
(br 90
(checkedBlock 7 6 10 0xeb2729fc144dc848bcc45793623a9b588a726d4a25e9b49d1742d263ad1d1068ea6d6ec110b9787ba9d823ccef2dc58a430b578a323a9327d0575af455d1751e164d91742c9f2169b908515433f93e91c6dee11bacce44763627d5223af74dbc44dac60ac3)
(checkedBlock 7 8 12 0x22a8ea944e91b45c4dbdd4ac31394092210248adca508b9196e85ac45b94a3f5631d6393d16f3f107391395356e912368b89cace46f118e4cdee78aa44dc53dee50cef5f8d8aec764650d398ba9448e86858b0bcd39adac5860f34fc84a92429cc2c4195326e97d541bd3e41d1e4248bac58c757b05))))
(br 68
(br 94
(br 130
(checkedBlock 6 6 9 0x4842955285d045566e46d1fa091b176558ab4fc86875928e9fa721478dadca3d0d0ba084fc5bcdeaa16f55a1db4a98a9a3a2f5990bad1d)
(br 95
(checkedBlock 7 6 11 0x889069d0ce2174798a22a910651c41c8d4e50464cc495a8a20e8f114ebac11f75c4447a3f0ba38c32ac6f95abc7591757e3626e3ae474528aaec9e231d016d0cf225f0328f1baa93722a3033793d355d193452ba2de2a42e8b558891711723f1d559e440d3f49d56c90b781a1627e8dc7d535598824e6f39adc48d3745c8bc9cde8faac3da3ea90de8fabe8291)
(checkedBlock 7 7 12 0x932941ac9385abc4990b2ed4b3115e61bdc42d5f2124e3a881a369122e8dcc54a21647cf64453e912222ae3bc8d3eeb0eb1ecbb77a16a5978b790b2496891a0a220ef579843bd5e912ab1191a0627299c8c556675340e3e324455273cd052d8b91f49c54d5ba0c5c1e62f3715b0f3438b8de4de22c316e939272de16af9089686b49e831728aa094526ea0c9de628b378ec45eeab)))
(br 90
(checkedBlock 7 7 13 0x25e82bac4ad419390b90885a2e81486dac309b5b8f755854c5d873115e4151732482adc9396d28e2eab759173dd0561905528aca2e85b0e420bfa9c9d470a96194b1798cb45b8f72bf0561851b26620bf318bf34b0c51a9431c15e20ab5197e82bac418835fb0c51a95029d0b722e46d4f4382855adc54ca5778692956e324b7156c31ee8d976a5b6c5e631d)
(checkedBlock 8 7 12 0x24430c2dc44586f736aad52d5056493d04f2912224b52345d117bb0d5642c446672f6491d0a29123a19493a3a5148aac10f094188b98d921bc36adc46e82870e2378daab48b557e245091228eafcac8b78eb242de7e9c89116e2de871d7894f58cafd6682c382a749692d5d8a9896d4d0e4b64e4b62ebb519412572d122889238eb0dee51c47577171fa8e8fd22f1d5dcbc8bbdde25053112779a2e55a8ca0a228ecbd92286eb117af95f0bbafc8d17a1891acd43aec74789fb6116322f2d61d060aa5)))
(br 94
(checkedBlock 8 9 12 0x3c9116187b87f19c57ac9e522b3088a758642c93c443ab0d1f2d067589ee48843bad4f231d62b3270a32ae4f1748b2491922266a1a6ef313b39246b251c9c885a3922b3758a9aac55d0e3b0512d8584ebae3e3ad2d27662243311459088f22caf58a632d3a8758a2d0d86a90af58a3cac91e57a221e6c29d958b0a628b649275144fdd68dcc45588baad1b4e89323d5eb18e83ad27aea8ac911549eb251d27ae9e4ba91dae93f24e9fd754564cc522bf)
(checkedBlock 8 7 10 0x2ac82b0c6188eb0e0ab102ae12bf36898bdd3d1ee45d5990a232d2b3051458893196b2552d5079488f76091145c45e22792c48891196a46f7619e245cab1868d8918b8d524c85a2ec33ad1c849862132355855abc4b622c30c61227955c25ab2b18649cf748d571d5f8eb136c716e2c34784875adc9ba7e56686ab8eafc8e89127f1d0b3157438ece5e255cabcdc8fcfc246b3acce6c216f1f13f8ec8d179eb0e0a9d))))))
(br 95
(br 133
(checkedBlock 8 7 11 0x14117a64d2c1472f52ec7670c94ae8a153418833ccb68e28ca9a5283a59f476849abce12962be8a915e851d1d2a14775a2ca3568438af5ea53451d72f1aa5e86aa0dc3473ed54554ab15687568915e8a305ea44ad43aac245555e84b10f552ed6a56a4dc220c5e93a20d5a8709d56946b710eab75d0c5aa5a4beaa2f5550bb4dcb6a6122bd518a3bac9191851cb41e57a9112655b245aaee8628b471375328a848872a74796d0caaa1245d4796d8c2ad6e2dc872f4abbb97db18b721ece10e9da3d2d0731)
(checkedBlock 8 8 12 0x17b1522aab1438b84453a54c8aa874739addd649c1cd5b5f073a1c5d572b22a16370c5e962c7170875e92b550950579c6aa26e6bb1a457ae14755627e2245d6aa952c29da3af4255c22ad5a4dcb7888ac295246ab472ad7b1575c8c55531048af4ad84d0cb3558ad0aaa457a49d5b591363acb348adc2edc293a4ea62aaab2ccad9189d2a6b1cc48ed0ca9a8650d26bb17a0df27568a9ac6935d93750d538eace2f1b))
(br 100
(br 133
(checkedBlock 6 6 9 0xed1d6424e61cc8352af496898d4dd6ab04eadca1b1de61cd562428328290adc4aaadd6ad01ab2d276e74715ab77994b056d3d4b3cadd569b)
(br 117
(checkedBlock 6 7 8 0x1569515651cab908ab60ab4958f14a855c9ea62f49b97a47110f1b1aa620e96296bd083b1a971f08fd2d073d558559cca9a4c7894b909f42aea654d268f13a06f4b438b18c11fe968355c7d5b17)
(checkedBlock 7 8 10 0x122bd143398acb04b1a9ab44a8a9cc6df17096a5662162a78ec8c2257a27c63236ab5282d56f2b46d360af9cd3e49d5f5595f8dc243188f5590646d4b174aaec2ac23e9655c9ca3a96af8b9234c429cab958aba5c9e222f44ad1bafa942c68e97a6c558ab48a5495a5e11622c9b3e9044de7a22c9ba39664225e9b84743a2c9ba6cab58ab612f3)))
(br 85
(br 86
(checkedBlock 7 8 13 0x506b223741799272b29bc8dd71509317a46d635dd668250c609767bd2c609435dd054a0b1a1bc63a2dc43a4ca995360a3c090d666e58d53a0a976f3cacc4deb227251d669608360d2e471f75c5c4a9412cec14394b1074125a8751851cb4348a536b04f770c2c4aea64f470d34244f3592dec7798a1c2c49d76e110b43b065b09)
(br 74
(checkedBlock 8 9 12 0x2a6122531372234b8fa0ec717262598539cc87a1891a98af27c14e82918bc6c296a9cc65a244af126e1a0c2c4f91b06bb1c5c873dd221d71721d064dcb1c7c298832b2759bd555f232228491b0e1919cd4e8b94b23e8327a44696384a0a46b2579385724c9382ba3e971757bcc54c46cae7bd05221cc9184884d64539ef23709171cc858c63cc93a6e732bc448b9ef2357cac8da127585791c24682446965705a94d1e4552d11f4b2bd4e4e4f4a5083a596354e5aeb11ba088f94c6b449539e95395abe2ebb)
(checkedBlock 7 9 13 0xb10c14891b42d36ed2167689b54b543ae461e2328f2913ad663dc42dee3cadcc74da747590e13e8ebac3ca4566bd0da1e498bc53a3ae729590b23aed3f44391b48d229d24685a3a3f51d4b5e6a56383ca95762a625b6345cb0963a0c9de69592d0a770c56460ae3fa448da128ba4ef3a59e48d93991a1c95a163842cebe446b31d91bdd7a89)))
(br 90
(checkedBlock 8 8 11 0xa313185a6c8da461c2889f5361e44bc8ea5a1d5aeb1c20e124ead8da7d6629c42d6e20d0e9b10b4791b11e874fab44195a42c59c5d3e9575b048d813a8fa0d0f2375823e568d895c5d1b70bcc0d223cba831069357c2c5794611791a8d064b4c12229d2471b4fbad2a3cc23dc22bd1317093a3a5e16151d1c3ca4c19d26898bbac938930de49a262f1b59af43c51b3cd365e852e62a09e48ea8d4a3ac28c51e5a10469a0c5d26e15681674b8b9115ebad2abb)
(checkedBlock 7 9 10 0x11256b845293a56c6c599174e91129717449234bd1756bac2b68ea5b1c8b870d1c8dd7c37cbc52cf227d471725e27ebe11c75a0e2e955288dadc8da722c4a9a861fc8f1be971b7081dd063cd2cb71069375c5d5abb)))))))))
(br 152
(br 86
(br 125
(br 150
(br 133
(br 74
(checkedBlock 6 6 10 0xab1538f9cc67a6ca19538f9532ca2d6b3779fa1c4ad56d70992f6a60a52b86543aecbf6a815cf2bd78d1c5667e2b2bb126bf6a9e32713faaa8e5345be9b5390845946bd08e4388b1af532baee96ff)
(checkedBlock 7 6 12 0x66aac2ac798e6876a81950e8b10eab52b1c4d92649d47518a321d763fc8718e31d56cd9f82ad8e7528e51dae28ca3dd5febdaa8acb1cacaec0e6654392355b345592e45927498e32a69fa4d0ebf6a9c48f9fe28c7fc9c50d755fe7e354ee875d91f4fc4fd1c7faa64cd4354ca9cfcffbbc8451c21c9f3ca95e221daa61c28cef770a33bdadff4b5e88f9dcab66a0c4f947a9891aac5595351d0ea5639fecb))
(checkedBlock 7 7 13 0x50ca78c7a9c854b11fa9a8e54c2e36faec8e8650d475046ad364f0913626e865ad2b7097726f6b1c35b1c2bd2b66a92b417994d7f817a799c4e652858de66f24d9a439435fb54c719a3fd962cccf24e6e3fcb14ae168f0f))
(br 154
(br 102
(br 141
(checkedBlock 8 6 11 0x10348cf32be9f881ddd5f9baac2455631c774d8c91e50e21d2a0e6ab077399e69b2ce6ecf0ab3899616538cfdce938bd943bbad7659ba4c48867acd1e39c9bb3d3658c65d4d0e4fc16737379593990f6317743d4d571f03cdb4e35b033a6d56438a8d7c4db3c288c9116510492b8a27938aace6132a9020aad366d0da1566d1e854ecaa8914a2714981cc8b3889336b2421cdab519e2bea5439e422cda0f451389270ae13aa71f16b3f2a35f3caacc6a7)
(br 135
(checkedBlock 6 5 9 0x2f74f24f6350c50ce626c83679e658d4f50d56c72962cc538e293938b30912aa7118d9e8308329cda18d2214e512575538aaec6d5156a1a960ab63bced6166f316b8faaec737)
(checkedBlock 7 6 11 0x4bc49853d4d57372c648d4731c659075343847acca70635388763a0d9e12bb094fae853d86c72303999c6353dac58ce64fc83438438e6510832898d4e484cf5355c7c9f8a331cad89125483b18bedfe7eab93c2c2ac93242734c89915695354e25d527a08249d42ad266d26e146750aeab4a86d539645192655975919c5924bca88a72ccab93cdcf309)))
(checkedBlock 7 7 11 0x122439c49515bbac6c9b88b13e7324d4e2ac398e138a4d7e0e6c91569112f5ace27092351122122ab328a564dd52a287752aa64db44592646d762ac46c829364a5431ec6a1a9683045d1ee6a18831567988ba39cc7998ec6a743c3c20c2fa65439c5761329315551d26875f8f32368764818ebe9115d5f6b7410a5538369c50ec99784bd4729c53afc91b1d22389942ac8738b26eb09))
(checkedBlock 8 8 12 0x15112f48a3e18c4a9469f64c9c5f92f1373749cde254a7648872a6a7192957fc6c75822ec747438ffa18bf04a9bd66f3095325e64cdfe630631fcad9bd9a22491acaacb594e2d7094aa4e4e05d98c83a5bfc22c835d9bc5399a5f8692ea594aa4dc30f0c7438cd11f43cee8725747419094ac2c48c52aeb478f93f12f51c4dd4d0e6794d2aa52d4d571f49e120b2ac7277992b49ebeab8787fd0c7f94397926a9031a447f558bbcbea20deb317e932ba326c6326beab4ec9dab3d)))
(br 113
(br 142
(checkedBlock 7 8 9 0x51d4616ebd9792f1065393f14e9948add7f0327a296a654d2db68cb14af116b37a1878a947896b6d1ae75cdd6f1714307fa1cdca1939afcf55620ca35a89b98c31d7c4283ca6ea6b708b5888b26e9f0feab5181fc79216bf759ed0d92ff)
(br 126
(checkedBlock 6 7 10 0x1573704b6a71f559355f8f726abf91c2428e835188fa4ea355821d6e14351cf2a352bc58e27cb11e291a1c8f88fa1eceab65848d22ab2f47514143cd57f0b)
(br 150
(checkedBlock 7 7 14 0x8f923a196e9387b90f5310f2738c243f96e2acbb32ceb5a8a9152458ab28cbf44855baca53f8a30c9294fe5baacbf43d6c5f8b59fd473714a5b952830bb7f8419164bcf5d651d532ed0e716ac5c8b875afe7e2c44188710e836a89326d6b211aebfa98b129abf938b58bfa3af4c728e9389fdd62f5b1c4cb11645d3e51d1749d1f5ea0d470b)
(checkedBlock 7 6 12 0x93aacbf8587113238afc14aab15b93a1cda484d23dc93a1ce2c98491724f4128250612bf16e85851c5d217fad4055a1c9b5b1460d2a375a0c28dd7378b824e7f3e83dea67f157273690612c9a695f0ebafd44ae97da888b246eb5b24f41043a74ba93a7f22eb62dc9d2a5061d69727e8b38b267ad5))))
(br 107
(br 154
(checkedBlock 7 7 13 0x12b42c75a4685c3c91a16c71260fe9f21e46cb216919235d8a5c8c93c2c216cdb1a8650e470f288f315784c8d0b12b216cdb1a470faa92329693c2c65a862ea9166c3e82ab176246eb40d0e49845a644c8994ea52938592b10f2343c9389124ce249c1c46f2a82ba4cda1b48633d4d2a0e35345c2d56bf1d624f37798873ccab9191f18e9bbcd238189b24c91aae1e31c91a1ea9a4eab85891aae3ac9)
(br 142
(br 82
(checkedBlock 6 6 10 0x28c8b1e69b32c189160cb3f482751ee51a265aab1164d88b26c53aee1e247371e69192331a9d567922e4d99655b245d8f30f745946ab14ebb448f3123599565d97c18d5679a9cf2f1)
(checkedBlock 8 7 11 0x2f4b721e931623b8bf1e73745a64458a71fe58956970c92c54e9b318ab3fc79bf4b74c9e40c6b12ad2e3fcf30c97f90f2fd6f03458eb3cc6497f03499c448e1e2acbb14396b2dfe2fc49a470f17a559762ad96ffaa9d4709fe2c493123176ff5e92318d6e798793d50c99a864ceab370b29949e9e686196b11e66632c55ef6a1a9e470f5589b21e50e46ab11775cdc43cf7558a3dd4f77fb2d922ac24cab45dd6c90ff4993e3fcf755b2de285))
(br 126
(checkedBlock 7 6 10 0x5b9e655c7ca98439ee24c379cd2b5324f4155849a557f0b12b40d6e4a4bb25250cc649b2dfe2d60a5a19673dafcac7f8950219bd2acbafccd562fc87176bd2dc5d8bb4a87965a947fa5293266a194112b5993aae170f)
(br 118
(checkedBlock 6 7 10 0x49c93d4cff48c91d5450c4eaa2574f333558a8cf6460e3514cd92176a578c5c64933a08438f2ab1965d83cc8454d2af755d96460cb6394b55c8eab0b)
(br 150
(checkedBlock 8 7 12 0x43c48d47638717f85e95671a9c2c7fa4610fbfccc63d0cff17665d4e161fe91c3c9994b4cd2351d8e51d3352dfe1ff4da9c2eaa7518e659e20f3458f343add564ac55c8ccb87849bfc3cd164db1c1e4458f2cd2faac4b87955b2e16a51e648e862a691aae4e4ad43257333fc49d572387864d4d230bb2cea72b2a43acbb2b6aba99e3278b88ba4eab12655bfc459362f437b24e61bc4eafd260f248cea4391f2b8de430712b8459047133a4c49e56a1a9a7355d4e1695)
(checkedBlock 6 7 8 0x3cd56255930904abad924cc9508591933a08f2a555c5c40d2332e524cd430b73986f5992b14f434ccc75f0428ada9d22b7bec8d570f))))))
(br 85
(checkedBlock 8 7 13 0x66d043ad56075324626ca5968ab98bba953bbc8ca9a6ca58ed44918bac8e3a96b849195da088710ec7aa8c72576329aaa94b5396c2c1e21165a26e7376d4ca9c8d2a0af5327a29c87106b3234b54a42c0ea3ca5c40eee670954b9bd364dce64b47543d4cab94e4883ab34a9a46ee2ef0331d0f23aabf42428dd4c9188dd5541a9b1e1625631e1763053cf6c723878586f74f247570c7858becf647635ac556427bd4e0735)
(checkedBlock 7 6 12 0xf10974b5c31710f25ce6265e212da9a64106991fa90a5aa52429694a73a9a5c12d3cb1d4aa32bc2c5fa462fc5fa5b538d9353f454e172d26abf638a9c2de28726a26e87a9ca325cae0b3aa92a40d1b5ad639ac3c85ad4e6cf)))))
(br 74
(br 107
(br 126
(checkedBlock 7 7 10 0x26a1053579aac4e92d55c2c5e98640d0b5f896a961cea70b559e31f095bfd864ad0b5e90342d7e0aaaf5e73710b9a89ac9d3f079d7eeb3395d0479cb5571104b666bb7f8bb1febd8587b2669b03a9fd369989ed7c15eea7995bfd861ff3d1964d95f9e96b27b5fb3ccca194b50d7a4d95b1274b50d7f0b14a2ee6a4cc11e37cf6be15139c2ecec37fcad570f)
(br 118
(br 133
(checkedBlock 7 6 12 0x2c49caaa5351196af40712ba4d7ac90559693abf29a2a6a190954521a7d9646165a791fa5c2533153a6c9e8252d3324739aa87fa64a19432b2b8d2cc293a56073b9c9d170939cee72ba9ce4458da3c8cd2ec79a9839d4e4f4d2ceb7927a9c465aab)
(checkedBlock 7 8 11 0x55bac6189f30d92186c9a9861b25fe3fc33a865ad4396d4d572b2aa2af651865d943559c5fe26a2ec651e6caaaaad3254555b0c8c95a461d7275f92b4cc2ee5aef1534ccf225741b292b96c9ca98cd2feca77c8d571115615751918a6d44a1c846594655ccd92788bb24695aac0e72b55bbc959330bba99572bc2d465b17))
(br 102
(br 85
(br 154
(checkedBlock 6 6 9 0x13309246266c70f1324892742c889330921658e470f30d0449d0fa6927b08b1adf7912ba68f7a9e0575888ba93439a470f0831148911123bac3c958a9de622bac24e2c9)
(checkedBlock 8 7 13 0x11f1e727266a186f59a562c663132a991c3c3c830df5531723e8788527eb19ec9fa6679af953110a0aa70b13385895a664910ebe9b3c83ad35752649caa4859234448f92643c99c453685d370a24699075c2a4e54e1711b28a191749c2eea792088590b378630c67991a645964e56d538589593e791cc872a68592b4cebe754dc44c248d0f2a6a8c5c52eea52d3354eab0b085dbea62df5f42eea1e7372176f21753b2c44e32d))
(checkedBlock 5 7 7 0x1112943788f438c62069345d46bf1e67d8c91e53a1d685a7c30a2248c8ba46bf38ace5abd))
(checkedBlock 7 8 10 0x23e3ee4f4d11f9b9fe9901c6a33924e77d370a0e2abbac5c7d8a6c5e6e0ff2b2edfe3ecb1ab695c9c30ce47da5699a860bba1dd6467155c3c9b9561f7371752c8e23096f12b54d233dcf4f2ab77c445f9750f25f9c53a24c0b767a1a5629aa59752ec314752d533294759e56bb7f92352c52cc2a9ce4a0967a9c45570b))))
(br 119
(br 102
(checkedBlock 7 8 10 0x3dc8c43d26fb1097da8c256cb8b867858cb0c943a6c9f1124c917879924fa4e36b5093a4c5295b49bcdf68d95348c91cf4b58b84989b79cdc5386f8bc6c8d8f61129f24dd60f649cde53d26f37db561eb31f6958fb87a3611b3dc3e461271b09339b2e2e21c9b24c5e90e49a74266aa1bc91a8e7596b5616bf)
(br 94
(br 150
(checkedBlock 7 7 10 0x598a3bed0b51976730578891143946ab0bb28d1e2cc51df685a8c49917a2aece612b9e91f42d2b25717ba9cd56410f248cb1a970b2164de22fb51841c448bc6c1de1620c1e461ba9ce2ef15d92b48c25c552c8f221c299ccc31155a9450e1e4451ba984ae2287a7e8e2cb2714747918888a9c450f6717f4785911564c2d34a39461648d904789553e4f557752ce24eea4e44f926a3dd5e255aee2eeb)
(checkedBlock 7 7 12 0x30c3c55c6c27c9d13aab87b8411748c2ce8e91c3dd667ba875c8d3b3d1563c62e246eb8884890eab122bf8dd14558ab9193348e2e858b52ae364dc21557410a5c6d7624556c984bb449de60d63dacc9394e1950eab918939ec3dbccbb1277995591aae1e2ac87bce12fd))
(br 106
(checkedBlock 7 7 10 0xa72d28aa587b44a749184bc8e1e54e2f3d08b059249cca996824e9e4136a949693a54e1629e369b216918229a66a302690d3452990b76829a767a910531fa735586d7092b1571b0874e87b51c2d36bf)
(checkedBlock 7 7 12 0xbb4ac9f10b64aac4391b4f93221c1861659ea66f08788b25569b11b425411e52d55893043c2d06ab5a88d8a5a5a57938a58baad761570b096c2d3a2ed2b55c257e1570b045c878db2d6245c22e63afc6d7642d1b2ca42ce646d0f430a74d895bdce75355c2592ed2465892b48d563c4958a0c2452cb64eab5d854d572b48d7efd))))
(br 125
(br 102
(br 95
(checkedBlock 7 6 10 0xae31a644c9476a8a3b54b27b0738f8ae22c7b1163c98caf9cd4eab039aae3e8582ba8c1370b96c468e7510e42d7a29b1f42d1155a44318f68581cdab2f0b36ad1d2624d570f1163d9233188d9c50e424e71ab2751873975446466309218c849cc39c6ce2875392347c3c8732be794d89198c732475538a9c42daaa6c9d56c9)
(br 89
(checkedBlock 7 5 11 0x6718c6f15e3eab09a935aa9c44ace6635593905e9c2733dcae5e1353d9575f87a9c4459e33ca526aab2b86aaa4713848f95667a6cde3cc32a1e88a0d27370bd1123cce24db56120a5a2a5a6512ba5a8b350f6679269b8882c6f337927372c62c6670eb2d54b561f4726ab28e24b4a39e7656a8559aa595260ab2b8de2247949dad6520bce9a24c51c58cfe6f79926d5063afaae1f27)
(checkedBlock 7 8 10 0x10f1ec39873558e13d8558f27349c4b8ce399113c964c612b39aac428f2938783d846e573555964444f64455643d26675a8a28a6906366321c514e2bd06d1cc9fa36790f3272082f927318e72b21e54e133d3887b122730a9abf1b399c43991b446a604f2a2378d98ebe794daad92a7)))
(checkedBlock 7 7 11 0x26e85a229b2365894b2c4eeff16b46cbf2127fd364e21e16bd04da767a06364c6c4febe439563ce1f3d5d9454f41fef11517f9967a713857a13d275373913a5ec6c19e9ba3cb424e5e0ce93a392d52c3c9394d5ec25664b449893a3c3c938874e92d49d470b192156c94e97a2ec91216a3d54368ab48b269a49c1769343c2c4d90f4796c257ed5))
(br 126
(checkedBlock 6 6 9 0x61a1e21c4b562c35fa3c37bc4538a9cdcce7892d9c9234b4f195840cce53a6c4b8669d4ae184b1339cc85a4621291a9a1eaa42c4b8ce9b16799a9695b0cabc8e1eab)
(checkedBlock 8 7 11 0x5d28e9b19e8bd448ba56256536a6ab4dc2c319064394a0755fcd443c6c46c8dc3e6a70a3d8648d0f12387d04a886770d5495a2e296a6a892b2575385cb433903379419591b0f2488e229d3303aa895a475746c4b8de0e3551239e9e4ae53d4d554cf6387cd556cd16a7891b58d0323753558bf187371931b2360c96192279ab93712355b1aae6a4b51b10ef12369c88bd6d53968f112b9cd5495cb4446aa87b1aae16ed)))))
(br 62
(br 113
(br 106
(checkedBlock 7 6 10 0x3dc4eadc46d4e42d46fb12b4c93a22e859bcb71237e9952207ec8d0b84a66aabf0ef20c41af61627c95bdc4f87592d47378b85f8eb51c5c2fdf70ba6ad4a68637b94a5f91722f4d1214d9447b936910c60efafcf4a29d5b848d33ae88dadc7b98c4ea1e8b111237ba4249d21a6c254ec9)
(br 126
(checkedBlock 4 7 7 0xc355432cf2106c310ecb96a9452986f1256bf)
(checkedBlock 8 7 11 0x2c420d3e518bf549d442eab3913e519522c4a314654afe8b11085a8de21e42a68ea388a9420ccb8b90b197175882f5de1d4a3ac59627c28e8e93af5070b1625b94646d264f8b7146ffb589f196f72fcadac51f17a6ad464853a144c90ab725aefaa84dbdcb71def11622c62e2157ac95285898ca1c5c5b9debd14e3dd968bd444845ea8c57c28cdd36b17f9372dc1629328ea6ef32e2f3911b5b9374ac41a6eb725a97bbe2e4dca8cbc32e5b2113626d96f77fd356b1d)))
(br 119
(br 95
(checkedBlock 7 7 12 0x1325ecb44c8750c93aaa412d51b1e168da659a28e91c3c28c9996c2c2cd32475271b5ed543889326c85a75622dc85b259a46c968e678d343eceb46ce628ceb32c457a4ad237ed148d91b236bd216e19692b3ac5b9271b8e851af495a4624e371d88ad44593a8790f7d92324cb38d85aa4caa8935aa6ca28f14893faaa8e16d5)
(br 90
(checkedBlock 7 7 11 0x46e9a9b08f65c5c658eb17b0b5191722e8f13e54d371b668eb32c9b2dc659d695c5c5b97b0ba6852b2c64a6e232d1664bdd64d896c5c87a368ba4d971d0cd4bdf6335d61270f1d71714e4993f1b5981074b5bc2d36d5)
(checkedBlock 8 7 12 0x3c43acc988c8c4a68e4a6460f1a38f191cf57a4f4b76a8fd236bd355e70f0bd42a8a4fd0f19b1b6abec7d8cd64864c2d8e2940b132d559b0f10b236a2bcd9a0c75f42daac95ba6c918a3528879fa3f54a7922e11e8576b2562cb22e3f4cd13ad52f6463cccb46c2c5e631e46fd25a9eaf448e520c29f969470b14dbcc4fc8c3cd2342cf6aacd14a25d1b27a9d66b561e28c43d1b5e92743c2bc6d26cd1462749313b4766b55f61faa53549eaf5e2b3)))
(br 125
(checkedBlock 8 8 12 0x38488a161d4e2bf22267885a9442d4a2727758bfd9642d115fad45ea4e6485489d46cc74cafc93a8e43d1eb3968b12f43255221ea7588855e99458939548b124651afd3275aa84da4d0b46d115a8aa99351054936a7648b329ccf326a31b14e5996a51cc91923a97ab50b3678a75e99553110bd2657f0ba2b3478820d0b3d388cd7088789b8db344984395549c6d372f5a951514a52d44bd2784a8c3ce4e43d274e90f13629d271b5ab35661270f0a6c9d230b0934e9c449e460c997c24aac6d0f49a9d7ed5)
(checkedBlock 6 6 8 0xb13b44c96218ea90c354a5c15d5228d32bf3ab346386393d94bf61e31c4c95263a5e5a64a948b8cf45ea216353858788cf47aa48195161a6e3ab5))))
(br 119
(br 90
(br 142
(checkedBlock 6 7 7 0x50dd6b70bf759972328691aaca9a562dcaccbc96d4e363ac7baae471116650d26267435295351dd717)
(br 150
(checkedBlock 8 7 12 0x10eab0bd3ec75b5527471666588755c8c659461cd260e6ab2654a59c49947471564caddd607549906bf4394d0369d4ce930f749a647baac20d5613c734cadc6a9539c93387832d8d5341a1d370b14628c4cb2c46d26b36695316655946d5059d7e36719234ac51d8d56a28b32eccb17665a8e8f7552c5c51956216872dcaba5865bdca316e5590f4b528a3c3c5b887a9c6c5b90e59d47a994b54d4732c2c5bcad3711)
(checkedBlock 7 7 11 0x5110ebd2574d1f68b8b324e3628c930de5ba6e1624c4b93651941499d49ca1c49af45192b658932956717a2b34438ab958ab918166cd8dcdc65956196a5a2c8e2e24ca3156a0a94518d52ad064cd1ba0a6e16ed)))
(br 106
(br 95
(checkedBlock 6 6 8 0x4392b55a75371116618d464f557172468d84db24f1a2865156c93c67e96c2c7d9232749359896af449a45570f)
(checkedBlock 8 7 11 0x1171d62eaa6a5af37d9233cd070f12646c788499d65b0b4d92346c9187b24de70f5990b46ca355b1c959224ad1709b95c2e5a28296a9452a0c4f53a4f4fd3286d3f6829155875c5c28e730b7891b0eb46d66cd87adc3acab14efb43e7a48c7d93d87acd9a51c7d89194748d66cd87cf4ca147a2bad170fb48c3aec6b366c3c6694e55c6e8221c1069d1f69787b365abd045d0e9d7588742d3612d1c69d52bdc47ea6878ed536360db538ba1d56c9))
(br 82
(checkedBlock 8 9 11 0x38cfb2ac8d9c642cb338e2279147166f37da1e1e6c73268a27459c6c2dd069996b3428c871e62212d9e92d88c8ca594396c2dae27abd95bb490a5a0e35d9577564851943baaede246d2317a3dd56c90a9a46f755cb622156a3c8c166652aecb1b17655a8f43136658b324c79acb4f8db342c7230f34355cf61f1d0c732c63bccf22cde22ecf327a7bcac7983cd8cf14b6a71f0659e679a5a7b0f2de438f32970f63851b1c8765c8d56fd)
(checkedBlock 8 7 13 0x15255cb424647526b3126a932b342ad922ad2343cf20a7758eb46d6e194758eba1a477546d670f0c90f631c3d6e3ec43df6b30de21eb328a757b3d668bd27a90aac90b25da7ea14918ab12b55afd3a0ab85b25da0938bacc42ccab712642d175b8933aafc22e655bb259a246972ac558e320d52bf32425ca95f99b2d1233267a85166538b34b8eb384d64ace128e88bad7e23646e467da9c64aad0e09759c5c419270b669957b45))))
(br 107
(br 82
(br 126
(checkedBlock 6 8 8 0x4cd474b0f7a0a5b110f7b6ab2a0c2cf112f5d8f142cff418ff17a63c2ccb25eb33c8acc2c32c85e16969e9e5570f)
(checkedBlock 8 8 11 0x11743c2647d976445568710b889e4be2a49d1e4195332107dbfe7b1141832e2e91c3c4e49963c2d9b2d12327a5bc5c2750e7b81ef41aec44f21ee8b1e65b0b55bb46185dc8ca8d2dfe1feb7246b31164d8c7a5b0c9998ebb3c842bfc95c5c71af5922a5432462a666ff12d99c5c96837b2d52f70ea5ba8c378c753829cc28521e96c456e795585d98c5194b41976990a7909ee4cc4ccbf4351aac2eca1aae470f15355a5650d535dc5de31d))
(br 66
(checkedBlock 7 8 12 0xff32422cca3feaaab0abaa871649ac43c87aaeea1c43d93b0f0b22288b933879c4960c2278aea720aad6e2ac24d4e48d570f709e41d6275667f42c539c57a0a273096b34dc4eb256ecd0bd91923485fe48cab85bb43fd0b296acc7d562ccab2165bb361efd)
(br 58
(checkedBlock 6 8 10 0x22e27d6654b3415271968fd1f69f0719691f42c42e967921e85afdfaab063b348741851558bf126c70f3445163ed2737338bf21e43cfb1270b96b1c8790f42dfa1f6bf21e5aab38aa6aabd)
(checkedBlock 7 6 14 0x87adc85b24888f37e8bf1035fadd321acbf0888bf18ea9a1ce32d858bf7e8c416f0f0bf0b5fa2c5b899a467fa231d246afa1688cb4e243ca9c2c95a17117e9e55642c8884b419ac81a1688881a16fd2ba40e7e42e5b1141851cc68b0c38788385a46ab38afc5b88b378fb18f0f49b355243c75c8cab1758e855d76227e9e43f4f2871f65b8631ee462dd2387b354ebd))))
(br 113
(br 126
(checkedBlock 6 7 9 0x10ec710a4ac43c2daab714a2956ef110b47daa2ed4a2471f5e91f49c428889538f9954ab75188fa468332deeab122558aaa457a4dc65256438915590b4cc25aabf)
(br 106
(checkedBlock 8 9 10 0x246b72fc558ab5b88316e915fd04b506a0aa2fcb72ec5edac90935a8a3c5caac2c2de82aaa457ebd22e49c2456f17a0885af5f612224636bd10b424a29d5f91b3dc9b0f78bbfd6a156488bf2acad8a39badd3b1764d342de1649c2ad930b16f1711764cdc2de6e8585bc2e3e42cbb2de2e835189caac9595629506b70b69356e1fc26aad4ac9055906a530e2eb57b885ad40ce42d1725cace29d08741c257f2d)
(checkedBlock 7 7 13 0x10b2162fce2ab03143aa422ea39c5115f994a51391479093608395afd874d8587b946135874d4e62eb52aa5550a26e388712456e856485bd557e2f4f117664956a30969e29b619925bbdd4a28717143b6a6ec325a4bd4312d909ef2b2427bc8ea2ff13f7594754d514dc9fa8ea9a6e20c4ad86638f8a537db62e14d2665629d7655c8425663a6bdca37fadc12d99c84f74bc5192f2724cc86a7377fa6d6b1d)))
(br 125
(br 106
(checkedBlock 7 6 9 0x2f4a587cf413b5f88a8c29b472caa6bce4e33d5f09d295e649c9e1ecd1563849fc9d260f631d230b5181cd8e4b53d93aac4e9275eacce2bf17a2fcb532443aaabd9799a17e9d3345e9920c71b5a9342fccd2157a3353ae1a689d13643aa42ba9d93887335521ff4d57c499e72fa8c3e7aa7)
(checkedBlock 7 8 11 0x384498a3c3c549d4e2bf24e29450e96ff6597e2fd36b517a2364e47163aa45eaccea51d0b5a8e142c70acd4a10f5ea9c29d7a8510943ca749d66a59e8326a32f14e4dc64a9e5f1b10ea88a3acca770c8c498c765c2e8acd))
(checkedBlock 7 7 10 0x85bb4166549d5862fd32cd0fd3c9922830b0f754c744ae4631e1e10f232575396bf556a5043c0c40c43aa71bb6b0c7b90e1e487a9aad3630c3a93626e3aab22e2ae3aa55495d13626d325593946d0f5512b558669db4da9cb616b5))))))))
(br 158
(br 74
(br 125
(br 138
(br 147
(checkedBlock 7 7 13 0x71b04b4a8e2f2bed8e821c678c8cab1c6789632c4f11c556f3acd0c90837acc93059d1ee2ac9cd8216360ace6e171a3af5e22e2c90e229ca0d8cc6bb06353af5fe2f3350bb4c89f1cc359264f19c57568bd2f667af97d5c46692379b1d042b5e35955dac23429d8248b25c6424a0b3484ac4334bd3788964a4556324b1d049fc85ff4d)
(br 161
(checkedBlock 7 7 11 0xcf15f91d1417a2349329582d7798438c62f53ed791b8caf9ae29509266cd18fb1a4691a08a98a7af86494b5f6bdb45bd1657daf4f27e2ab7791d1642ab19e4d5235595910e79975aef114757d62324b7ac664aae82ff)
(br 154
(checkedBlock 6 6 7 0x57d6353eeb410ffba899d359a5e42edff75a79534dca695b54f133fb6c84ad975a78a9cdeda54cffa093754f1254c87d3c57ccc23446aad9a0e2ab64d8ef311)
(br 119
(checkedBlock 7 6 11 0x222b8d8e6e9585ecdcf149d1c5297a294992f66e053d7d6351ca3dd5d6bd78c8c669115e891a66a560bcc849374992b2d7372131f2a6931d6a792b47eb2a292b2c6afcde13115e88fd048f8491547309214c492b9e57a0927335d77115282cc447115f2bf115ebac1aec606bb1ab3115eb5e46ab)
(br 175
(checkedBlock 8 6 12 0x19e558b8afb539c8c919eb3b5cdc888c94f99e08899d9b63223095655678cac2ad9a35d82888ad335923344f90e33aecc1528af191b8cfdff33051c44678cd5597d7fce66e4e49cbacb88e719aab88d8d091c759958a315958aec3fce26715917a2ad9b71888cdba9e4668e21cd6209f2d90635ce6bd136cd88abc6bb06665649b94f713ac5582aee25953b349f8f12aec6bc8b1acb5c5898235d9b752b22eccd2c54e2c4c16bce6468d)
(checkedBlock 6 6 10 0x1ce5ed639bd3c4e56b4fe3e95d641929fc7d2b5589cdae6e7fd3444467ac42e3634f926c19b9ff4723e9b8678f14450e2226755c7ccc8ab33e6f21a78a3cac222cd55c7c5599eb1cdce753))))))
(br 130
(checkedBlock 8 7 13 0x55daca08afde55960bcc33d476084ce5e1bc5d67a46a21576b2d651d4db8859af438aacd5306b2f3938bdac64b8e12edcf6b16ba8cbe131f2be0d71c777b4cfe861af5f566722ac245aac1938c125a9381cd3ec1a2d0ca38ab9b81658258d7dae4dc2bca560d7e8a2c4a2aec528a50e62ca7e8ac193ce6e2139538438c92ec48a7cef77978b12f4ab9bbac35522a181ec6353b0455aee73270c99c885588af27c9d60b5ea22fc6baac6a8d5b49af2f1562cc57cb2a715e4dd666f60ce5c323)
(br 102
(br 136
(br 56
(checkedBlock 7 6 11 0x2446797a485570f3cc2cdaa2fd3254c19d262bcdd565e92ba8cb43556633cf349879abd325e819e56d54d556790bd126675384ad7e5915957c39d4e1e9c8ff54c53d7d599599d561572b3cd5e8d146559334e49c93f91d140e75355c243fc84d7c5ecbd333996391d454ec9)
(checkedBlock 7 6 12 0xaf2fcb1aac2be6355a6c5f8d73cd5e3cd2d47c35d5f3326eaf824b5c8f99ce72b558ab256af1ea34c37919254431b266a2bc51afc6b8375faad1a14a631926a9ec871334fd37a696b2fb3f4dea22667b23e99a1e9e12e3390f1f07b39a9ea64253f2bc5399c6a863234cf2bafaad36590f24aca9b2556354930f2a53f8790f2930f61e526b30f21cca9abe79319330f2a73daad3641))
(checkedBlock 7 7 13 0x14129e33cb5aaec7512569b96b22caf9234de9e6728b2b55c842746a9562cc53cceab30dd45f879b556650d572da0824ce75390c3c49927558ff958ad10ea724eab648799bc933fe8215ae70ada9aac558b3798ad7fc9dc226af32aa1e624eab6b9a8933269a2d612e554e71f35ede571921166321e73a1a9c5be1e5566e93a9aac56864c9d3fa6bfe4309))
(checkedBlock 8 8 11 0x147121bad4c486ea97b5c97c9ca1aa2ff162909270f6418e62cca2aa673979454dde6ef60c2454c9f2c8aacbdd67f8b1165ae13f2324613f7797839907450ce4fbc68eeb1e624ea65bd6355b5caca6e979454de8e2ec57976931752caaea70977c44708cf25f592ea97d4459859d1ca560cb45e92d5dbfca08bba8959182a596c9e1e2ccbb25a54e5e8723e29e46ab33c5593e0b3455392f48c3c87923eab48dd491d1491a5ea3cb5debd10e54c648a55151a635387d5ebfe22d5))))
(br 113
(br 130
(br 145
(checkedBlock 7 6 11 0xf32accb2ec43887b89433f4a1d44588fd38d868a192712724e4fd38a46b2c32c296878d645dd867e9c89cd66a2d703eac6722f4bb09f57d141ed4e6bcfc35e7f35b095535c5568b610a51f4911766197a9b9ae55bbce6a22ec9f25b4713e11a9f53cfe86eb)
(checkedBlock 8 8 12 0x5eb5c27e5f032665c68610a27cab38cceb2848b113958aa42946f4f843a95762c4619464f9c5924189cac44f9927199d45d625a58a35af1716b7ea825aea22452e3f5512c753439334b415733649c458c9faae176c7917e8b1ad6214559c45dbbe466691ac851afcc304caa7511633f0df6361a6c1fa913c4babb10e16c4f19d922951a1bc3dd8c2951a245fb537baadae0a898e86bb2a62ed4a06da99c592ab1617e8cb12220d765da8848a945882daace2c9a1b0e131f))
(br 138
(br 100
(checkedBlock 7 7 13 0xa1a2ea51a4236121ec8718c419fc29de63cd234383f98e2e65528d203d3f97523791823055a29c53aee4e44422ebb15f566468bb5cbac110e35cba294f2ad3f88715a6f15aff056b5de6182ad43c7d3641222609270e7178488d26c93897bcd36c15296415d5610f5912745d4657d3ebd23e8b94391aadd624f717fa1271)
(br 94
(checkedBlock 7 6 11 0x13e27e220c22ece28729e46eb3fc60b5c10e35d3e22d4f234688ba4648b5c91bad7e1846b9e47f9c5574309bcacab91855cdd2d25a29c53d64f227c0c355bba1d5f232a624ca327e5e10eaf29e46f175bbc9592b389221e74155879cbde22e35f2d2b8d6ca08389ade22ed83591d6559e623475956796b8a19ae8d5dd864727)
(checkedBlock 7 7 10 0x246246713c53e1e41e6c23ac694251a7124556ad196175ae20c3f51635cf226c91bf52ec312d1e556bb88877b2c2b8aa505fa127a0aecb2ab488f32f23beb31722eaf8d7319de093bccfaaf2ec1e576d746c8d82a5)))
(br 126
(checkedBlock 6 6 10 0x15f51d7e4b44b6a6ab8fc249193e2356223f09256ff558919aef10ff95a3e91aad761ae7995616babbccab95cb48fa9e47d57236192f1af1f0ab84caca78b30b355a2c8d7f11)
(br 106
(checkedBlock 7 6 12 0x1ff2102ccabb0c8e4e1f5fe1d76b2b6b0855d8450cd2bb46c8e8a184a89c4305deb68c113e5d8ab64ada71a8bacaf8c32eea2ff2d250464a565fd77510e371afc9e5b171fe2f445d7629c9f5ebac4aea2c39192312295b0d7e23e91bac9995f95bfc7f8eb978bb3ae3e870a92669688fafaedfe152c304fd464623ebebb75c5d9248c2ca463dca7937b195c7ba1e3e8bb0c8f92d8b91f91bad5711)
(checkedBlock 6 9 10 0x1aec10c14685d96b95bfc3c89f48cab5dbace351166ef2b2af9571861bd57672735f958608e351adc9c2a8fa1f4c223c872bc5195e4f9f4e22bca315f452c8528ff48c5dc5e8a59a888bbaddf11)))))
(br 119
(br 145
(br 85
(checkedBlock 7 6 10 0x11f50c29c43d6e872717ad717a4b6b22c34b2d2b8ac35b939212f457922fda2c5c4697a25c8faf5d658c96af5af1115e708b148835a3eaf15bac92d14b75a7888ac359b1b5d961e46b984e106e9125647dd62464ef110635917177aace4488f218cc22cc44a6122631ac8738abd7b15)
(checkedBlock 8 7 12 0x1370709cc9d5e9153558245a9c49cf645ce149cd6a314b56daa182a5234d545abc669c20e1459bc2eb4f35d278789cc9de27bad88b95c938f77896c15f458b9ac6ba4e7ba5acc8b91115f176a858afe2a2bcf125a3c8b0ab2a716131abde3150a715e83438a3a0c4894ef114f453d94727496831ddd47aab54a5ac6a3bc53f115ebac8aa8a1c3395144c8a52cdc363378ac89fb1b5c9911fac8636ba1c43bf5e2cb))
(br 121
(checkedBlock 7 7 12 0xaf15eb314557cac296af8b8504ae932964e0384ae37c9e83151274268296c5c1ccaf256d796c457aab06bcb5568881cd571133612c91aa2c691559761565dcb52117a2f5573784893a7c939ec9ba6d9b0f)
(br 117
(checkedBlock 7 6 11 0x256324968bb27ca378af65f111552f4b15f8931434ad1fa3873126bb2b2564f2a30d69f97af5e247d57150b36a8632f42f4c6b3788871aa9b9e2bd49aa60c990d0d5355c3c2429ba4c499560c16a98caba5acd538785d9aa514ab126598b335d57535ec44598b3a9b065a2ad53334a9b559317)
(checkedBlock 7 6 10 0x43c93a8b172223c421c96b5e12ab8f8ab8789092184aac64d1457860b5e5a3268b338bb2c3986b95ef14f821eb131a3caf15e15e63529ce2e35ca29e29f12da2c5d762861ce6f0922a2f62214abb1154257673a1b5c176d714b2eec309a1c5c70857c7d431ee58e3e730e61ce2ebb8491f2ec8ba1e55e123c45dc465a736bd4d572b))))
(br 107
(br 149
(br 85
(br 127
(checkedBlock 7 6 12 0x2b6b394d06f19d96fdb19210f6244de968bd063b1b2ccf750de4ccce96ce6be54410c73056a44e63c98c31d8d4f5fa1c3c669fa57e6616387a5afd61c44a1975afa5a05f1adfac3a58849fb5b246bba8a6717)
(checkedBlock 7 6 13 0x4dd2d24e9abcc78c5466896c2496b351a26ecd7ec449a952ac85398c9ab2c9a8adacaeebe0571bca1abe63769434d45dd7c1764176a22fd39dd455e6a5c579a8d640bd2bc470a0cea7af9755e66a0ce5f9cdfb630ae13c573d8a93f4de47cbb318cd3b415ddabb09976bf4e76da9c3c5d551888a8bb5117e9394b41e6221e5da1e4599bd4afd1624b4a89ccf388a36da4b488ac21844958a36b24564f17))
(checkedBlock 8 8 13 0xc348c8bb2445d156191145d928f0c3849230997e8112792bd4496d7d7ac3878cb162b31966302eafdfac38bd4c57e2a13318d1ecb17e1fc969fa3862abf37ace2e32c31acd3e19a4457a97136c97988ba1e7f3b4938a3abe6345d4b1561cdc5e9211628d22ec9658632a2990c6bd16257ca9abf41318b191a35762227ea9405dafc3d4a5ea5cc961bfc5d9922c62232c7faed32176ff3cdfa3241e6b29f384acbce2af1))
(br 85
(checkedBlock 7 8 12 0x13326a29f7ba0837d8c49e9eab8fdacdec5aec20f6214d2f1accfe0a3345059b3526efd88bcca8a7e4dcb8aa33fbb8a1a7f15b093522ae12c288d46c658d7b20a8acfeb323020e6f632a21ce6a30dfb0f9989add4b0c143b6c6a8c4647530a1aa6aca1273588a0a5b6d54899c4499a9682a45fb17)
(checkedBlock 7 7 11 0x15ecb1963ad6645cbd272a88b3b1b2e466f26a1666f4dbcca9a2e828599fc70a5d960b6214c6971fc6f4db0c48c20c60acd7aeb26cde17a64bac414c979a6d0e2c4c910548d66bd3d9051827e96b829ec7087b21ca9a966f82a6d869d20a7585995326a70d8cc6cb20abb918ad20a56a6de6f1)))
(br 85
(checkedBlock 7 7 13 0x4145714a15d924552297192872223260a76879184917ed6421eaa48e1e222b098491091c553343cf254cb7c8ea2969c6b21c406f15eab350cf2338d8487a4711b1b344b95258c91a1caa0de913c95348ccee11034aed6297438b9631da3f65aaaa0c505da7ea44968e1a0ab44db26a709)
(checkedBlock 7 8 12 0x14b30c84b2433c8730e864269705186678e11557e9558aa5ac35f88bc25923242beaea5b8464b0e0b530eb166e1b1823d92eb246af2124cdc23855e162579068d266c9759be2e1638abad9e1fd512a33517e0b6384e6691c26f4ba4423c4b99457599058ba0c378c68bb258737091c550e679c2f1))))))
(br 86
(br 125
(br 138
(br 147
(br 176
(checkedBlock 7 5 11 0x3fc5d9a4268d27357a3448d7a08391aed4a7928e08d13e55578378834fd6ca73e9e57af1031a8c930ca2466f46bbcaa27c31a9c17b233ecdcf2b11234c9261cc6324d0e425560d3351324990ed5055c246931a357624c49a649aaac3cb559a2bcb89f4518a73cd1c578af468af2468714e6aa7cab3cd657a7117a5582aeb2794f9261e54a0e6932ac5d9371cd2629556630791ace655a7d1ac1)
(checkedBlock 7 7 12 0x51c60d64a38c1da4b98efc1d768238c559e607948aad7af1acd0c29e820ab27cb3afabab1d066e156912bcc97885ea7c4fa8c5597a2f53e831465d9634fd4e637fdac1935978879424910c12c723590bda45837955857b24c13bc3c55e84982a779963163b8cfc7890964a7cb3ad6b489f2e2a7b198dff4d))
(br 119
(checkedBlock 6 7 9 0x9b9e23ae569f0d73c9aaf3132265aa1e2bd0b0a7e8e47ca7147475ea1dd627c58cb09e53ef16bc8c8fa6e29c15d22bf91839a9c5ea1c58ea72b161a98ebb5cde12039cad775f057b19615ec8daeab)
(br 154
(checkedBlock 7 7 12 0x1534dc71a6f4f13f43ea69bdb4b681647952aeccbbabfc9b973ca8356c6849fea74ded22bc3fe869bd8ef242499d7c245ab63045a1cab336c684d4c4cd235dbfc11658cff4f7fb2eeb4111a1160ff45b2caa8d2b24ddd62668719a65d0dfe795889f26ecf11a33e6f6310e2359e4fd1c1a6c6ff0d50aa18dfe993cb34e361)
(br 161
(checkedBlock 7 6 12 0xd71599fddc35e7f2b0f14fedaa7c8499d04295565de662adae0cd296c65e577acccc1aec9b6979accad4f5f14129f218795995d4c21cd7a7c8c3ce820cf27d09b09e3699595353c0a745bc70f5991d1ca09615066627ed713f6b87118d3f53dde46ff)
(br 175
(checkedBlock 8 6 12 0x6a8e7418ab15673212f31562c4c11e54a22cac9e5926353cac07931b24a50672ee7931bfd4f33192324b1156c1529473fca090ac9a6cdc3fc7f8e6af1feab14aac9829f998d79194748d0926691bfce25052112338d85090c691a42ff418798e37596184cac18d4a0ce5792c9f18eb20ce5d4f2637fcccb0959788f1585d62eb39071458c7617fc8d4e5044cef34d0ebbd921306da324c1b8ce4306da84d866e8d)
(checkedBlock 6 7 10 0x8d3263e59c9fbce563fe6f4d256242cd0e664b3c18d62e78f87f8ff678cf3fd624b59b712c6bdd84182a55599f219bd4c7f937355221c44c88498c378c67367cdd621ae67cdd8347))))))
(checkedBlock 8 7 13 0xab33daae1282a796b0a7678a743831a9d5761b1b34a99539b84dd56cda7c843ad267f84fbbd4a0935f9515da442466a14e91a09e2eb0baa5abba0bfdaa3fc368d20d53fcc69924c2a97531aaca296d0454d4b2166c3c909c2243535884991f5555624ca323e93aad927123e5364293ac50a3bc459064984906f20d5e5d44b847f8870ae830ca36a9d561e46d58832a826d073538731568224c154ee31a0dfe8970b354a156a08691c54170c9c7993f2b727093b5cdd567fc866b09))
(br 113
(br 138
(br 120
(checkedBlock 7 5 10 0x244c6b72acb6bcc2456e2ed1b2323e3bc9327cb79785b8b723e77a1d7a910bd2dd2250c50d0f1f3891f50cf35991bac5589b8f8bd798acaf4acd0c4f831ae2a75e9775f9185c6a60e26b1e6be2bc911e6b32315e48848af426cf24898eb31f5bc743ac48bcc5794f235e851926eb648244f2eb5b87111a48d7a791af1d038af6b21e56e91a455727)
(br 96
(checkedBlock 7 7 10 0xe2bb22e35c939aeaf22c458d731a5c93a1e46a51170cb8ba1e1222c31b2d4a14e6308d8ba2dae12f6bbcd36c912b47d373591f4388f93646d54564b8dd69f2311a4dcde3a0593ca9458cf3a094391a464eab)
(br 160
(checkedBlock 7 6 10 0x8bb5c57d635dc9d562df4f918af15e20d76551e6b2511960835798c438d68b049cc643a9d76594686d1766599491a4e1ae6e48d277795448e86778793be4e4dcef1de48cf3275e965561bc8b974b714f5daab23077bad27919657e91)
(checkedBlock 7 7 10 0x13eb76a97a790fa84a343fd2704faf5d7593c8af07922dfe939f447cf247d5f5946c8c4fcd62f4cb3c92b47d2745caa8f2b75f84585ecfcd6ab0b78e9fabf0b34c97a294bd2c9e4388af1d6cb0e2bb318aa8a7afc75161aeab156bf14f49d4ebb2ca3646910c98e81d66bd6edb1708d326da7fd4c3feaa16f715e6a71d9b95513e3ad6e5e9e4758eb53d2757a34bcae25e43c91a4cdd45d5df71aac764721))))
(checkedBlock 7 8 12 0x2dcab1d67fc843c8ab93891a449185996bac3ad920b2eb13a1e51a4b9ad6e5dbfdab1704b555a9c7d564d57f09166aaa72425351fe84a156226b531ff55909092ab350f2a56082de562aca8ade07555f9274e4aa8839fa729389fdd687712a6aac864645c559698ba1445d4a2d31724e558bad7d698bc250ab123e21471558d7196a58bd443feaa1449b8ffaa9650b21649e31d))
(br 119
(br 138
(br 120
(checkedBlock 7 6 11 0x4bcab1571d13e1063c936244636badd773328e6b92735caba4e6bd65572b03cc74d755857947b198c4393e2c6631e556d765c8c5f8792fccbac838d64958a320c93acd7b474f91f55893d1d2f4985641f68e636ba7c28caf319535c5610878fd64f2bd9196354cafd0ca1c8d6eeb)
(br 85
(checkedBlock 7 6 9 0x23a7321c84a3b1711d8b9414763e4b421ec6246d74193bcc2de42a9a4e8f8932cc96d4e2eeb26e136b117f61848f3938b09e45850a564f2b16bcac48a8657d372c71f24ebbd0dd6585ae2aabf23e599e45beab21286aa9433c9226bac63b23)
(checkedBlock 7 6 12 0x3ac5d9d70f23a27c6ba67172c625daf23658b5aa6a529a5e96b058b2d6132a948f8ba4c4d92345a2e0af5348d331369339addd73705664687b35e643c52c5c388af48851a1ca0a7c4fc8cf2bd1221c51615e459f44b4e2b34b891a1e43d2345d0c4861eb33caddd6d5)))
(br 135
(br 121
(checkedBlock 6 6 9 0x3344d43796f2959c248ea2c948908b794b36b69b23abb1aa3066a3054a55490a9535848854863aab)
(checkedBlock 8 6 12 0x45c2adae8b87314a5b56e1126f109ba9cd56d7a9cac252a58b91722f1d16210b41294f2d755b2c4852b3992b1216a91d78d0cc6242192b116e53c863b43558909cc2cce6355069f0476a9e241a1c9b9e24dcf1b18f1a198c2f66e485aa475e293a391d156a503fc8566d58b85bcac21d56296832d272272b72ade31da9bac5ba4e4586bbc5962c45e85bdd4c6f117550c8b5bb55d614b4323e2caaec9e86eb08558848af50e4856902b904431632098d4b753cb5c429e253c6b94f5f90c755723))
(checkedBlock 7 8 12 0x12d12e43d552f156eb070982182a0dad4b9aaae4ef31d652a6e2a6732ed6e14a26e6ec979839ac61613cb5c08eb75d963539ce875f0bd3c8c958bcc47ec647eae96d4d572b01c556c9849218e92b23ecb2a6eb0cb49e5323058a3dd63f596c924ea0896c9c1546543c258248ca1c7642ab5288fcb40ae8b91acc599572724647c579f592324419713c8feb3141648731fd5659044d06ba506af1f96badab17)))
(br 107
(br 149
(br 101
(checkedBlock 7 6 10 0x9743c878c9234e6325171727c4694e1e270a34a54587311a8b24281a6cde23af1242a512d3ca3496853a6e42c9319031e26312d58cc7234fbfc10f9aa2a73488f74482b8c7092428ba945862f153c8f722e6f06921e7f9453658d6667028a6cda7315754d638f98d0aab)
(br 155
(checkedBlock 6 6 11 0x3fc5fadc9b08b1534598c43cf247509aa88d11679122638a9cd6eeb22e26ac984bcc5b858909474caf322a9f4b84e9326f0578aadd7e78acc306afab2b5bcc335e73584a1e8b899c5e2aab)
(checkedBlock 7 7 12 0x1030bf59c5c5dbfc649e2f312d799fe2462eab0b73990f1172e6bac3ce643cff919bd7622ab72a65bc3c4fbc566324f17988f166670ce10a915b9cc4294a6f151bac5ca6ab31525aac8ff879158b97d575b07faee4604d9e43ca2d4b291161e576ff879592ede24fc7f9923fd0b091e315015c42944e6b72bea998cf2242852448d2a6afac66391c3d56a7)))
(checkedBlock 7 7 9 0xf143bac78bcc25b1579aac5b825d66f3758f34d8f31618ac8d573703195943c8d763c5d62f464a6de63acf316e50d633193f18e2b2355a9c25c81ca48abc64622a633262e18d531fa5054ba1c5d56cb))
(checkedBlock 7 8 11 0x38428caf31a2b1723a26c8d2c66375b3c45d7e8796112e4690eb0887b1b864729091a1e2af110921c78c74fdaa83ca6c78c762a19b0f155b194170a3b039a8a0a6c3390ee1528990fe1a43c5fa411c4ce910453887f0e671848489fc546461166a71669c2975984260737206a1aa65dc3fd8e46a71225463a2867384c5cc6ab)))))
(br 119
(br 106
(checkedBlock 7 7 10 0x2fc91aacb31f62c6fb59b3452bac49c79b8454c87a9682eb59c5c759f670870acc3c87d21eb352bad6e2ad2b0991332366bed7e0937d94159b345052353a5a27d413cbac7584bcb4919d6795992d1e69589720e467955b857b1512f4ad230a596a1eb35b855a5e96acd7b11)
(br 138
(br 94
(checkedBlock 7 8 11 0x2bc2be22fb23475852bacfb59cdc5d90f798b30d72c327a3a4c8888d1e6c2f37da3cb59093865a4b65624f4115995c45f61599fb5e465052d24e96bec4fdaf234392b48c95abca0a457e48c15d662573748dc3710f324ee1a690b411ae2bce2093274acb18a7799af2370d841ae4d488308fb4ad2331b5d4a2a7171f71f2a635ebe35eb32b849534dca991f5beb3238ec44f2ab)
(checkedBlock 6 7 8 0x49acc1e68f57a64126458f2eb9badc759960f2b32ee1e10ecb246a38f366accbb7d83cacca08fb518591f6632c2d73caed56a5))
(br 82
(checkedBlock 8 8 12 0x1d665c5c2ead7a9899286a9dd61eab2caba90f2f5f632cbb1610b745ea7753ccad5709079878bb32cfb0a1cadfaaba0a4425679b3612e11f6919232c31716e3ed23598cacd3266e35c95810b75afc3e8650e471d55c844dc5da34758cb9b9e61e20c9b8d7a99e5f648cbb14548d5ef32f43ad7b1d6492b25ad712b84831cadaefd1635164621c9b82d18dae7996af454e1e3ce6e2dc5d5af3f4854591c755711)
(checkedBlock 6 8 9 0x32484bf42753e3244ec3d6ecd0ab2462a6eb87c76224454184af45e85fb34bd15e32cbb5fa342dcb32f5c32d2c290b262e48ced2469d1d65c5f615eb391af62345))))
(br 125
(br 94
(br 83
(checkedBlock 7 7 14 0x4552122aa2c8c3cbfc8ab341a4794462a1072324c3ec45d615e3cc55fe071b0c8d2126620e471113aff22a20e22afa28419271566905455211571184a3475a4288aa44f94557841926af15f051e62a0e6c928af3a88f31aa5595f1509318cb09a5e697852d7d5709a09235143caac334a23ca12ff90c9c4ae12e1)
(checkedBlock 7 7 11 0x93aac978af93a4c5590f38511968850a999bfe422742962242aae4649c82a74ff0ff99a4693aac4cd562bc8aaace64d24e9189f7f88555a0eb645493105498e11c29d41a7c2362a2469a295092a50a454a988aae6ed720a424a0885b0a94f22d705488d5171584f31515e24c2e88b7148c14e213720c7952c25c2b3))
(checkedBlock 8 8 12 0xab063558b3ad83fc92630c65d0ff31a1d4ebb32c4e55e708539272468fa4ea755aec548ab0d755c8dc2cb52841b8447c18d4f27a8b24559278f855a4646bf4ec144e8e121c0d2ff318ce8d0637f90e488f322263529c25d5d8a514b27051e5a8348e0ae159818e4ee15fb5447c97cacf370841a34264f349c9e2a19270994535924cc542c32353b557e43c87a4e91b54909c2939aa9310faf8911e483938485072779849ec30970a9566cd))
(br 107
(br 149
(checkedBlock 8 7 14 0x2dcf3385093b426cff5bb349092d889c23fd9a33488cde3abd156648bb2dc84aacc97e827592b766861bfc2dc5dbfe1e0a22b9cd56a70a75b92e116b7648f70735b9e557375ea143cde208d5bcdd9a29c7583196e795989f6185856f1755cdd7b151965d8bb08b18cc318659c5e6e088dc55f96971b1aa2631865daf5fe7987831cdccb11147a6ef305d26c4566e633cb0d924551d15299bfcf706388a2e1fa63658631fa2ec928b1fe7b2f88b22a234b7889ec8a9fa63539e556a5)
(br 85
(checkedBlock 7 9 12 0xed54a14585592cc489c32382a744fe3a4449110e444f2a70b73866638647378aa0a25c244415496e8303c905061e4e6a742af42b89e09f5309e65c5cde0beb716e530911e427a2ea9384a66f16e7b04b3c832aa49e835e84f0f227a0c5493a3c9bd662d68bd0c446d604f3ca0e2f330a70794b49e8399d4c6596e1e4549227093d0620a584f3631ee96aa35337c8cc6a5)
(checkedBlock 6 8 9 0x29a79adc53af44c99261866a6d6e30c54bad7a41459bac20c6f59b2c5b8319e5869b529943854a0bd2ccc3419ec798b71bc8361a6e0a9d1925b8f37e8f38a8659772309b4ebce0af1)))
(checkedBlock 6 7 11 0xfd22a8d07883c6a25d97455bf5c28d82aa4468af4c8632cca961b3464a1e20a1cdc2b30de4198c54b0e6e3845387ed4dee4251d8b98c8e8a8c762e20b1d7baa556a5))))))
(br 170
(br 125
(br 138
(br 119
(checkedBlock 8 7 13 0x2368fa6eab12b4cc96a4de34726e504bf4dd57231263c66627c934cc63c8d461224b4e2ab15625a7143b1c9592d1e666f1ac8c10bb48cf2ab2b2930bb584f2a5908a327e5649399bcc31cab24d29a1893566670b17624e523ae67470c7519394dd3f55c8d62d726ea39592fc0c637a8c87a0a952226e9f2fd8214a9ba8f2958c245052625b4748d8e31c438f232a454a4cc3ca364cd8ef326e8da4c1e4fe1e52e28d0e29ec745c8d62cd)
(br 133
(checkedBlock 8 7 12 0x99d9c4dcfc5291648ce61c5274f2ce48d33a7883254719fa1c588a521d12488872ac968a322e7e999d4e2c70b194a822a64398f2d18f239f92d25ac7a3c244ce8e075298a22a9c58e0e6cf28e870fa398a3a872d65b1d6208bb7a7ec7051d1ceb2d18f336685be8f2db39394cc20d7a2aca324c83669674392328d8f3f90bfc48e8250e424cc485564cd222aca3a1d62c70799087958a7d96266ff0575ea44958378e6ff2aac52a234ab21c9f063d664222cff94d0c7fa5255ce463d1ce2d7)
(br 161
(br 127
(checkedBlock 7 7 10 0xf114e6597a910ab639925e9c432c7118e65d4e5a1ac7314e870e651865e0d1657212712be35d37c19fe4611aa32121acaa0fe43954e2ab0e208e870d657658288aea70a5154ae43b2eea8b94ac4132164eb2d5884986d3068b43ac44b887518ab45983b09d4e2cd)
(br 102
(checkedBlock 7 7 12 0x41b1c4cd8e4fc3fb1e4687032cb533a3a4c53a6e31d0629d370fe39b24c74d8911c526cf0da5b4ea565412883ca9d6216451488a7246912bf373f939565610bba9e8b26c93338934392e22c9b9fc9727e87919d4e2ab)
(checkedBlock 7 7 14 0x90aac1fd9267cdc5f8f113e43c6c26e7946f03615884cd0e504b14fc6eb3472da15c670ea42912224f24898c71ac85719c488893c98d4a4cd3f7984fcaca789faccce8e4b41c69f0e6aba7dd4b0ab33f91b5c4dcae8cb2aeeb234892308d55afd820a52eb232d21b4499c6eb4794e456309)))
(br 175
(br 70
(checkedBlock 7 8 10 0xbf2c55679caca78abaccccbaa732324624233ca758ce65612258e04a6d666615691c866eeb0710d729e6691a45461cd231766388b3ece5624dc29c2ab1f033309b83353a2c53b1c6098d4b2390bfca399118f7591a5628c38ac66f09)
(checkedBlock 7 6 10 0xa766d4e731b2b290cfc2c672192ab6b81e4a21c47931b247993f31a954e12a53c6e8f2b0cf27c87a79fe156871fec74187f99a871e2558637fb5d2a32475a94438c6ff13e5599252d654f331924ccc0983394a859a666f212630e63ad0931b247f8a698e12cf588b6b241827955a941d59eff90899282750831fc733a8decf0388a2830e2289cd9252aad9b37))
(checkedBlock 7 7 10 0x1ff4d56494cac799fe3ceb2486a73f2d67f8c12c4ffa68f119ec12d2b1ac44b6e2cd1febdc86a73711a33c958a59698d8203913e71b8c6c3cca78dcac33c2d9d4a313e6b98c35cc693c1cdc678209cd4e38ca56347)))))
(br 150
(br 132
(checkedBlock 7 7 11 0x1e46509185b18e8f4318e7fc2f227509b246a322c15c92973a9c4c106395639cd532164895289ab3c5192332b1c208e2ab09fd3616ff3ac8432820dfe895291f0cf15e93a98b3a3cdc51ed22de9fc8d47b8bfcea1061349b90649aca248f91faca8e7f8936689fa4d230e643927475f9c5aae1)
(br 133
(checkedBlock 8 9 12 0x8738a54d514a4c95132b1c4a6da132264a5af4e36d9086f56494a8f6d58b5ca1a5ea589f21c9509728c8b3a89965b35622df332ea336e33f03a932cd4a94b2eb3f41ddc28e964be7f6d90bfc39929162ff2a8992c4fa0a321daaa91e2949feb13a821c935f97a2f5067d116589d48232cb251c43af4a3a9650d96ff448ab1fe9310e2fc8749af449843a4de22bc8b0ee2ba8c41926518af45b35fe7507722d7612c8710e935fb54e2e1)
(br 135
(br 112
(checkedBlock 7 7 11 0x3540e7475fd4c9f13e4b90e4d8cd1aa87418991bce6cf01c6b2d543bcc4686f448334fe458cd4b8bfd4d0f3538aac6a8b7d66665dd6b2c433ceecd9b832b34278a614c3793c82328bf38b568e224752ea65116712eb5909758af41f4752081957f35389292cdb6a69314f4dc24d9e21d77539083bb2cab668999bc6513e459c4659cd62ff)
(checkedBlock 7 7 10 0x589219bcd46a8ada4e6f2f242588ab24eb7531265296246cd5a8d1c2c5564dc909635349b5c21d4a49843953559d66a1564cdb4534b6d4e865966e931de54e86a504aaace224cea4c86795675143bca66db3590b344d92a1c43f8714b8cd39d0d622e6a9cd642ff))
(checkedBlock 6 7 8 0x16f0cbb8ddccd18e4a89328e8765ac490cd4a38b7d4e4228e956082e353a39cc4aa4d622de5c68f532ee6389f26e8f4328652e6a5bea632c9f2e353a3a4ce36d))))
(br 154
(br 102
(br 141
(checkedBlock 7 7 13 0x24c13653a1daa99053a2c28a4c28a1cda429590c74595649937772a4ea22c144ee93136870a2a71561dd2622cc7209d5332110e3fcab458a726c3fd8e5594e8b15653a4cda584f21968724c24d966342ac43026d055cdc3fd56a739946f2294c0aad512ca4442875b089b24c49ac4bb8cf3cc1ea4eda7fa641b50e1549ba4ca74587529cac9450aab9091f57c9ba8e2fc438e6d5afc26a271)
(br 144
(checkedBlock 7 7 10 0x24c84bcc84b3c2c4a22c45119f4f0836d083093a87512e45ac426c83143ccdb4aa9938b1c84909428834dc2094e85288458c7418c4a7ada8490429ec26d4c86d1d43f9173712a4dceb6d12a42a9cb24dd4f26e8b4fc155623a8951ec24e2ab1264289728c28a2cea12a730922aa4c22cae2aa0c288c6063188a379499b5322aceb10a1e82ba64aa3aa4ccc88bbc944e2ff)
(checkedBlock 6 6 8 0x418c6ff1fecf21218c319fc672d657b1aac2ae9e9c863a1cbbaae7e5047fa6ee1546132315658ce6123636383547538d84264876ad4606162355c22447155d8e1f1f)))
(checkedBlock 6 9 8 0x21ca89230f46c3890f10e6394f1b48bfc3985fc6d0e156bf0822fccf38d45230905a9947125443926bf8785f9645d9235f9c612e1))
(checkedBlock 3 9 4 0x11b2ea5d45fc25c329))))
(br 119
(br 132
(br 149
(checkedBlock 7 7 10 0x2ec54d2eabb2cbf12e5d99a485925f95c9ba36325c69f0bb3190651ccd2fce62c4bf71adc6092164bcc4756222caba457e18247562f3b48318e6d70e239adc58b04238fe4184715ce6bf4691f02ba4515aca5a9513626d2e9b91d6bac6a6ab)
(checkedBlock 7 6 12 0x9f3cc5bd62ab0abb7c8470856ce6f32ae432d08aafe520734ca532196c2c0ed24ca5a78e63b50eab9482fd0f0b0aca435f3998e43aae6b1b147758b13041d4b5ab66f4db35e63b51516624473afaac5bc55ac63af38dcdc599212c5c625270cb61642ca1a962c71dac8e196d4d571f))
(br 138
(br 142
(checkedBlock 7 7 11 0x2fc4ad1b5fadc5f9965185991622dd72f1375fdc56f2326e50c1bd6e1fc5791cdd7eab11b5b8914ad56518759cc9b24c49da4a397bc42d70fa18e31d665cdc35e7eab9193726eab156bf95c8411ebb32e6616eeb9b845bac4be36935f91b4ac3c94345adc25f378da4de21af2b2573f236237717692737558a332c50c50cb28d45b1c2cd221bd1627eb8a2d1b1b06f35e7e2fcd72e2919baae46b1)
(br 117
(checkedBlock 7 7 13 0x71b2ca348cab246a3829d3339d7c48b8d6f2b14a5f92f19625ebf28d7b47051bc57a65a948dc8d0e25e91b8d1b4f8a50bfbbc8d56122731f45064697923909e4789c43288d388f12f478a948d3cd8478a428517e21c8b78ac56f43242978a517f2355839863459274748c3e8f224d7b2f1661e4c64d8e649d4c918e609795ce6795ea356f37)
(checkedBlock 7 7 10 0x2ed0b48c32e4648c919e4b12584393ecb51a5c798a09630b87828d8e94b2e468d12618c9313ecb99a56f11e6858911c5211da0c679acac656294388f3592b24fc79baa4646ab0930e2f35b89332c90875a0bcd321965064691528a318e8b1293cc3d62cd)))
(br 133
(checkedBlock 7 8 12 0xe10b7566572107110e255569110e55ac5ae354990bf4c88d9d593610a363ac4649634c88b26e37411622524391b3adb4b224c830bf2d46218e313a8a2774c8e32166cd428ebd8f812931cea9966db44fd4795d664227c871aa8d1e27519a3352120a645909378849af4ca24ccd126bf6a9c5c32d)
(checkedBlock 8 6 12 0x267295d8a192da9cad5632c9aa5aab91935147a1943798ab91838aad0e4ac55c8d7f2d708794d44f8a9a1d56156bf7097790cb5d61c329127211e63cc7599723b1923242f38dcd47996e498f33b95b1949b8264e6b724ea6eb13e49b2dc32d6682a73775adca9891a1aac6596e126eb252cb70b349a879a6e6619624d7733a185592624ea6eb46c55bce6eb11362def38d8eb48c5dbcc5baac659d747a1c863b0f))))
(br 143
(br 101
(br 103
(checkedBlock 6 8 8 0x4750908498d0f1b26aa3a1242487c7652424e12128ea6c418c6eb9b9943792e16329878a1a3b154244b9332ccdf0f9b9cc0deb14893784826a734890ab1255c2ab)
(br 85
(checkedBlock 7 6 12 0xa89397e90316181d8e6acd143baac650ee228777a8c744ddfa12cd721e87090c614e3390ecd81b844252e1b50e35e560b19ad8c5890f430879195910e2bd8e6acd03995c87a1c258f0b25a26e5d6865d6831520629c298b238a1e37352432d668fd4b5c217e9126c334ce60c0e3a42ce1242accdc50521b783cbb523bad0c5c6eaaca42a5cb61353)
(checkedBlock 7 8 9 0x4de12e30b166a132919a25e52e11210e1bbcb52e484af14a4c99a97958a563929424d7206e137c2c32466afe6a46ce354c7888d63aa7438a9353842a74384b8c6694384b1e462373506d589c32d26a3851a36c0c918bf669414b4bf84b1e1687)))
(br 107
(br 85
(checkedBlock 7 7 11 0x4744a9ccb1a866346c8c909338e80829125671accd6c615938b852196d4c0e2574a8c63cc4feb2564b0dd6872346c543896328650c90a837539e3c4ab8ea611ab10da31a9c70a5470aa2454b8cb4a9c76867191c2458ea626a1c65b5336839a1c1cd1a5f043c8e5a9c96d0ae43d8e6a716385726a909212427396d4d2b0b)
(checkedBlock 6 7 10 0x64b8c4ad4b598e35d8e33acac88d8aaed0f230736689b0714cafcf15986348c286798ea5b535d8f12353771adc9b846b044db244d86351bc62af311a4d9230e29b638971925fa55c70b))
(checkedBlock 6 8 10 0x55cd4648ab91c549a8ab96c2c5596211ab7978f32ac1b656b7418b79bc742fe162a687558bf4856e10ebf12e43aac318af2fcae304634b8975592d43c8d2a0b14dadc2fd22759534daae6f09)))
(br 113
(br 155
(checkedBlock 7 8 12 0x46c162fd91923136c92de43090ab2dd23848912be91aac18d124c91a11b09488f117e919785e8bdc0ada7990addd6122a312226c57a35832f0fa1d44caa660a36db217fc545be129f9775be4206358a43095b85891ac1798bf1932125e2c66a1475fa44b15bda416f155f9822dcc75884f96e7f2c4c190a36364bc24c8d2d29b96b0450d562ac3e91646cb596b1256a998716f7bb5c85ff1d)
(checkedBlock 7 8 10 0x25e4856f150fd1632d8582fd6e911e648a362ad72729688b25a8d90bfc5598225ca75888d9090b12e4c91548adc8a9aeab0a3a2c838596e35d568d5fc245b8ff1e6b79f858ade5e2fc7fac68e08946adca396ebf4183fc3e90a9f58d1d963c5231875b91b2108d3c8b7369fa08b46c8c7faad0ab10b1156915bafd4f1d))
(br 85
(checkedBlock 7 7 9 0x5884b15ce2cd16210a45d3ce246c541c48d9184dac499a363aff0b1122cd7f92d4d64650c3fd623fd2b330c6254e7234686f095398de4e6b619c4a8cd9a9cd4f8fa9c3c5f8338ff39ac4ac9099a9c52a61c29871254e78f1162dce62429ce3cce425334e5212bd3ea70b)
(checkedBlock 7 7 12 0xdf5322a54cb387890d1c11a7357e2b2381846c251d79cdc8a99a6582ee2ab146822ccab71170b5f8b32ec658df0b06545859a448aa2c2a6a7318a29b3c846c54e2b787ca479bc45b890c7592090c7593034d80de1bcc6992c63af121e1629596a35761632d00de7f4dac63af12422c63ac924696a1e8ea3596ff))))))
(br 138
(br 125
(br 144
(checkedBlock 8 7 14 0x1e421c8b5293e22d575fa1a6e4d4a52b2f348e7ed715f99a6a48e8648c1e55624d9f539bbac2ad6a4cc99c2c27e3bcf297558999e53f2950e17a2ad96794fc8daf4f2664ce1619a52aac99a1cc198399a7e46604468ab3ccd69a14ac12bb23a18a3146499070b08724dde24c1a56b5950d06f314fb28aca371b239fc9cba8e348e7e20c4d9564993ed711a9ab1e662ac9326a9f12691a2cc6ada5b52691a6b3f09b2355e3053549d4e6eff)
(br 88
(br 60
(checkedBlock 7 7 10 0x28e1467d91b5c4fe8626ca310e2ba2cfaff1761bc8b0d7a1a1d96a5059cdd9a14618d36d7256eb1366592b4ddd6939f44d89b3988b24eb347b368e136d729ca388f14e9b66877d7daf330fa14639a7cb347c9eb34d1fe5b5d614e4f8eb43b2d4a136870a745bfc538754b8a7439cc679668f2ad9b35)
(checkedBlock 7 8 10 0x7129a7d2944a6da3fe6a652569b92b0fa42a6649cfdae2143f8ab27d0a2152655093539f64ef10d73a8c122ce20a70c6cb3fc6cc112ba3a6e4a5fe8b3e8608730fe63189941bd16595294f18f6d4d4679274d0637585d9267f1bdaeef26e48d474393526a94a2dfe16448e8e636bb2caa8d))
(checkedBlock 7 9 9 0x751275e9e45bdde17b7b93d6449d7e2ac32daf331563ccab5ec9eb34d1262ad1ac128e18ed7424bda1891893a1a8ed724648e8623493a3c257e31c2a8ea2bd1aa30ca4c8eacd9c9432862acd75fdb48fa9e9fd640aa993cb366a71)))
(br 143
(checkedBlock 7 9 12 0x558b7162aba69215a96d4d44d99655b042adae5b45599f351574d75ac451dd72146cdc3bcba98215562acb5d1a10e55b34b52b2608ab58959156b175a366b2325ea38f3528a1d1dd608da195e3ce7e71143c39e6b2f101e57aef75a4e246ef1533cef727ac835d7a55d641bd2a5d91a2fd57090e74a8e311acb4387955a958341)
(br 119
(checkedBlock 8 8 12 0xab1d628f4d156bb6bbc412943aae12528ab216658cb4697555b5c5888d2c54a294f2eb16a0c6b724e993887599562cd9196d0da38893d34f35922e32d269196e49d2b48d56d72ba60c35eeb231d72f49e82a578d0c91923242ab52817e7f26a7958a436d12fa08b350e42a5758cb1d627c2c4a318d1aa565c8c1a479908852468d2467958aadae1325596e49839d0d1abf84859adc8da4c7589f6b8792c649d3e7559c8d9b37)
(checkedBlock 7 9 10 0x2dd271d684c5c30556ff1ae35e2e35ca6bad6e3ac5b8eb46956d70715751b0991afc2d5263c48d1e56e2d5fe2dc52bc4949e226c8b60a35af2f22e919230795583ea35261e56f5375a4e1aeab03a95331a6cfab507da9a35ff21156978b75f875ade422648d2aea1bae4613eeb295e2234b72ac4f9294d494a6a71b48bf425590c64a93ec119653e5256556b146c8c24e7927c8d0bb8b9e6b1a6bc5af2b))))
(br 154
(checkedBlock 8 8 12 0x932ae6e10e49956c9a7bec7797715649cdc4d91e4dd2643d1c26ca721e8f630634391e286794584590e4786353d0d562d526ff7dc6c3ac65956d79187baae252cb2ec46aadaf2395927272282872ae7e0f2519267120e4e53d3f90b35f70b0649838119e26e8d558fb43db4d715632c0de79b1aae46a081c50618d4ecf2c658d8e1a43f8f26353aac0dac9388ab659633254e877db34282ab6582ac8729d6acd7db8606146274ab418f2cd1ae31c95a5c87256ab04a92e7155b259b23506171f)
(checkedBlock 7 8 11 0x11f0b542c46c25f72910b77c842ae16849170c93c64285b5c48ce232c65cde4229683098f842d56286cb42d9321156388958cb2ae86c94de4246c55c7cbfa0c25deed07bd9477c5c2f5e2192b11aef152c7e722121c4bf6bcac93a12ef0235632352c7e52fd))))))))))))
end OMA.W315ThirdCase

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro r left next between blue134 blue104 red124 h3 h15
  apply OMA.W315ThirdCase.closed_to 111 (by decide) [124] [134, 104] (by decide) OMA.W315ThirdCase.initialRed OMA.W315ThirdCase.initialBlue OMA.W315ThirdCase.closed r left next between
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ rfl
    exact red124
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl)
    · exact blue134
    · exact blue104
  · exact h3
  · exact h15
