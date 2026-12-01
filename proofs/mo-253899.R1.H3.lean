import OMAReductions.R_mo_253899_R1
import Mathlib.NumberTheory.Real.GoldenRatio

open Real OMA.S_mo_253899

private lemma four_values :
    (2 * cos (π / 4)) ^ 4 = 4 ∧
    2 * cos (π / 5) = goldenRatio ∧
    (2 * cos (π / 6)) ^ 4 = 9 ∧
    (2 * cos (π / 10)) ^ 4 = 5 * goldenRatio ^ 2 := by
  have h5 : 2 * cos (π / 5) = goldenRatio := by rw [cos_pi_div_five]; unfold goldenRatio; ring
  have h10 : (2 * cos (π / 10)) ^ 2 = 2 + goldenRatio := by
    have h := cos_two_mul (π / 10)
    rw [show 2 * (π / 10) = π / 5 by ring] at h
    nlinarith
  refine ⟨?_, h5, ?_, ?_⟩
  · rw [cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_sqrt (by norm_num : (0:ℝ) ≤ 2) |> congrArg (· ^ 2)]
  · rw [cos_pi_div_six]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sq_sqrt (by norm_num : (0:ℝ) ≤ 3) |> congrArg (· ^ 2)]
  · rw [show (2 * cos (π / 10)) ^ 4 = ((2 * cos (π / 10)) ^ 2) ^ 2 by ring, h10]
    nlinarith [goldenRatio_sq]

private def coefficient (M : Multiset ℕ) : ℕ :=
  2 ^ (2 * M.count 4) * 3 ^ (2 * M.count 6) * 5 ^ M.count 10

private def exponent (M : Multiset ℕ) : ℕ := 4 * M.count 5 + 2 * M.count 10

private lemma normalize_product (M : Multiset ℕ)
    (h : ∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) :
    (prod M)^4 = (coefficient M : ℝ) * goldenRatio ^ exponent M := by
  induction M using Multiset.induction_on with
  | empty => simp [prod, coefficient, exponent]
  | cons a M ih =>
    have ih' := ih (fun n hn => h n (Multiset.mem_cons_of_mem hn))
    have hp : prod (a ::ₘ M) = (2 * cos (π / a)) * prod M := by simp [prod]
    rw [hp, mul_pow, ih']
    obtain ⟨h4,h5,h6,h10⟩ := four_values
    rcases h a (Multiset.mem_cons_self _ _) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.cast_ofNat, h4, h5, h6, h10] <;>
      norm_num [coefficient, exponent, Multiset.count_cons,
        Nat.mul_add, pow_add] <;> ring

private lemma different_exponents {A B m n : ℕ} (hA : 0 < A) (hm : n < m) :
    (A : ℝ) * goldenRatio ^ m ≠ (B : ℝ) * goldenRatio ^ n := by
  intro he
  let d := m - n - 1
  rw [show m = d + 1 + n by dsimp [d]; omega, pow_add, ← mul_assoc] at he
  have eq := mul_right_cancel₀ (pow_ne_zero n goldenRatio_ne_zero) he
  have irr : Irrational (goldenRatio ^ (d + 1)) := by
    rw [← goldenRatio_mul_fib_succ_add_fib]
    exact (goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (by omega : 0 < d+1)).ne').add_natCast _
  exact (irr.natCast_mul hA.ne').ne_nat B eq

theorem OMA.solution : OMA.R_mo_253899_R1.H3 := by
  intro M N hm hn he
  have h := congrArg (fun x : ℝ => x^4) he
  change (prod M)^4 = (prod N)^4 at h
  rw [normalize_product M hm, normalize_product N hn] at h
  have pos (S : Multiset ℕ) : 0 < coefficient S := by unfold coefficient; positivity
  have ee : exponent M = exponent N := by
    rcases lt_trichotomy (exponent M) (exponent N) with hl | heq | hg
    · exact False.elim (different_exponents (pos N) hl h.symm)
    · exact heq
    · exact False.elim (different_exponents (pos M) hg h)
  rw [ee] at h
  have hc : coefficient M = coefficient N := by
    exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ goldenRatio_ne_zero) h
  have factors (p : ℕ) := congrArg (fun x : ℕ => x.factorization p) hc
  have h2 := factors 2
  have h3 := factors 3
  have h5 := factors 5
  simp [coefficient, Nat.factorization_mul, Nat.prime_two, Nat.prime_three,
    (by decide : Nat.Prime 5)] at h2 h3 h5
  unfold exponent at ee
  ext k
  by_cases hk : k ∈ M ∨ k ∈ N
  · have hk' : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 10 := hk.elim (hm k) (hn k)
    rcases hk' with rfl | rfl | rfl | rfl <;> omega
  · simp_all
