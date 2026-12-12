import Target

open Finset Polynomial
open scoped BigOperators Polynomial

namespace DensePolynomial

structure Dense (p : ℤ[X]) (d : ℕ) : Prop where
  coeff_pos : ∀ j ≤ d, 1 ≤ p.coeff j
  outside : ∀ j, d < j → p.coeff j = 0
  first : p.coeff 0 = 1
  last : p.coeff d = 1

theorem Dense.nonneg {p : ℤ[X]} {d : ℕ} (h : Dense p d) (j : ℕ) : 0 ≤ p.coeff j := by
  by_cases hj : j ≤ d
  · exact le_trans (by norm_num) (h.coeff_pos j hj)
  · simp [h.outside j (lt_of_not_ge hj)]

theorem Dense.degree {p : ℤ[X]} {d : ℕ} (h : Dense p d) : p.natDegree = d :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h.outside) (by simp [h.last])

theorem dense_one : Dense (1 : ℤ[X]) 0 := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · intro j hj
    have : j = 0 := by omega
    simp [this]
  · intro j hj
    simp [coeff_one, show j ≠ 0 by omega]

theorem dense_add_shift {p q : ℤ[X]} {d e s : ℕ}
    (hp : Dense p d) (hq : Dense q e) (hs : 0 < s) (hgap : s ≤ d + 1)
    (htop : d < s + e) : Dense (p + X ^ s * q) (s + e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [coeff_add, coeff_X_pow_mul']
    by_cases hsj : s ≤ j
    · rw [ite_eq_left hsj]
      have hqj := hq.coeff_pos (j - s) (by omega)
      linarith [hp.nonneg j]
    · rw [ite_eq_right hsj, add_zero]
      exact hp.coeff_pos j (by omega)
  · intro j hj
    rw [coeff_add, coeff_X_pow_mul', ite_eq_left (by omega), hp.outside j (by omega),
      hq.outside (j - s) (by omega), add_zero]
  · rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, hp.first]
  · rw [coeff_add, coeff_X_pow_mul', ite_eq_left (by omega), hp.outside _ htop,
      show s + e - s = e by omega, hq.last, zero_add]

theorem coeff_mul_lower_of_nonneg {p q : ℤ[X]} {i k : ℕ}
    (hp : ∀ j, 0 ≤ p.coeff j) (hq : ∀ j, 0 ≤ q.coeff j) :
    p.coeff i * q.coeff k ≤ (p * q).coeff (i + k) := by
  rw [Polynomial.coeff_mul]
  exact Finset.single_le_sum (a := (i, k)) (f := fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2)
    (fun x _ => mul_nonneg (hp x.1) (hq x.2)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

theorem coeff_mul_lower {p q : ℤ[X]} {d e i k : ℕ}
    (hp : Dense p d) (hq : Dense q e) :
    p.coeff i * q.coeff k ≤ (p * q).coeff (i + k) :=
  coeff_mul_lower_of_nonneg hp.nonneg hq.nonneg

theorem dense_mul {p q : ℤ[X]} {d e : ℕ} (hp : Dense p d) (hq : Dense q e) :
    Dense (p * q) (d + e) := by
  refine ⟨?_, ?_, by simp [Polynomial.mul_coeff_zero, hp.first, hq.first], ?_⟩
  · intro j hj
    let i := j - e
    let k := j - i
    have hi : i ≤ d := by dsimp [i]; omega
    have hk : k ≤ e := by dsimp [k, i]; omega
    have hj' : i + k = j := by dsimp [i, k]; omega
    have h := coeff_mul_lower hp hq (i := i) (k := k)
    rw [hj'] at h
    exact le_trans (by simpa using mul_le_mul (hp.coeff_pos i hi) (hq.coeff_pos k hk) (by norm_num) (hp.nonneg i)) h
  · intro j hj
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, k⟩ hk
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases hi : i ≤ d
    · rw [hq.outside k (by omega), mul_zero]
    · rw [hp.outside i (by omega), zero_mul]
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d, e)]
    · simp [hp.last, hq.last]
    · rintro ⟨i,k⟩ hk hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
      by_cases hi : d < i
      · rw [hp.outside i hi, zero_mul]
      · have hk' : e < k := by
          have hnot : ¬ (i = d ∧ k = e) := by simpa using hne
          omega
        rw [hq.outside k hk', mul_zero]
    · simp

theorem dense_prod {ι : Type*} (s : Finset ι) {p : ι → ℤ[X]} {d : ι → ℕ}
    (h : ∀ i ∈ s, Dense (p i) (d i)) :
    Dense (∏ i ∈ s, p i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dense_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dense_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem two_of_mul {p q : ℤ[X]} {d e : ℕ} (hp : Dense p d) (hq : Dense q e)
    (hd : 0 < d) (he : 0 < e) {j : ℕ} (hj : 0 < j) (hje : j < d + e) :
    2 ≤ (p * q).coeff j := by
  classical
  let i := j - e
  let k := j - i
  have hk : 0 < k := by dsimp [k, i]; omega
  let L := (i, k)
  let R := (i + 1, k - 1)
  let f (x : ℕ × ℕ) := p.coeff x.1 * q.coeff x.2
  have hi : i + 1 ≤ d := by dsimp [i]; omega
  have hke : k ≤ e := by dsimp [k, i]; omega
  have hL : 1 ≤ f L := by
    simpa [f, L] using mul_le_mul (hp.coeff_pos i (by omega)) (hq.coeff_pos k hke)
      (by norm_num : (0 : ℤ) ≤ 1) (hp.nonneg i)
  have hR : 1 ≤ f R := by
    simpa [f, R] using mul_le_mul (hp.coeff_pos (i + 1) hi) (hq.coeff_pos (k - 1) (by omega))
      (by norm_num : (0 : ℤ) ≤ 1) (hp.nonneg (i + 1))
  have hne : L ≠ R := by
    intro h
    have := congrArg Prod.fst h
    dsimp [L, R] at this
    omega
  have hsubset : ({L, R} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> apply Finset.HasAntidiagonal.mem_antidiagonal.mpr <;> dsimp [L, R, i, k] <;> omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsubset
    (fun x _ _ => mul_nonneg (hp.nonneg x.1) (hq.nonneg x.2))
  rw [Polynomial.coeff_mul]
  have hpairs : (∑ x ∈ ({L, R} : Finset (ℕ × ℕ)), f x) = f L + f R := by
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  rw [hpairs] at hsum
  change (2 : ℤ) ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, f x
  omega

theorem two_preserved {p q : ℤ[X]} {d e : ℕ} (hp : Dense p d) (hq : Dense q e)
    (hd : 2 ≤ d) (h₂ : ∀ j, 0 < j → j < d → 2 ≤ p.coeff j)
    {j : ℕ} (hj : 0 < j) (hje : j < d + e) : 2 ≤ (p * q).coeff j := by
  let i := max 1 (j - e)
  let k := j - i
  have hi : 0 < i := by dsimp [i]; omega
  have hid : i < d := by dsimp [i]; omega
  have hke : k ≤ e := by dsimp [k, i]; omega
  have hj' : i + k = j := by dsimp [i, k]; omega
  have h := coeff_mul_lower hp hq (i := i) (k := k)
  rw [hj'] at h
  have hprod := mul_le_mul (h₂ i hi hid) (hq.coeff_pos k hke)
    (by norm_num : (0 : ℤ) ≤ 1) (hp.nonneg i)
  exact le_trans (by simpa using hprod) h

end DensePolynomial
