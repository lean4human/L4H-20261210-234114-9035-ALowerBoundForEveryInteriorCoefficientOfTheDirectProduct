import DensePolynomial

open Finset Polynomial DensePolynomial
open scoped BigOperators Polynomial

namespace OkadaFactors

theorem gaussian_eq_zero_of_lt (n k : ℕ) (h : n < k) : gaussian n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [gaussian, ih (k + 1) (by omega), ih k (by omega), mul_zero, add_zero]

theorem gaussian_diag (n : ℕ) : gaussian n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gaussian, gaussian_eq_zero_of_lt n (n + 1) (by omega), Nat.sub_self,
      pow_zero, one_mul, zero_add, ih]

theorem gaussian_dense (n k : ℕ) (h : k ≤ n) : Dense (gaussian n k) (k * (n - k)) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact dense_one
  | succ n ih =>
    cases k with
    | zero => simpa only [gaussian, zero_mul] using dense_one
    | succ k =>
      by_cases hk : k = n
      · subst k
        simpa only [gaussian_diag, Nat.sub_self, mul_zero] using dense_one
      · have hkn : k + 1 ≤ n := by omega
        have hleft := ih (k + 1) hkn
        have hright := ih k (by omega)
        let t := n - (k + 1)
        have hn : n - k = t + 1 := by dsimp [t]; omega
        have hn' : n + 1 - (k + 1) = t + 1 := by omega
        rw [gaussian, hn']
        have hdeg : (k + 1) * (t + 1) = (n - k) + k * (n - k) := by rw [hn]; ring
        rw [hdeg]
        refine dense_add_shift hleft hright (by omega) ?_ ?_
        · change n - k ≤ (k + 1) * t + 1
          rw [hn, Nat.add_mul, one_mul]
          omega
        · change (k + 1) * t < (n - k) + k * (n - k)
          rw [hn, Nat.add_mul, one_mul, Nat.mul_add, mul_one]
          omega

private def triangle : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

private theorem le_triangle (n : ℕ) : n ≤ triangle n := by
  cases n with
  | zero => rfl
  | succ n => simp [triangle]

private theorem twice_triangle (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    ring

private theorem triangle_scaled (n m : ℕ) : m * triangle n = m * n * (n + 1) / 2 := by
  have h : 2 * (m * triangle n) = m * n * (n + 1) := calc
    2 * (m * triangle n) = m * (2 * triangle n) := by ring
    _ = m * n * (n + 1) := by rw [twice_triangle, mul_assoc]
  omega

private theorem dense_blocks {p : ℤ[X]} {d s : ℕ} (hp : Dense p d) (hs : 0 < s)
    (hgap : s ≤ d + 1) (m : ℕ) :
    Dense (p * ∑ l ∈ range (m + 1), X ^ (s * l)) (d + s * m) := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [sum_range_succ, mul_add, mul_comm p (X ^ _), add_comm d]
    refine dense_add_shift ih hp (Nat.mul_pos hs (by omega)) ?_ ?_
    · rw [Nat.mul_succ]
      omega
    · rw [Nat.mul_succ]
      omega

theorem base_dense (n m : ℕ) :
    Dense (baseFactor n (m + 1)) (m * n * (n + 1) / 2) := by
  rw [← triangle_scaled]
  cases m with
  | zero =>
    have hone : baseFactor n (0 + 1) = 1 := by simp [baseFactor]
    simpa [hone] using dense_one
  | succ m =>
    induction n with
    | zero => simpa [baseFactor, triangle] using dense_one
    | succ n ih =>
      unfold baseFactor at ih ⊢
      rw [prod_range_succ, triangle, Nat.mul_add,
        mul_comm (m + 1) (n + 1)]
      apply dense_blocks ih (by omega)
      have h := le_triangle n
      rw [Nat.succ_mul]
      omega

private theorem expanded_dense {p q : ℤ[X]} {d e ρ : ℕ}
    (hp : Dense p d) (hq : Dense q e) (hρ : 0 < ρ)
    (hgap : d = 0 ∨ ρ - 1 ≤ e) : Dense (expand ℤ ρ p * q) (ρ * d + e) := by
  have hpmonic : (expand ℤ ρ p).Monic := by
    rw [Monic, leadingCoeff_expand hρ, ← coeff_natDegree, hp.degree, hp.last]
  have hqmonic : q.Monic := by
    rw [Monic, ← coeff_natDegree, hq.degree, hq.last]
  have hdegree : (expand ℤ ρ p * q).natDegree = ρ * d + e := by
    rw [hpmonic.natDegree_mul hqmonic, natDegree_expand, hp.degree, hq.degree, mul_comm d]
  have hnonneg (j : ℕ) : 0 ≤ (expand ℤ ρ p).coeff j := by
    rw [coeff_expand hρ]
    split_ifs
    · exact hp.nonneg _
    · exact le_rfl
  refine ⟨?_, fun j hj => coeff_eq_zero_of_natDegree_lt (hdegree ▸ hj), ?_, ?_⟩
  · intro j hj
    have hindices : ∃ k ≤ d, ∃ l ≤ e, ρ * k + l = j := by
      by_cases hdiv : j / ρ ≤ d
      · refine ⟨j / ρ, hdiv, j % ρ, ?_, ?_⟩
        · rcases hgap with rfl | hgap
          · simpa using (Nat.mod_le j ρ).trans hj
          · have := Nat.mod_lt j hρ
            omega
        · simpa [add_comm] using Nat.mod_add_div j ρ
      · have hm : ρ * d ≤ j :=
          (Nat.mul_le_mul_left ρ (by omega : d ≤ j / ρ)).trans (Nat.mul_div_le j ρ)
        exact ⟨d, le_rfl, j - ρ * d, by omega, by omega⟩
    obtain ⟨k, hk, l, hl, hkl⟩ := hindices
    have hlow := coeff_mul_lower_of_nonneg hnonneg hq.nonneg (i := ρ * k) (k := l)
    rw [coeff_expand_mul' hρ, hkl] at hlow
    have hprod := mul_le_mul (hp.coeff_pos k hk) (hq.coeff_pos l hl)
      (by norm_num : (0 : ℤ) ≤ 1) (hp.nonneg k)
    exact le_trans (by simpa using hprod) hlow
  · rw [mul_coeff_zero, coeff_expand hρ, ite_eq_left (dvd_zero _), Nat.zero_div,
      hp.first, hq.first, mul_one]
  · rw [← hdegree, coeff_natDegree]
    exact (hpmonic.mul hqmonic).leadingCoeff

theorem factor_dense (n k ρ : ℕ) (hk : k ≤ n) (hρ : 0 < ρ) :
    Dense ((gaussian n k).comp (X ^ ρ) * baseFactor (n - k) ρ)
      (ρ * k * (n - k) + (ρ - 1) * (n - k) * (n - k + 1) / 2) := by
  let r := n - k
  have hb : Dense (baseFactor r ρ) ((ρ - 1) * r * (r + 1) / 2) := by
    conv in baseFactor r ρ => rw [show ρ = (ρ - 1) + 1 by omega]
    exact base_dense r (ρ - 1)
  have hgap : k * r = 0 ∨ ρ - 1 ≤ (ρ - 1) * r * (r + 1) / 2 := by
    by_cases hr : r = 0
    · simp [hr]
    · right
      rw [← triangle_scaled]
      exact le_mul_of_one_le_right' (by have := le_triangle r; omega)
  rw [← expand_eq_comp_X_pow, mul_assoc ρ k]
  exact expanded_dense (gaussian_dense n k hk) hb hρ hgap

end OkadaFactors
