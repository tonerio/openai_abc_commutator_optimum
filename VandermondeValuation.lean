module
public import Formulas
import Mathlib.Tactic.NormNum

/-!
# Sharp simultaneous valuation bound for the ERH determinant
build/main.tex, lines 546–566 at 25d68c071b. The manuscript uses only the
first term of Legendre's formula. The best possible uniform bound is attained
by the same nodes 0,…,M for all primes at once.
-/
@[expose] public section

namespace SignCommutator.Vandermonde

private lemma pos (n : ℕ) : 0 < n.superFactorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.superFactorial_succ]
    exact Nat.mul_pos (Nat.factorial_pos _) ih

private lemma sf (n p : ℕ) : n.superFactorial.factorization p = best n p := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [Nat.superFactorial_succ,Nat.factorization_mul (Nat.factorial_ne_zero _) (pos n).ne',
      Finsupp.add_apply,ih]
    unfold best
    rw [Finset.sum_range_succ _ (n+1),add_comm]

theorem bound {M : ℕ} (v : Fin (M+1) → ℤ) (hv : Function.Injective v) (p : ℕ) :
    best M p ≤ order v p := by
  have h : M.superFactorial ∣ (Matrix.vandermonde v).det.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr (Matrix.superFactorial_dvd_vandermonde_det v))
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  rw [← sf]
  exact (Nat.factorization_le_iff_dvd (pos M).ne' (by simpa using hn)).mpr h p

theorem attained (M p : ℕ) : order (fun i : Fin (M+1) => (i:ℤ)) p = best M p := by
  unfold order
  rw [Matrix.det_vandermonde_id_eq_superFactorial,Int.natAbs_natCast,sf]

theorem least (M p : ℕ) :
    IsLeast {e : ℕ | ∃ v : Fin (M+1) → ℤ, Function.Injective v ∧ order v p = e}
      (best M p) := by
  refine ⟨⟨_,?_,attained M p⟩,?_⟩
  · intro i j h
    exact Fin.ext (Int.ofNat_injective h)
  · rintro _ ⟨v,hv,rfl⟩
    exact bound v hv p

/-- Keep also the second layer of the factorial valuation. -/
theorem gain {p : ℕ} (hp : p.Prime) (M : ℕ) :
    floorBound M p + floorBound M (p^2) ≤ best M p := by
  unfold floorBound best
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Nat.factorization_factorial hp (by omega : Nat.log p j < Nat.log p j + 3)]
  have h : Finset.Ico 1 3 ⊆ Finset.Ico 1 (Nat.log p j + 3) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  apply le_trans _ (Finset.sum_le_sum_of_subset h (f := fun i => j/p^i))
  rw [show Finset.Ico 1 3 = ({1,2} : Finset ℕ) by decide]
  simp

theorem strict_iff {p : ℕ} (hp : p.Prime) (M : ℕ) :
    floorBound M p < best M p ↔ p^2 ≤ M := by
  constructor
  · contrapose!
    intro h
    apply Finset.sum_le_sum
    intro j hj
    have hlt : j < p^2 := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h
    by_cases z : j = 0
    · simp [z]
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow z hlt)]
    simp [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
  · intro h
    have hp' : 0 < p^2 := by have := hp.pos; positivity
    have hx : 1 ≤ floorBound M (p^2) := by
      have hmem : p^2 ∈ Finset.range (M+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
      exact (Nat.div_self hp').symm.le.trans
        (Finset.single_le_sum (f := fun j => j / p^2) (fun _ _ => Nat.zero_le _) hmem)
    have := gain hp M
    omega

end SignCommutator.Vandermonde
