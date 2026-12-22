module

public import Formulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The short-interval and clipped-triangle arguments of Family 386

Symmetric powers, build/main.tex at 25d68c071b, lines 47070–47082 and 45611ff.
A sorting network proves the subadditivity implication without assuming
monotonicity of the functional. Its values may include infinity.
-/

@[expose] public section
noncomputable section
namespace SignCommutator.Staircase
open scoped ENNReal
variable {Ω : Type*}

theorem decreasing {u : Ω → ℝ} (hu : 0 ≤ u) (v : Ω → ℝ) (n k : ℕ) :
    rows u v n (k+1) ≤ rows u v n k := by
  induction n generalizing k with
  | zero =>
    intro w
    simp only [rows,dose,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (hu w) (by positivity) (by linarith)
  | succ n ih =>
    rw [rows,insertRow]
    apply le_trans (b := rows u v n k)
    · exact sup_le (ih k) inf_le_left
    · cases k <;> rw [insertRow] <;> exact le_sup_left

theorem nonnegative {u : Ω → ℝ} (hu : 0 ≤ u) (v : Ω → ℝ) (n k : ℕ) :
    0 ≤ rows u v n k := by
  induction n with
  | zero => exact fun w => div_nonneg (hu w) (by positivity)
  | succ n ih =>
    rw [rows]
    apply ih.trans
    cases k <;> rw [insertRow] <;> exact le_sup_left

/-- At or above threshold t there must be k+1 terms, split between
the two lists. The first list need never be inspected past its k+1-st entry. -/
theorem count_iff {u v : Ω → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n k : ℕ)
    (w : Ω) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ rows u v n k w ↔ ∃ i j : ℕ, i+j = k+1 ∧ j ≤ n ∧ i*t ≤ u w ∧ j*t ≤ v w := by
  have hu' : 0 ≤ u w := hu w
  have hv' : 0 ≤ v w := hv w
  induction n generalizing k with
  | zero =>
    simp only [rows,dose,le_div_iff₀ (by positivity : (0:ℝ) < k+1)]
    constructor
    · intro h
      exact ⟨k+1,0,rfl,le_rfl,by push_cast; linarith,by simpa⟩
    · rintro ⟨i,j,e,b,hi,_⟩
      rw [show i=k+1 by omega] at hi
      push_cast at hi; linarith
  | succ n ih =>
    have next : t ≤ dose v n w ↔ ((n+1:ℕ):ℝ)*t ≤ v w := by
      rw [dose,le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,mul_comm t]
    have step {j : ℕ} (h : j ≤ n+1) (b : ((n+1:ℕ):ℝ)*t ≤ v w) : j*t ≤ v w :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht).trans b
    rw [rows]
    cases k with
    | zero =>
      rw [insertRow,Pi.sup_apply,le_max_iff,propext (ih 0),next]
      constructor
      · rintro (⟨i,j,e,b,h,g⟩ | b)
        · exact ⟨i,j,e,by omega,h,g⟩
        · exact ⟨0,1,rfl,by omega,by simpa,step (by omega) b⟩
      · rintro ⟨i,j,e,b,h,g⟩
        by_cases c : j ≤ n
        · exact Or.inl ⟨i,j,e,c,h,g⟩
        · right; rwa [← show j=n+1 by omega]
    | succ k =>
      rw [insertRow,Pi.sup_apply,Pi.inf_apply,le_max_iff,le_min_iff,propext (ih (k+1)),propext (ih k),next]
      constructor
      · rintro (⟨i,j,e,b,h,g⟩ | ⟨⟨i,j,e,b,h,_⟩,g⟩)
        · exact ⟨i,j,e,by omega,h,g⟩
        · exact ⟨i,j+1,by omega,by omega,h,step (by omega) g⟩
      · rintro ⟨i,j,e,b,h,g⟩
        by_cases c : j ≤ n
        · exact Or.inl ⟨i,j,e,c,h,g⟩
        · have y : j = n+1 := by omega
          subst j
          exact Or.inr ⟨⟨i,n,by omega,le_rfl,h,step (by omega) g⟩,g⟩

/-- The first k+1 entries stabilize exactly, even in the presence of ties. -/
theorem stable {u v : Ω → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {n k : ℕ} (h : k < n) :
    rows u v n k = rows u v (k+1) k := by
  funext w
  apply le_antisymm
  · rw [count_iff hu hv _ _ w (nonnegative hu v n k w)]
    obtain ⟨i,j,e,_,hi,hj⟩ := (count_iff hu hv n k w (nonnegative hu v n k w)).mp le_rfl
    exact ⟨i,j,e,by omega,hi,hj⟩
  · rw [count_iff hu hv _ _ w (nonnegative hu v (k+1) k w)]
    obtain ⟨i,j,e,_,hi,hj⟩ := (count_iff hu hv (k+1) k w (nonnegative hu v (k+1) k w)).mp le_rfl
    exact ⟨i,j,e,by omega,hi,hj⟩

private theorem split_count {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ)
    (h : (k+1:ℝ)*t ≤ x+y) :
    ∃ i j : ℕ, i+j=k ∧ i*t ≤ x ∧ j*t ≤ y := by
  induction k generalizing y with
  | zero => exact ⟨0,0,rfl,by simpa,by simpa⟩
  | succ k ih =>
    push_cast at h
    by_cases g : t ≤ y
    · obtain ⟨i,j,e,hi,hj⟩ := ih (y := y-t) (by linarith) (by linarith)
      exact ⟨i,j+1,by omega,hi,by push_cast; linarith⟩
    · exact ⟨k+1,0,rfl,by push_cast; linarith,by simpa⟩

/-- Lemma 11.3's two-sided finite estimate, with zero-based indices. -/
theorem sandwich {u v : Ω → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {n k : ℕ} (hk : k < n)
    (w : Ω) :
    (u w+v w)/((k:ℝ)+2) ≤ rows u v n k w ∧
      rows u v n k w ≤ (u w+v w)/((k:ℝ)+1) := by
  have hx : 0 ≤ u w := hu w
  have hy : 0 ≤ v w := hv w
  constructor
  · let t := (u w+v w)/((k:ℝ)+2)
    rw [count_iff hu hv _ _ w (show 0 ≤ t by unfold t; positivity)]
    obtain ⟨i,j,e,hi,hj⟩ := split_count hx hy (t := t) (k+1) (by
      unfold t
      push_cast
      rw [show (k:ℝ)+1+1 = k+2 by ring,mul_div_cancel₀ _ (by positivity)])
    exact ⟨i,j,e,by omega,hi,hj⟩
  · obtain ⟨i,j,e,_,hi,hj⟩ := (count_iff hu hv n k w (nonnegative hu v n k w)).mp le_rfl
    rw [le_div_iff₀ (by positivity),← Nat.cast_one (R := ℝ),← Nat.cast_add,← e,Nat.cast_add]
    linarith

/-- Compare-exchange decreases total cost. Keep the outgoing carry explicitly
until the last comparison, since cancellation would be invalid at infinity. -/
private theorem charge (A : (Ω → ℝ) → ℝ≥0∞)
    (sub : ∀ f g, 0 ≤ f → 0 ≤ g → A (f ⊔ g) + A (f ⊓ g) ≤ A f + A g)
    (x : Ω → ℝ) (hx : 0 ≤ x) (f : ℕ → Ω → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hdec : ∀ k, f (k+1) ≤ f k) (N : ℕ) :
    (∑ k ∈ Finset.range N, A (insertRow x f k)) ≤
      (∑ k ∈ Finset.range N, A (f k)) + A x := by
  have aux (n : ℕ) : (∑ k ∈ Finset.range (n+1), A (insertRow x f k)) + A (f n ⊓ x) ≤
      (∑ k ∈ Finset.range (n+1), A (f k)) + A x := by
    induction n with
    | zero => simpa [insertRow] using sub _ _ (hf 0) hx
    | succ n ih =>
      have a := sub _ _ (hf (n+1)) (le_inf (hf n) hx)
      rw [← inf_assoc, inf_eq_left.mpr (hdec n)] at a
      rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ (fun k => A (f k)) (n+1),
        insertRow, add_assoc]
      refine (add_le_add le_rfl a).trans ?_
      rw [add_comm (A (f (n+1))), ← add_assoc, add_right_comm _ (A (f (n+1))) (A x)]
      exact add_le_add ih le_rfl
  cases N with
  | zero => simp
  | succ n => exact (le_add_right le_rfl).trans (aux n)

theorem total_charge (A : (Ω → ℝ) → ℝ≥0∞)
    (sub : ∀ f g, 0 ≤ f → 0 ≤ g → A (f ⊔ g) + A (f ⊓ g) ≤ A f + A g)
    {u v : Ω → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (N : ℕ) :
    (∑ k ∈ Finset.range N, A (W u v k)) ≤
      (∑ k ∈ Finset.range N, A (dose u k)) + ∑ k ∈ Finset.range N, A (dose v k) := by
  have aux (n : ℕ) : (∑ k ∈ Finset.range N, A (rows u v n k)) ≤
      (∑ k ∈ Finset.range N, A (dose u k)) + ∑ k ∈ Finset.range n, A (dose v k) := by
    induction n with
    | zero => simp [rows]
    | succ n ih =>
      rw [rows, Finset.sum_range_succ (fun k => A (dose v k)), ← add_assoc]
      have hc : 0 ≤ dose v n := fun w => div_nonneg (hv w) (by positivity)
      exact (charge A sub _ hc _ (nonnegative hu v n) (decreasing hu v n) N).trans
        (add_le_add ih le_rfl)
  refine le_trans (le_of_eq ?_) (aux N)
  exact Finset.sum_congr rfl fun k hk => congrArg A (stable hu hv (Finset.mem_range.mp hk)).symm

private def H (n : ℕ) := ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)

private theorem unbounded (b : ℝ) : ∃ n, b < H n := by
  have h (m : ℕ) : (m:ℝ)/2 ≤ H (2^m) := by
    induction m with
    | zero => norm_num [H]
    | succ m ih =>
      let d := 2^m
      have pos : (0:ℝ) < d := by unfold d; positivity
      have inc : (1:ℝ)/2 ≤ ∑ i ∈ Finset.range d, 1/((↑(d+i):ℝ)+1) := by
        calc
          _ = ∑ _i ∈ Finset.range d, 1/(2*(d:ℝ)) := by
            rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            field_simp
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i hi
            apply one_div_le_one_div_of_le (by positivity)
            have : d+i+1 ≤ 2*d := by have := Finset.mem_range.mp hi; omega
            exact_mod_cast this
      rw [pow_succ, mul_two]
      unfold H at *
      rw [Finset.sum_range_add, Nat.cast_add,Nat.cast_one]
      unfold d at inc
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*b)
  exact ⟨2^m,lt_of_lt_of_le (by linarith) (h m)⟩

/-- Harmonic averaging. A finite initial segment is negligible, even if the
target of the lower semicontinuity argument is +∞. -/
private theorem average (B : ℕ → ℝ≥0∞) (c z : ℝ≥0∞)
    (upper : ∀ N : ℕ, (∑ i ∈ Finset.range N, ENNReal.ofReal (1/(i+1:ℝ))*B i) ≤
      ENNReal.ofReal (H N)*c)
    (lower : ∀ b : ℝ, ENNReal.ofReal b < z → ∃ m : ℕ, ∀ i ≥ m, ENNReal.ofReal b ≤ B i) :
    z ≤ c := by
  by_contra! bad
  obtain ⟨a,ha,hca,haz⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  obtain ⟨b,hb,hab,hbz⟩ := ENNReal.lt_iff_exists_real_btwn.mp haz
  have ab := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp hab
  obtain ⟨m,hm⟩ := lower b hbz
  obtain ⟨n,hn⟩ := unbounded (H m * b / (b-a))
  have hn' := (div_lt_iff₀ (by linarith : 0 < b-a)).mp hn
  let d := ∑ i ∈ Finset.range n, 1/((↑(m+i):ℝ)+1)
  have h0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => by positivity
  have ht : H (m+n) = H m + d := Finset.sum_range_add _ m n
  have hmono : H n ≤ H (m+n) := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have hH : 0 ≤ H (m+n) := Finset.sum_nonneg fun _ _ => by positivity
  have h : ENNReal.ofReal (d*b) ≤ ENNReal.ofReal (H (m+n)*a) := by
    rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_mul hH]
    apply le_trans _ (mul_le_mul_right hca.le (ENNReal.ofReal (H (m+n))))
    apply le_trans _ (upper (m+n))
    rw [Finset.sum_range_add]
    apply le_add_left
    unfold d
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_right (hm _ (Nat.le_add_right _ i)) _
  have rel := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hH ha)).mp h
  nlinarith only [rel, hn', mul_le_mul_of_nonneg_right hmono (sub_nonneg.mpr ab.le),
    congrArg (fun x => x*b) ht]

/-- The homogeneous submodularity-to-subadditivity implication of Lemma 11.3.
No cost of a negative input, monotonicity assumption or finiteness is needed.
Only homogeneity for division by a positive integer is used. -/
theorem subadditive (A : (Ω → ℝ) → ℝ≥0∞)
    (sub : ∀ f g, 0 ≤ f → 0 ≤ g → A (f ⊔ g) + A (f ⊓ g) ≤ A f + A g)
    (hom : ∀ f, 0 ≤ f → ∀ k, A (dose f k) = ENNReal.ofReal (1/(k+1:ℝ))*A f)
    {u v : Ω → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (closed : ClosedBelow A (u+v)) :
    A (u+v) ≤ A u + A v := by
  let g := fun (k : ℕ) w => ((k:ℝ)+1)*W u v k w
  have rel (k : ℕ) (w : Ω) : (1 - 1/((k:ℝ)+2))*(u+v) w ≤ g k w ∧ g k w ≤ (u+v) w := by
    obtain ⟨hl,hr⟩ := sandwich hu hv (Nat.lt_succ_self k) w
    change (1 - 1/((k:ℝ)+2))*(u w + v w) ≤ ((k:ℝ)+1)*rows u v (k+1) k w ∧
      ((k:ℝ)+1)*rows u v (k+1) k w ≤ u w + v w
    constructor
    · have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k:ℝ)+1)
      convert! h using 1
      field_simp
      ring
    · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hr
  apply average (fun i => A (g i)) _ _ _ (closed g rel)
  intro N
  have h (k : ℕ) : ENNReal.ofReal (1/(k+1:ℝ))*A (g k) = A (W u v k) := by
    have hg : 0 ≤ g k := fun w => mul_nonneg (by positivity) (nonnegative hu v (k+1) k w)
    rw [← hom (g k) hg k]
    congr 1
    funext w
    exact mul_div_cancel_left₀ _ (by positivity : (k:ℝ)+1 ≠ 0)
  simp_rw [h]
  apply (total_charge A sub hu hv N).trans
  simp_rw [hom u hu, hom v hv]
  unfold H
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),mul_add,
    Finset.sum_mul, Finset.sum_mul]


/-! The polygonal calculation in (9.43). The signed area identity itself
does not require ordered slopes; the supporting-line inequality does. -/
namespace Polygon

theorem step (a η : ℕ → ℝ) (n i : ℕ) (t : ℝ) :
    line a η n (i+1) t - line a η n i t =
      (η (i+1)-η i) * (start a n (i+1)-t) := by
  unfold line start
  rw [Finset.sum_range_succ _ (i+1),Finset.sum_range_succ a (i+1)]
  ring

theorem supporting {a η : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hη : Monotone η) (n i j : ℕ)
    {t : ℝ} (hl : start a n (j+1) ≤ t) (hr : t ≤ start a n j) :
    line a η n i t ≤ line a η n j t := by
  have dec : Antitone (start a n) := by
    intro x y h
    exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun i _ _ => ha i)) _
  rcases le_total i j with hij | hji
  · clear hl
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply (ih (hr.trans (dec (Nat.le_succ _)))).trans
      rw [← sub_nonneg,step]
      exact mul_nonneg (sub_nonneg.mpr (hη (Nat.le_succ _))) (sub_nonneg.mpr hr)
  · induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      apply le_trans _ ih
      rw [← sub_nonpos,step]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hη (Nat.le_succ _)))
        (sub_nonpos.mpr ((dec (Nat.succ_le_succ hi)).trans hl))

theorem excess (a η : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, trapezoid a η n i 0) -
      (∑ i ∈ Finset.range n, trapezoid a η n i (start a n (i+1))) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i+1) n, η i * a i * a j := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have e : ∑ j ∈ Finset.Ico (i+1) n, a j = start a n (i+1) := by
    unfold start
    exact Finset.sum_Ico_eq_sub _ (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum,e]
  unfold trapezoid line
  ring

/-- Without the order hypothesis the extended lines need not support the graph. -/
theorem reversed :
    ∃ (a η : ℕ → ℝ), (∀ i, 0 < a i ∧ 0 < η i) ∧
      (start a 2 (1+1) ≤ 0 ∧ 0 ≤ start a 2 1) ∧
      line a η 2 1 0 < line a η 2 0 0 := by
  refine ⟨fun _ => 1,fun i => if i = 0 then 2 else 1,?_,?_⟩
  · intro i; by_cases h : i = 0 <;> norm_num [h]
  · norm_num [line,start,Finset.sum_range_succ]

end Polygon

/-- Family 386, Finiteness of Tate–Shafarevich groups, line 4776. The
smaller of the two summands suffices instead of their geometric mean. -/
theorem maximum (S : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    {k : ℕ} (hk : k ∈ S) (h : ∀ i ∈ S, a i ≤ a k) :
    (∑ i ∈ S, a i) - a k ≤ ∑ i ∈ S, ∑ j ∈ S with i < j, min (a i) (a j) ∧
    (∑ i ∈ S, ∑ j ∈ S with i < j, min (a i) (a j)) ≤
      ∑ i ∈ S, ∑ j ∈ S with i < j, Real.sqrt (a i * a j) := by
  let F := fun i j => if i < j then min (a i) (a j) else 0
  constructor
  · have eq (i) (hi : i ∈ S) :
        a i = (if k = i then a k else 0) + F i k + F k i := by
      rcases lt_trichotomy i k with hl|rfl|hl
      · simp [F, hl, hl.not_gt, hl.ne', min_eq_left (h i hi)]
      · simp [F]
      · simp [F, hl, hl.not_gt, hl.ne, min_eq_right (h i hi)]
    have le (i) (hi : i ∈ S) :
        F i k + (if k = i then ∑ j ∈ S, F k j else 0) ≤ ∑ j ∈ S, F i j := by
      by_cases e : k = i
      · subst i; simp [F]
      simp only [e,ite_false,add_zero]
      exact Finset.single_le_sum (f := F i) (fun j hj => by
        unfold F; split; exact le_min (ha i hi) (ha j hj); exact le_rfl) hk
    have ev := Finset.sum_congr (s₁ := S) rfl eq
    have bound := Finset.sum_le_sum le
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, hk, ite_true] at ev bound
    simp_rw [Finset.sum_filter]
    change (∑ i ∈ S, a i) - a k ≤ ∑ i ∈ S, ∑ j ∈ S, F i j
    linarith
  · refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi' := ha i hi
    have hj' := ha j (Finset.mem_filter.mp hj).1
    apply Real.le_sqrt (le_min hi' hj') (mul_nonneg hi' hj') |>.mpr
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hi' hj') hi'

end SignCommutator.Staircase
