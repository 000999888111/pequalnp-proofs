import Mathlib
import PEqualNP.Defs

open Matrix

namespace PEqualNP.Outside.L_pcx_587

section Abstract

variable {E : Type} [Fintype E]

def evalQ {k : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2) (x : E → ZMod 2) :
    ZMod 2 :=
  c + w ⬝ᵥ x + ∑ a, (u a ⬝ᵥ x) * (v a ⬝ᵥ x)

def pol {k : ℕ} (u v : Fin k → E → ZMod 2) (x z : E → ZMod 2) : ZMod 2 :=
  ∑ a, ((u a ⬝ᵥ x) * (v a ⬝ᵥ z) + (u a ⬝ᵥ z) * (v a ⬝ᵥ x))

def polVec {k : ℕ} (u v : Fin k → E → ZMod 2) (x : E → ZMod 2) : E → ZMod 2 :=
  ∑ a, ((u a ⬝ᵥ x) • v a + (v a ⬝ᵥ x) • u a)

def Rep {ι : Type} (p : ι → E → ZMod 2) (f : ι → ZMod 2) (a : ℕ) : Prop :=
  ∃ (c : ZMod 2) (w : E → ZMod 2) (u v : Fin a → E → ZMod 2), ∀ s, f s = evalQ c w u v (p s)

def gram {ι : Type} {k : ℕ} (u v : Fin k → E → ZMod 2) (y : ι → E → ZMod 2) :
    Matrix ι ι (ZMod 2) :=
  Matrix.of fun s t => pol u v (y s) (y t)

lemma two (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma two_vec (x : E → ZMod 2) : x + x = 0 := by
  funext e; exact two (x e)

lemma pol_eq {k : ℕ} (u v : Fin k → E → ZMod 2) (x z : E → ZMod 2) :
    pol u v x z = polVec u v x ⬝ᵥ z := by
  simp only [pol, polVec, sum_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pol_comm {k : ℕ} (u v : Fin k → E → ZMod 2) (x z : E → ZMod 2) :
    pol u v x z = pol u v z x := by
  simp only [pol]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma pol_add_right {k : ℕ} (u v : Fin k → E → ZMod 2) (x z z' : E → ZMod 2) :
    pol u v x (z + z') = pol u v x z + pol u v x z' := by
  simp only [pol_eq, dotProduct_add]

lemma pol_add_left {k : ℕ} (u v : Fin k → E → ZMod 2) (x x' z : E → ZMod 2) :
    pol u v (x + x') z = pol u v x z + pol u v x' z := by
  rw [pol_comm, pol_add_right, pol_comm u v z, pol_comm u v z]

lemma pol_self {k : ℕ} (u v : Fin k → E → ZMod 2) (x : E → ZMod 2) : pol u v x x = 0 := by
  simp only [pol, two, Finset.sum_const_zero]

lemma evalQ_add {k : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2)
    (x z : E → ZMod 2) :
    evalQ c w u v (x + z) = evalQ c w u v x + evalQ 0 w u v z + pol u v x z := by
  have h : ∑ a, (u a ⬝ᵥ (x + z)) * (v a ⬝ᵥ (x + z)) =
      ∑ a, (u a ⬝ᵥ x) * (v a ⬝ᵥ x) + ∑ a, (u a ⬝ᵥ z) * (v a ⬝ᵥ z) + pol u v x z := by
    simp only [pol, dotProduct_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold evalQ
  rw [h, dotProduct_add]
  ring

lemma evalQ_shift {k : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2)
    (x z : E → ZMod 2) :
    evalQ c w u v (x + z) = evalQ (c + evalQ 0 w u v z) (w + polVec u v z) u v x := by
  rw [evalQ_add, pol_comm, pol_eq]
  simp only [evalQ, add_dotProduct]
  ring

lemma four {k : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2)
    (a b c' d : E → ZMod 2) :
    evalQ c w u v (a + c') + evalQ c w u v (a + d) + evalQ c w u v (b + c') +
      evalQ c w u v (b + d) = pol u v (a + b) (c' + d) := by
  rw [evalQ_add, evalQ_add, evalQ_add, evalQ_add, pol_add_left, pol_add_right, pol_add_right]
  linear_combination two (evalQ c w u v a) + two (evalQ c w u v b) + two (evalQ 0 w u v c') +
    two (evalQ 0 w u v d)

lemma evalQ_cons {k : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2)
    (l m x : E → ZMod 2) :
    evalQ c w (Fin.cons l u : Fin (k + 1) → E → ZMod 2) (Fin.cons m v) x =
      evalQ c w u v x + (l ⬝ᵥ x) * (m ⬝ᵥ x) := by
  simp only [evalQ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma pol_cons {k : ℕ} (u v : Fin k → E → ZMod 2) (l m x z : E → ZMod 2) :
    pol (Fin.cons l u : Fin (k + 1) → E → ZMod 2) (Fin.cons m v) x z =
      pol u v x z + ((l ⬝ᵥ x) * (m ⬝ᵥ z) + (l ⬝ᵥ z) * (m ⬝ᵥ x)) := by
  simp only [pol, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma gram_rank {ι : Type} [Fintype ι] {k : ℕ} (u v : Fin k → E → ZMod 2)
    (y : ι → E → ZMod 2) : (gram u v y).rank ≤ 2 * k := by
  have h : gram u v y =
      (Matrix.of fun s (ab : Fin k × Fin 2) => ![u ab.1 ⬝ᵥ y s, v ab.1 ⬝ᵥ y s] ab.2) *
      (Matrix.of fun (ab : Fin k × Fin 2) t => ![v ab.1 ⬝ᵥ y t, u ab.1 ⬝ᵥ y t] ab.2) := by
    ext s t
    simp only [gram, pol, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp [mul_comm]

lemma rank_blocks {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2] (A : Matrix ι1 ι1 (ZMod 2))
    (D : Matrix ι2 ι2 (ZMod 2)) : A.rank + D.rank ≤ (fromBlocks A 0 0 D).rank := by
  classical
  unfold Matrix.rank
  let f : (LinearMap.range A.mulVecLin × LinearMap.range D.mulVecLin) →ₗ[ZMod 2]
      (ι1 ⊕ ι2 → ZMod 2) :=
    (LinearEquiv.sumArrowLequivProdArrow ι1 ι2 (ZMod 2) (ZMod 2)).symm.toLinearMap ∘ₗ
      ((LinearMap.range A.mulVecLin).subtype.prodMap (LinearMap.range D.mulVecLin).subtype)
  have hf : ∀ z, f z ∈ LinearMap.range (fromBlocks A 0 0 D).mulVecLin := by
    rintro ⟨⟨_, x1, rfl⟩, ⟨_, x2, rfl⟩⟩
    refine ⟨Sum.elim x1 x2, ?_⟩
    funext k
    cases k <;> simp [f, fromBlocks_mulVec]
  have hinj : Function.Injective (LinearMap.codRestrict _ f hf) := by
    intro z z' h
    have h' : f z = f z' := congrArg Subtype.val h
    have h1 : ∀ k, f z (Sum.inl k) = f z' (Sum.inl k) := fun k => by rw [h']
    have h2 : ∀ k, f z (Sum.inr k) = f z' (Sum.inr k) := fun k => by rw [h']
    simp [f] at h1 h2
    exact Prod.ext (Subtype.ext (funext h1)) (Subtype.ext (funext h2))
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_prod] at this

lemma drop {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι (ZMod 2))
    (hs : ∀ s t, G s t = G t s) (hd : ∀ s, G s s = 0) (i j : ι) (hij : G i j = 1) :
    (G + vecMulVec (G i) (G j) + vecMulVec (G j) (G i)).rank + 2 ≤ G.rank := by
  set G' := G + vecMulVec (G i) (G j) + vecMulVec (G j) (G i) with hG'
  have hji : G j i = 1 := by rw [hs]; exact hij
  have rowi : ∀ t, G' i t = 0 := by
    intro t
    simp only [hG', Matrix.add_apply, vecMulVec_apply, hd, hji, zero_mul, add_zero, one_mul, two]
  have rowj : ∀ t, G' j t = 0 := by
    intro t
    simp only [hG', Matrix.add_apply, vecMulVec_apply, hd, hij, zero_mul, add_zero, one_mul, two]
  have hfac : G' = G * (1 + vecMulVec (Pi.single i 1) (G j) + vecMulVec (Pi.single j 1) (G i)) := by
    ext s t
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
    simp only [hG', Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [hs s i, hs s j]
  set V := LinearMap.range G.mulVecLin
  set V' := LinearMap.range G'.mulVecLin
  have hle : V' ≤ V := by
    simp only [V, V']
    rw [hfac, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have mem' : ∀ y ∈ V', y i = 0 ∧ y j = 0 := by
    rintro y ⟨x, rfl⟩
    simp [Matrix.mulVecLin_apply, mulVec, dotProduct, rowi, rowj]
  let L : ι → ZMod 2 := fun s => G s j
  let M : ι → ZMod 2 := fun s => G s i
  have hL : L ∈ V := ⟨Pi.single j 1, by funext s; simp [L, mulVec, dotProduct, Pi.single_apply]⟩
  have hM : M ∈ V := ⟨Pi.single i 1, by funext s; simp [M, mulVec, dotProduct, Pi.single_apply]⟩
  have Li : L i = 1 := hij
  have Lj : L j = 0 := hd j
  have Mi : M i = 0 := hd i
  have Mj : M j = 1 := hji
  have lt1 : V' < V' ⊔ Submodule.span (ZMod 2) {M} := by
    refine lt_of_le_of_ne le_sup_left fun h => ?_
    have : M ∈ V' := h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self M)
    have := (mem' M this).2
    rw [Mj] at this
    exact one_ne_zero this
  have lt2 : V' ⊔ Submodule.span (ZMod 2) {M} <
      V' ⊔ Submodule.span (ZMod 2) {M} ⊔ Submodule.span (ZMod 2) {L} := by
    refine lt_of_le_of_ne le_sup_left fun h => ?_
    have : L ∈ V' ⊔ Submodule.span (ZMod 2) {M} :=
      h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self L)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp this
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have := congrFun hyz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (mem' y hy).1, Mi, Li] at this
    simp at this
  have le3 : V' ⊔ Submodule.span (ZMod 2) {M} ⊔ Submodule.span (ZMod 2) {L} ≤ V :=
    sup_le (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hM))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hL)
  have a1 := Submodule.finrank_lt_finrank_of_lt lt1
  have a2 := Submodule.finrank_lt_finrank_of_lt lt2
  have a3 := Submodule.finrank_mono le3
  show Module.finrank (ZMod 2) V' + 2 ≤ Module.finrank (ZMod 2) V
  omega

lemma base {ι : Type} (p : ι → E → ZMod 2) (s0 : ι) {k : ℕ} (c : ZMod 2) (w : E → ZMod 2)
    (u v : Fin k → E → ZMod 2) (h : ∀ s t, pol u v (p s + p s0) (p t + p s0) = 0) :
    ∃ (c' : ZMod 2) (w' : E → ZMod 2), ∀ s, evalQ c w u v (p s) = c' + w' ⬝ᵥ p s := by
  classical
  let S := Submodule.span (ZMod 2) (Set.range fun s => p s + p s0)
  have h1 : ∀ s, ∀ z ∈ S, pol u v (p s + p s0) z = 0 := by
    intro s z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact h s t
    | zero => simp [pol_eq]
    | add x x' _ _ hx hx' => rw [pol_add_right, hx, hx', add_zero]
    | smul r x _ hx => rw [pol_eq, dotProduct_smul, ← pol_eq, hx, smul_zero]
  have h2 : ∀ z ∈ S, ∀ z' ∈ S, pol u v z z' = 0 := by
    intro z hz z' hz'
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; exact h1 t z' hz'
    | zero => rw [pol_comm]; simp [pol_eq]
    | add x x' _ _ hx hx' => rw [pol_add_left, hx, hx', add_zero]
    | smul r x _ hx => rw [pol_comm, pol_eq, dotProduct_smul, ← pol_eq, pol_comm, hx, smul_zero]
  let F : S →+ ZMod 2 :=
    { toFun := fun z => evalQ 0 w u v z.1
      map_zero' := by simp [evalQ]
      map_add' := fun z z' => by
        simp only [Submodule.coe_add, evalQ_add, h2 z.1 z.2 z'.1 z'.2, add_zero] }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (F.toZModLinearMap 2)
  have hgS : ∀ s, g (p s + p s0) = evalQ 0 w u v (p s + p s0) := by
    intro s
    have := LinearMap.congr_fun hg ⟨p s + p s0, Submodule.subset_span ⟨s, rfl⟩⟩
    simpa [F] using this
  let C : E → ZMod 2 := fun e => g (fun j => if e = j then 1 else 0)
  have hgC : ∀ x, g x = C ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [C, dotProduct, mul_comm]
  refine ⟨evalQ c w u v (p s0) + (C + polVec u v (p s0)) ⬝ᵥ p s0, C + polVec u v (p s0),
    fun s => ?_⟩
  have hps : p s = p s0 + (p s + p s0) := by
    rw [add_comm (p s), ← add_assoc, two_vec, zero_add]
  have key : evalQ c w u v (p s) =
      evalQ c w u v (p s0) + C ⬝ᵥ (p s + p s0) + polVec u v (p s0) ⬝ᵥ (p s + p s0) := by
    conv_lhs => rw [hps]
    rw [evalQ_add, ← hgS, hgC, pol_eq]
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  ring

lemma ne_zero_one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x; decide

lemma gram_cons {ι : Type} {k : ℕ} (u v : Fin k → E → ZMod 2) (y : ι → E → ZMod 2) (i j : ι) :
    gram (Fin.cons (polVec u v (y i)) u : Fin (k + 1) → E → ZMod 2)
      (Fin.cons (polVec u v (y j)) v) y =
      gram u v y + vecMulVec (gram u v y i) (gram u v y j) +
        vecMulVec (gram u v y j) (gram u v y i) := by
  ext s t
  simp only [gram, of_apply, pol_cons, Matrix.add_apply, vecMulVec_apply, ← pol_eq]
  ring

lemma nf {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E → ZMod 2) (s0 : ι) :
    ∀ (a k : ℕ) (c : ZMod 2) (w : E → ZMod 2) (u v : Fin k → E → ZMod 2),
      (gram u v (fun s => p s + p s0)).rank ≤ 2 * a + 1 →
      Rep p (fun s => evalQ c w u v (p s)) a := by
  intro a
  induction a with
  | zero =>
    intro k c w u v hr
    by_cases hz : ∀ s t, gram u v (fun s => p s + p s0) s t = 0
    · obtain ⟨c', w', hc⟩ := base p s0 c w u v hz
      exact ⟨c', w', 0, 0, fun s => by show evalQ c w u v (p s) = _; rw [hc]; simp [evalQ]⟩
    · simp only [not_forall] at hz
      obtain ⟨i, j, hij⟩ := hz
      have hd := drop (gram u v (fun s => p s + p s0))
        (fun s t => pol_comm u v (p s + p s0) (p t + p s0)) (fun s => pol_self u v (p s + p s0))
        i j (ne_zero_one _ hij)
      omega
  | succ a ih =>
    intro k c w u v hr
    by_cases hz : ∀ s t, gram u v (fun s => p s + p s0) s t = 0
    · obtain ⟨c', w', hc⟩ := base p s0 c w u v hz
      exact ⟨c', w', 0, 0, fun s => by show evalQ c w u v (p s) = _; rw [hc]; simp [evalQ]⟩
    · simp only [not_forall] at hz
      obtain ⟨i, j, hij⟩ := hz
      have hd := drop (gram u v (fun s => p s + p s0))
        (fun s t => pol_comm u v (p s + p s0) (p t + p s0)) (fun s => pol_self u v (p s + p s0))
        i j (ne_zero_one _ hij)
      rw [← gram_cons] at hd
      obtain ⟨c2, w2, u2, v2, h2⟩ := ih (k + 1) c w (Fin.cons (polVec u v (p i + p s0)) u)
        (Fin.cons (polVec u v (p j + p s0)) v) (by omega)
      refine ⟨c2, w2, Fin.cons (polVec u v (p i + p s0)) u2, Fin.cons (polVec u v (p j + p s0)) v2,
        fun s => ?_⟩
      have e := h2 s
      simp only [evalQ_cons] at e ⊢
      rw [← e]
      linear_combination (-1 : ZMod 2) *
        two (polVec u v (p i + p s0) ⬝ᵥ p s * polVec u v (p j + p s0) ⬝ᵥ p s)

theorem split {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2] [DecidableEq ι1] [DecidableEq ι2]
    (p1 : ι1 → E → ZMod 2) (p2 : ι2 → E → ZMod 2) (f1 : ι1 → ZMod 2) (f2 : ι2 → ZMod 2)
    (s0 : ι1) (t0 : ι2) {g : ℕ} (c : ZMod 2) (w : E → ZMod 2) (u v : Fin g → E → ZMod 2)
    (h : ∀ s t, f1 s + f2 t = evalQ c w u v (p1 s + p2 t)) :
    ∃ a b, a + b ≤ g ∧ Rep p1 f1 a ∧ Rep p2 f2 b := by
  have cross : ∀ s t, pol u v (p1 s + p1 s0) (p2 t + p2 t0) = 0 := by
    intro s t
    have := four c w u v (p1 s) (p1 s0) (p2 t) (p2 t0)
    rw [← h, ← h, ← h, ← h] at this
    rw [← this]
    linear_combination two (f1 s) + two (f1 s0) + two (f2 t) + two (f2 t0)
  have hG : gram u v (Sum.elim (fun s => p1 s + p1 s0) (fun t => p2 t + p2 t0)) =
      fromBlocks (gram u v (fun s => p1 s + p1 s0)) 0 0 (gram u v (fun t => p2 t + p2 t0)) := by
    ext (s | s) (t | t)
    · rfl
    · exact cross s t
    · show pol u v (p2 s + p2 t0) (p1 t + p1 s0) = 0
      rw [pol_comm]; exact cross t s
    · rfl
  have r1 := rank_blocks (gram u v (fun s => p1 s + p1 s0)) (gram u v (fun t => p2 t + p2 t0))
  have r2 := gram_rank u v (Sum.elim (fun s => p1 s + p1 s0) (fun t => p2 t + p2 t0))
  rw [hG] at r2
  refine ⟨(gram u v (fun s => p1 s + p1 s0)).rank / 2,
    (gram u v (fun t => p2 t + p2 t0)).rank / 2, by omega, ?_, ?_⟩
  · have hf : f1 = fun s => evalQ (c + f2 t0 + evalQ 0 w u v (p2 t0))
        (w + polVec u v (p2 t0)) u v (p1 s) := by
      funext s
      rw [← evalQ_shift]
      have := h s t0
      unfold evalQ at this ⊢
      linear_combination this - two (f2 t0)
    rw [hf]
    exact nf p1 s0 _ g _ _ u v (by omega)
  · have hf : f2 = fun t => evalQ (c + f1 s0 + evalQ 0 w u v (p1 s0))
        (w + polVec u v (p1 s0)) u v (p2 t) := by
      funext t
      rw [← evalQ_shift]
      have := h s0 t
      rw [add_comm (p1 s0)] at this
      unfold evalQ at this ⊢
      linear_combination this - two (f1 s0)
    rw [hf]
    exact nf p2 t0 _ g _ _ u v (by omega)

end Abstract

lemma rep_pull {E E' ι : Type} [Fintype E] [Fintype E'] (φ : (E' → ZMod 2) → (E → ZMod 2))
    (ψ : (E → ZMod 2) → (E' → ZMod 2)) (hφ : ∀ w x, w ⬝ᵥ φ x = ψ w ⬝ᵥ x)
    {p : ι → E' → ZMod 2} {f : ι → ZMod 2} {a : ℕ} :
    Rep (fun s => φ (p s)) f a → Rep p f a := by
  rintro ⟨c, w, u, v, h⟩
  exact ⟨c, ψ w, fun i => ψ (u i), fun i => ψ (v i), fun s => by rw [h s]; simp only [evalQ, hφ]⟩

lemma rep_pad {E ι : Type} [Fintype E] {p : ι → E → ZMod 2} {f : ι → ZMod 2} {a g : ℕ}
    (h : Rep p f a) (hle : a ≤ g) : Rep p f g := by
  obtain ⟨c, w, u, v, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨c, w, Fin.append u 0, Fin.append v 0, fun s => ?_⟩
  rw [h s]
  simp [evalQ, Fin.sum_univ_add]

section Perm

noncomputable def ind (P : Prop) : ZMod 2 := @ite _ P (Classical.propDecidable P) 1 0

def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  revert a b; unfold chi; decide

lemma chi_eq_iff (a b : ZMod 2) : chi a = chi b ↔ a = b := by
  revert a b; unfold chi; decide

lemma chi_sum {α : Type} (s : Finset α) (f : α → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  refine Finset.induction_on s (by simp [chi]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma ite_chi (P : Prop) [Decidable P] : (if P then (-1 : ℤ) else 1) = chi (ind P) := by
  by_cases h : P <;> simp [h, ind, chi]

lemma z01 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma z10 : (1 : ZMod 2) ≠ 0 := by decide

lemma ind_chi (x y : ZMod 2) : ind (chi x = -1 ∧ chi y = -1) = x * y := by
  rcases z01 x with rfl | rfl <;> rcases z01 y with rfl | rfl <;> simp [ind, chi, z10]

lemma ind_decide (c : ZMod 2) : ind (decide (c = 1) = true) = c := by
  rcases z01 c with rfl | rfl <;> simp [ind, z10.symm]

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def xv (π : Equiv.Perm I) : I × I → ZMod 2 := fun e => ind (π e.1 = e.2)

noncomputable def mv (M : Finset (I × I)) : I × I → ZMod 2 := fun e => ind (e ∈ M)

noncomputable def sgnZ (π : Equiv.Perm I) : ZMod 2 := ind (Equiv.Perm.sign π = -1)

lemma mv_dot (M : Finset (I × I)) (π : Equiv.Perm I) :
    mv M ⬝ᵥ xv π = ∑ i, ind ((i, π i) ∈ M) := by
  simp only [dotProduct, Fintype.sum_prod_type, mv, xv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (π i)]
  · simp [ind]
  · intro j _ hj
    simp [ind, Ne.symm hj]
  · simp

lemma read_chi (M : Finset (I × I)) (π : Equiv.Perm I) :
    (∏ i, chi (ind ((i, π i) ∈ M))) = chi (mv M ⬝ᵥ xv π) := by
  rw [mv_dot, chi_sum]

lemma mv_mk (w : I × I → ZMod 2) : mv (Finset.univ.filter fun e => w e = 1) = w := by
  funext e
  simp only [mv, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize w e = t
  rcases z01 t with rfl | rfl <;> simp [ind, z10.symm]

lemma sign_chi (π : Equiv.Perm I) : ((Equiv.Perm.sign π : ℤˣ) : ℤ) = chi (sgnZ π) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, sgnZ, ind, chi]

noncomputable def readP (M : Finset (I × I)) (π : Equiv.Perm I) : ℤ :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1

def AgreesP (H C : Finset (I × I)) (flip : Bool) (k : ℕ) (U V : Fin k → Finset (I × I)) : Prop :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  let read := fun (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
  ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
    (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π *
      ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then -1 else 1

lemma readP_eq (M : Finset (I × I)) (π : Equiv.Perm I) : readP M π = chi (mv M ⬝ᵥ xv π) := by
  unfold readP
  simp only [ite_chi]
  rw [read_chi]

lemma chi_one {z : ZMod 2} (h : chi z = 1) : z = 0 := by
  revert z h; unfold chi; decide

lemma agrees_iff (H : Finset (I × I)) (g : ℕ) :
    (∃ (C : Finset (I × I)) (flip : Bool) (U V : Fin g → Finset (I × I)), AgreesP H C flip g U V) ↔
      Rep (fun π : {π : Equiv.Perm I // ∀ i, (i, π i) ∈ H} => xv π.1) (fun π => sgnZ π.1) g := by
  unfold AgreesP
  simp only [ite_chi, ind_chi, sign_chi, ← chi_sum, ← chi_add, chi_eq_iff]
  constructor
  · rintro ⟨C, flip, U, V, h⟩
    exact ⟨ind (flip = true), mv C, fun a => mv (U a), fun a => mv (V a),
      fun π => by simp only [evalQ, mv_dot]; convert h π.1 π.2⟩
  · rintro ⟨c, w, u, v, h⟩
    refine ⟨Finset.univ.filter fun e => w e = 1, decide (c = 1),
      fun a => Finset.univ.filter fun e => u a e = 1,
      fun a => Finset.univ.filter fun e => v a e = 1, fun π hπ => ?_⟩
    simp only [← mv_dot, mv_mk, ind_decide]
    have := h ⟨π, hπ⟩
    simp only [evalQ] at this
    convert this

lemma agrees_eval {H C : Finset (I × I)} {flip : Bool} {k : ℕ} {U V : Fin k → Finset (I × I)}
    (h : AgreesP H C flip k U V) (π : Equiv.Perm I) (hπ : ∀ i, (i, π i) ∈ H) :
    sgnZ π = evalQ (ind (flip = true)) (mv C) (fun a => mv (U a)) (fun a => mv (V a)) (xv π) := by
  unfold AgreesP at h
  simp only [ite_chi, ind_chi, sign_chi, ← chi_sum, ← chi_add, chi_eq_iff] at h
  simp only [evalQ, mv_dot]
  convert h π hπ

omit [DecidableEq I] in
lemma dot_xv (w : I × I → ZMod 2) (π : Equiv.Perm I) :
    w ⬝ᵥ xv π = ∑ i, w (i, π i) := by
  simp only [dotProduct, Fintype.sum_prod_type, xv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (π i)]
  · simp [ind]
  · intro j _ hj
    simp [ind, Ne.symm hj]
  · simp

end Perm

section Three

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

lemma ind_bz (P : Prop) [Decidable P] : ind P = bz (decide P) := by
  by_cases h : P <;> simp [ind, bz, h]

lemma bz_xor (a b : Bool) : bz (a ^^ b) = bz a + bz b := by
  cases a <;> cases b <;> decide

lemma bz_and (a b : Bool) : bz (a && b) = bz a * bz b := by
  cases a <;> cases b <;> decide

lemma sgn3 (σ : Equiv.Perm (Fin 3)) :
    sgnZ σ = ind (σ 1 = 0) + ind (σ 2 = 0) + ind (σ 2 = 1) + ind (σ 0 = 1) * ind (σ 2 = 0) := by
  have key : ∀ σ : Equiv.Perm (Fin 3), decide (Equiv.Perm.sign σ = -1) =
      (decide (σ 1 = 0) ^^ decide (σ 2 = 0) ^^ decide (σ 2 = 1) ^^
        (decide (σ 0 = 1) && decide (σ 2 = 0))) := by
    decide
  simp only [sgnZ, ind_bz]
  rw [key σ]
  simp only [bz_xor, bz_and]

end Three

section Lower

variable {t : ℕ}

noncomputable def bv (j : Fin t) (σ : Equiv.Perm (Fin 3)) :
    (Fin t × Fin 3) × (Fin t × Fin 3) → ZMod 2 :=
  fun e => ind (e.1.1 = j ∧ e.2.1 = j ∧ σ e.1.2 = e.2.2)

noncomputable def pS (S : Finset (Fin t)) (s : Fin t → Equiv.Perm (Fin 3)) :
    (Fin t × Fin 3) × (Fin t × Fin 3) → ZMod 2 :=
  ∑ i ∈ S, bv i (s i)

noncomputable def fS (S : Finset (Fin t)) (s : Fin t → Equiv.Perm (Fin 3)) : ZMod 2 :=
  ∑ i ∈ S, sgnZ (s i)

def c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def c3' : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

lemma sgn_six : sgnZ (1 : Equiv.Perm (Fin 3)) + sgnZ c3 + sgnZ c3' +
    (sgnZ (Equiv.swap (0 : Fin 3) 1) + sgnZ (Equiv.swap (0 : Fin 3) 2) +
      sgnZ (Equiv.swap (1 : Fin 3) 2)) = 1 := by
  simp only [sgn3, ind_bz]
  decide

lemma bv_six (j : Fin t) : bv j 1 + bv j c3 + bv j c3' =
    bv j (Equiv.swap 0 1) + bv j (Equiv.swap 0 2) + bv j (Equiv.swap 1 2) := by
  funext e
  simp only [Pi.add_apply, bv, ind_bz]
  generalize e.1.2 = k
  generalize e.2.2 = l
  by_cases h1 : e.1.1 = j <;> by_cases h2 : e.2.1 = j <;> simp only [h1, h2, true_and, false_and,
    decide_false, Bool.true_and] <;> revert k l <;> decide

lemma one_block (j : Fin t) :
    ¬ Rep (fun s : Fin t → Equiv.Perm (Fin 3) => bv j (s j)) (fun s => sgnZ (s j)) 0 := by
  rintro ⟨c, w, u, v, h⟩
  have h' : ∀ σ, sgnZ σ = c + w ⬝ᵥ bv j σ := fun σ => by
    have := h (fun _ => σ)
    simpa [evalQ] using this
  have hv := congrArg (w ⬝ᵥ ·) (bv_six j)
  simp only [dotProduct_add] at hv
  have hs := sgn_six
  rw [h', h', h', h', h', h'] at hs
  have : (1 : ZMod 2) = 0 := by
    rw [← hs]
    linear_combination hv + 3 * two c + two (w ⬝ᵥ bv j (Equiv.swap 0 1) + w ⬝ᵥ bv j (Equiv.swap 0 2) +
      w ⬝ᵥ bv j (Equiv.swap 1 2))
  exact z10 this

lemma lower : ∀ (S : Finset (Fin t)) (a : ℕ), Rep (pS S) (fS S) a → S.card ≤ a := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro a _; simp
  | @insert j S hj ih =>
    rintro a ⟨c, w, u, v, h⟩
    obtain ⟨a1, b1, hab, h1, h2⟩ := split (fun s : Fin t → Equiv.Perm (Fin 3) => bv j (s j))
      (pS S) (fun s => sgnZ (s j)) (fS S) 1 1 c w u v (fun s τ => by
        have := h (Function.update τ j (s j))
        have e1 : pS (insert j S) (Function.update τ j (s j)) = bv j (s j) + pS S τ := by
          unfold pS
          rw [Finset.sum_insert hj, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        have e2 : fS (insert j S) (Function.update τ j (s j)) = sgnZ (s j) + fS S τ := by
          unfold fS
          rw [Finset.sum_insert hj, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        rw [e1, e2] at this
        exact this)
    have hb := ih b1 h2
    have ha : 1 ≤ a1 := by
      rcases Nat.eq_zero_or_pos a1 with h0 | h0
      · subst h0; exact absurd h1 (one_block j)
      · exact h0
    rw [Finset.card_insert_of_notMem hj]
    omega

lemma xv_prod (s : Fin t → Equiv.Perm (Fin 3)) :
    xv (Equiv.prodCongrRight fun i => s i) = pS Finset.univ s := by
  funext e
  obtain ⟨⟨a, k⟩, ⟨b, l⟩⟩ := e
  simp only [pS, Finset.sum_apply, bv, xv]
  rw [Finset.sum_eq_single a]
  · by_cases hb : a = b
    · subst hb; simp [ind]
    · simp [ind, hb, Ne.symm hb]
  · intro i _ hi
    simp [ind, Ne.symm hi]
  · simp

lemma sgn_prod (s : Fin t → Equiv.Perm (Fin 3)) :
    sgnZ (Equiv.prodCongrRight fun i => s i) = fS Finset.univ s := by
  rw [← chi_eq_iff, ← sign_chi, Equiv.Perm.sign_prodCongrRight, fS, chi_sum]
  push_cast
  simp only [sign_chi]

end Lower

section Ports

variable {t : ℕ} {J : Finset (Fin t × Fin t)} {P : Equiv.Perm (Fin t × Fin 3)}

def Valid (J : Finset (Fin t × Fin t)) (P : Equiv.Perm (Fin t × Fin 3)) : Prop :=
  ∀ x, x.1 = (P x).1 ∨ (x.2 = 0 ∧ (P x).2 = 0 ∧ (x.1, (P x).1) ∈ J)

lemma F1 (hv : Valid J P) {i : Fin t} {k : Fin 3} (hk : k ≠ 0) : (P (i, k)).1 = i := by
  rcases hv (i, k) with h | ⟨h, _⟩
  · exact h.symm
  · exact absurd h hk

lemma F0 (hv : Valid J P) {i : Fin t} (h : (P (i, 0)).1 ≠ i) :
    (P (i, 0)).2 = 0 ∧ (i, (P (i, 0)).1) ∈ J := by
  rcases hv (i, 0) with h' | ⟨_, h2, h3⟩
  · exact absurd h'.symm h
  · exact ⟨h2, h3⟩

lemma F2 (hv : Valid J P) {i : Fin t} {l : Fin 3} (hl : l ≠ 0) : (P.symm (i, l)).1 = i := by
  have := hv (P.symm (i, l))
  simp only [Equiv.apply_symm_apply] at this
  rcases this with h | ⟨_, h, _⟩
  · exact h
  · exact absurd h hl

lemma key3 : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ a → c ≠ a → b = c := by decide

lemma F3 (hv : Valid J P) {i : Fin t} (h : (P (i, 0)).1 ≠ i) (k : Fin 3) : P (i, k) ≠ (i, 0) := by
  intro hk
  have k0 : k ≠ 0 := by
    rintro rfl
    rw [hk] at h
    exact h rfl
  have pre : ∀ l : Fin 3, l ≠ 0 → ∃ m : Fin 3, m ≠ 0 ∧ m ≠ k ∧ P (i, m) = (i, l) := by
    intro l hl
    refine ⟨(P.symm (i, l)).2, ?_, ?_, ?_⟩
    · intro hm
      have e : P.symm (i, l) = (i, 0) := Prod.ext (F2 hv hl) hm
      have : P (i, 0) = (i, l) := by rw [← e]; simp
      rw [this] at h
      exact h rfl
    · intro hm
      have e : P.symm (i, l) = (i, k) := Prod.ext (F2 hv hl) hm
      have : P (i, k) = (i, l) := by rw [← e]; simp
      rw [hk] at this
      simp only [Prod.mk.injEq, true_and] at this
      exact hl this.symm
    · have e : P.symm (i, l) = (i, (P.symm (i, l)).2) := Prod.ext (F2 hv hl) rfl
      rw [← e]; simp
  obtain ⟨m1, a1, b1, c1⟩ := pre 1 (by decide)
  obtain ⟨m2, a2, b2, c2⟩ := pre 2 (by decide)
  have := key3 k m1 m2 k0 a1 a2 b1 b2
  subst this
  rw [c1] at c2
  simp at c2

lemma F4 (hv : Valid J P) {m i : Fin t} (hmi : m ≠ i) (h : P (m, 0) = (i, 0)) :
    (P (i, 0)).1 ≠ i := by
  intro hi
  have fst : ∀ k, (P (i, k)).1 = i := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact hi
    · exact F1 hv hk
  have inj : Function.Injective fun k => (P (i, k)).2 := by
    intro k k' hkk
    have : P (i, k) = P (i, k') := Prod.ext (by rw [fst, fst]) hkk
    have := P.injective this
    simpa using this
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp inj) 0
  have : P (i, k) = P (m, 0) := by
    rw [h]; exact Prod.ext (fst k) hk
  have := congrArg Prod.fst (P.injective this)
  exact hmi this.symm

def rhoF (P : Equiv.Perm (Fin t × Fin 3)) (i : Fin t) : Fin t := (P (i, 0)).1

lemma ext0 (hv : Valid J P) {i : Fin t} (h : rhoF P i ≠ i) : P (i, 0) = (rhoF P i, 0) :=
  Prod.ext rfl (F0 hv h).1

lemma rho_inj (hv : Valid J P) : Function.Injective (rhoF P) := by
  intro i i' h
  by_contra hne
  by_cases hi : rhoF P i = i <;> by_cases hi' : rhoF P i' = i'
  · exact hne (hi.symm.trans (h.trans hi'))
  · have e := ext0 hv hi'
    rw [← h, hi] at e
    exact F4 hv (Ne.symm hne) e hi
  · have e := ext0 hv hi
    rw [h, hi'] at e
    exact F4 hv hne e hi'
  · have e := ext0 hv hi
    rw [h, ← ext0 hv hi'] at e
    have := congrArg Prod.fst (P.injective e)
    exact hne this

noncomputable def rho (hv : Valid J P) : Equiv.Perm (Fin t) :=
  Equiv.ofBijective (rhoF P) (Finite.injective_iff_bijective.mp (rho_inj hv))

lemma rho_apply (hv : Valid J P) (i : Fin t) : rho hv i = (P (i, 0)).1 := rfl

lemma rho_mem (hv : Valid J P) (hJ : ∀ i, (i, i) ∈ J) (i : Fin t) : (i, rho hv i) ∈ J := by
  by_cases h : (P (i, 0)).1 = i
  · rw [rho_apply, h]; exact hJ i
  · exact (F0 hv h).2

def emb0 : Fin t ≃ {x : Fin t × Fin 3 // x.2 = 0} where
  toFun i := ⟨(i, 0), rfl⟩
  invFun x := x.1.1
  left_inv i := rfl
  right_inv x := by
    obtain ⟨⟨a, b⟩, hb⟩ := x
    simp only at hb
    subst hb
    rfl

noncomputable def hat (hv : Valid J P) : Equiv.Perm (Fin t × Fin 3) :=
  (rho hv).extendDomain emb0

lemma hat_apply (hv : Valid J P) (j : Fin t) (l : Fin 3) :
    hat hv (j, l) = if l = 0 then (rho hv j, 0) else (j, l) := by
  split_ifs with hl
  · subst hl
    exact Equiv.Perm.extendDomain_apply_image (rho hv) emb0 j
  · exact Equiv.Perm.extendDomain_apply_not_subtype (rho hv) emb0 hl

noncomputable def Lm (hv : Valid J P) : Equiv.Perm (Fin t × Fin 3) := (hat hv)⁻¹ * P

lemma hat_L (hv : Valid J P) (x : Fin t × Fin 3) : hat hv (Lm hv x) = P x := by
  simp [Lm]

lemma L_fst (hv : Valid J P) (i : Fin t) (k : Fin 3) : (Lm hv (i, k)).1 = i := by
  have e := hat_L hv (i, k)
  generalize Lm hv (i, k) = y at e
  obtain ⟨j, l⟩ := y
  rw [hat_apply] at e
  split_ifs at e with hl
  · apply (rho hv).injective
    have e1 := congrArg Prod.fst e
    simp only at e1
    rw [e1]
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [F1 hv hk, rho_apply]
      by_contra hne
      apply F3 hv (Ne.symm hne) k
      exact Prod.ext (F1 hv hk) (by rw [← e])
  · have e1 := congrArg Prod.fst e
    simp only at e1
    rw [e1]
    by_cases hk : k = 0
    · subst hk
      by_contra hne
      have := (F0 hv hne).1
      rw [← e] at this
      exact hl this
    · exact F1 hv hk

lemma sig_inj (hv : Valid J P) (i : Fin t) : Function.Injective fun k => (Lm hv (i, k)).2 := by
  intro k k' hkk
  have : Lm hv (i, k) = Lm hv (i, k') := Prod.ext (by rw [L_fst, L_fst]) hkk
  have := (Lm hv).injective this
  simpa using this

noncomputable def sig (hv : Valid J P) (i : Fin t) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (sig_inj hv i))

lemma L_eq (hv : Valid J P) : Lm hv = Equiv.prodCongrRight fun i => sig hv i := by
  ext x
  · obtain ⟨i, k⟩ := x
    simp [L_fst]
  · obtain ⟨i, k⟩ := x
    simp [sig]

lemma P_eq (hv : Valid J P) : P = hat hv * Lm hv := by
  simp [Lm]

lemma sgn_P (hv : Valid J P) : sgnZ P = sgnZ (rho hv) + ∑ i, sgnZ (sig hv i) := by
  rw [← chi_eq_iff, chi_add, chi_sum, ← sign_chi, ← sign_chi]
  conv_lhs => rw [P_eq hv]
  rw [Equiv.Perm.sign_mul, hat, Equiv.Perm.sign_extendDomain, L_eq hv,
    Equiv.Perm.sign_prodCongrRight]
  push_cast
  simp only [sign_chi]

lemma bit (hv : Valid J P) (i : Fin t) (k l : Fin 3) (h : l ≠ 0 ∨ k ≠ 0) :
    ind (sig hv i k = l) = ind (P (i, k) = (i, l)) := by
  have e : sig hv i k = l ↔ P (i, k) = hat hv (i, l) := by
    rw [← hat_L hv]
    constructor
    · intro h'
      congr 1
      exact Prod.ext (L_fst hv i k) h'
    · intro h'
      have := congrArg Prod.snd ((hat hv).injective h')
      exact this
  have e2 : P (i, k) = hat hv (i, l) ↔ P (i, k) = (i, l) := by
    rw [hat_apply]
    split_ifs with hl
    · subst hl
      have hk : k ≠ 0 := by rcases h with h | h; exact absurd rfl h; exact h
      by_cases hr : (P (i, 0)).1 = i
      · rw [rho_apply, hr]
      · constructor
        · intro h'
          have := congrArg Prod.fst h'
          rw [F1 hv hk, rho_apply] at this
          exact absurd this.symm hr
        · intro h'
          exact absurd h' (F3 hv hr k)
    · rfl
  unfold ind
  congr 1
  exact propext (e.trans e2)

lemma bit10 (hv : Valid J P) (i : Fin t) : ind (sig hv i 1 = 0) = ind (P (i, 1) = (i, 0)) :=
  bit hv i 1 0 (Or.inr (by decide))

lemma bit20 (hv : Valid J P) (i : Fin t) : ind (sig hv i 2 = 0) = ind (P (i, 2) = (i, 0)) :=
  bit hv i 2 0 (Or.inr (by decide))

lemma bit21 (hv : Valid J P) (i : Fin t) : ind (sig hv i 2 = 1) = ind (P (i, 2) = (i, 1)) :=
  bit hv i 2 1 (Or.inl (by decide))

lemma bit01 (hv : Valid J P) (i : Fin t) : ind (sig hv i 0 = 1) = ind (P (i, 0) = (i, 1)) :=
  bit hv i 0 1 (Or.inl (by decide))

noncomputable def psi (w : Fin t × Fin t → ZMod 2) : (Fin t × Fin 3) × (Fin t × Fin 3) → ZMod 2 :=
  fun e => if e.1.2 = 0 ∧ (e.1.1 = e.2.1 ∨ e.2.2 = 0) then w (e.1.1, e.2.1) else 0

lemma psi_dot (hv : Valid J P) (w : Fin t × Fin t → ZMod 2) :
    psi w ⬝ᵥ xv P = w ⬝ᵥ xv (rho hv) := by
  rw [dot_xv, dot_xv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  have c0 : (0 : Fin 3) = 0 ∧ (i = (P (i, 0)).1 ∨ (P (i, 0)).2 = 0) := by
    refine ⟨rfl, ?_⟩
    by_cases h : (P (i, 0)).1 = i
    · exact Or.inl h.symm
    · exact Or.inr (F0 hv h).1
  simp only [psi, c0, if_true]
  simp [rho_apply]

lemma single_dot (a b : Fin t × Fin 3) :
    Pi.single (a, b) 1 ⬝ᵥ xv P = ind (P a = b) := by
  rw [single_dotProduct, one_mul]
  rfl

lemma mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p inst s x

end Ports

lemma upper {t : ℕ} (J : Finset (Fin t × Fin t)) (hJ : ∀ i, (i, i) ∈ J) (c0 : ZMod 2)
    (w0 : Fin t × Fin t → ZMod 2) (u0 v0 : Fin t → Fin t × Fin t → ZMod 2)
    (hrep : ∀ ρ : Equiv.Perm (Fin t), (∀ i, (i, ρ i) ∈ J) → sgnZ ρ = evalQ c0 w0 u0 v0 (xv ρ))
    (hz : ∀ ρ : Equiv.Perm (Fin t), (∀ i, (i, ρ i) ∈ J) → ∀ i, ρ i = i →
      u0 i ⬝ᵥ xv ρ = 0 ∧ v0 i ⬝ᵥ xv ρ = 0)
    (G : Finset ((Fin t × Fin 3) × (Fin t × Fin 3)))
    (hG : ∀ e, e ∈ G → e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1, e.2.1) ∈ J)) :
    Rep (fun π : {π : Equiv.Perm (Fin t × Fin 3) // ∀ x, (x, π x) ∈ G} => xv π.1)
      (fun π => sgnZ π.1) t := by
  refine ⟨c0, psi w0 + ∑ i, (Pi.single ((i, 1), (i, 0)) 1 + Pi.single ((i, 2), (i, 0)) 1 +
      Pi.single ((i, 2), (i, 1)) 1),
    fun a => psi (u0 a) + Pi.single ((a, 0), (a, 1)) 1,
    fun a => psi (v0 a) + Pi.single ((a, 2), (a, 0)) 1, ?_⟩
  rintro ⟨P, hP⟩
  have hv : Valid J P := fun x => hG _ (hP x)
  simp only
  rw [sgn_P hv, hrep _ (rho_mem hv hJ)]
  simp only [evalQ, add_dotProduct, sum_dotProduct, single_dot, psi_dot hv, sgn3]
  simp only [bit10 hv, bit20 hv, bit21 hv, bit01 hv]
  have key : ∀ a, (u0 a ⬝ᵥ xv (rho hv) + ind (P (a, 0) = (a, 1))) *
      (v0 a ⬝ᵥ xv (rho hv) + ind (P (a, 2) = (a, 0))) =
      u0 a ⬝ᵥ xv (rho hv) * v0 a ⬝ᵥ xv (rho hv) +
        ind (P (a, 0) = (a, 1)) * ind (P (a, 2) = (a, 0)) := by
    intro a
    by_cases h : (P (a, 0)).1 = a
    · obtain ⟨h1, h2⟩ := hz _ (rho_mem hv hJ) a (by rw [rho_apply]; exact h)
      rw [h1, h2]; ring
    · have h1 : ind (P (a, 0) = (a, 1)) = 0 := by
        unfold ind
        rw [if_neg]
        intro e
        rw [e] at h
        exact h rfl
      have h2 : ind (P (a, 2) = (a, 0)) = 0 := by
        unfold ind
        rw [if_neg]
        exact F3 hv h 2
      rw [h1, h2]; ring
  simp only [key, Finset.sum_add_distrib]
  ring

end PEqualNP.Outside.L_pcx_587

open PEqualNP.Outside.L_pcx_587

theorem PEqualNP.Outside.L_pcx_587 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let read := fun {I : Type} [Fintype I] [DecidableEq I]
  (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
let agrees := fun {I : Type} [Fintype I] [DecidableEq I]
  (H C : Finset (I × I)) (flip : Bool) (k : ℕ) (U V : Fin k → Finset (I × I)) =>
  ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
    (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π *
      ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then -1 else 1
∀ (t : ℕ) (J C : Finset (Fin t × Fin t)) (flip : Bool)
  (U V : Fin t → Finset (Fin t × Fin t)),
  (∀ i, (i,i) ∈ J) → agrees J C flip t U V →
  (∀ π : Equiv.Perm (Fin t), (∀ i, (i,π i) ∈ J) → ∀ i,
    π i = i → read (U i) π = 1 ∧ read (V i) π = 1) →
  let I := Fin t × Fin 3
  let G := Finset.univ.filter (fun e : I × I =>
    e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1,e.2.1) ∈ J))
  ∀ g : ℕ, (∃ (C' : Finset (I × I)) (flip' : Bool)
    (U' V' : Fin g → Finset (I × I)), agrees G C' flip' g U' V') ↔ t ≤ g) := by
  intro read agrees t J C flip U V hJ hag hfix I G g
  have hag' : AgreesP J C flip t U V := hag
  have hfix' : ∀ ρ : Equiv.Perm (Fin t), (∀ i, (i, ρ i) ∈ J) → ∀ i, ρ i = i →
      mv (U i) ⬝ᵥ xv ρ = 0 ∧ mv (V i) ⬝ᵥ xv ρ = 0 := by
    intro ρ hρ i hi
    have h := hfix ρ hρ i hi
    change readP (U i) ρ = 1 ∧ readP (V i) ρ = 1 at h
    rw [readP_eq, readP_eq] at h
    exact ⟨chi_one h.1, chi_one h.2⟩
  have hGm : ∀ e, e ∈ G → e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1, e.2.1) ∈ J) := by
    intro e he
    exact (mem_filter'.mp he).2
  have hGm' : ∀ e : (Fin t × Fin 3) × (Fin t × Fin 3), e.1.1 = e.2.1 → e ∈ G := by
    intro e he
    exact mem_filter'.mpr ⟨Finset.mem_univ _, Or.inl he⟩
  change (∃ (C' : Finset ((Fin t × Fin 3) × (Fin t × Fin 3))) (flip' : Bool)
    (U' V' : Fin g → Finset ((Fin t × Fin 3) × (Fin t × Fin 3))), AgreesP G C' flip' g U' V') ↔ t ≤ g
  rw [agrees_iff]
  constructor
  · rintro ⟨c, w, u, v, h⟩
    have hv : ∀ (s : Fin t → Equiv.Perm (Fin 3)) x,
        (x, (Equiv.prodCongrRight fun i => s i) x) ∈ G := fun s x => hGm' _ (by simp)
    have := lower Finset.univ g ⟨c, w, u, v, fun s => by
      have := h ⟨_, hv s⟩
      rw [← xv_prod, ← sgn_prod]
      exact this⟩
    simpa using this
  · intro htg
    exact rep_pad (upper J hJ _ _ _ _ (agrees_eval hag') hfix' G hGm) htg
