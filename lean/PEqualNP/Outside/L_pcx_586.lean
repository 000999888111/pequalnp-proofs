import Mathlib
import PEqualNP.Defs

open Matrix

namespace PEqualNP.Outside.L_pcx_586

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

def FitsP {I : Type} [Fintype I] [DecidableEq I] (H : Finset (I × I)) (g : ℕ) : Prop :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  let read := fun (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
  ∃ (flip : Bool) (C : Finset (I × I)) (U V : Fin g → Finset (I × I)),
    ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
      (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π *
        ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then -1 else 1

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

lemma fits_iff (H : Finset (I × I)) (g : ℕ) :
    FitsP H g ↔ Rep (fun π : {π : Equiv.Perm I // ∀ i, (i, π i) ∈ H} => xv π.1)
      (fun π => sgnZ π.1) g := by
  unfold FitsP
  simp only [ite_chi, ind_chi, sign_chi, ← chi_sum, ← chi_add, chi_eq_iff]
  constructor
  · rintro ⟨flip, C, U, V, h⟩
    exact ⟨ind (flip = true), mv C, fun a => mv (U a), fun a => mv (V a),
      fun π => by simp only [evalQ, mv_dot]; convert h π.1 π.2⟩
  · rintro ⟨c, w, u, v, h⟩
    refine ⟨decide (c = 1), Finset.univ.filter fun e => w e = 1,
      fun a => Finset.univ.filter fun e => u a e = 1,
      fun a => Finset.univ.filter fun e => v a e = 1, fun π hπ => ?_⟩
    simp only [← mv_dot, mv_mk, ind_decide]
    have := h ⟨π, hπ⟩
    simp only [evalQ] at this
    convert this

end Perm

section Blocks

variable {I1 I2 : Type} [Fintype I1] [Fintype I2]

def emb1 (x : I1 × I1 → ZMod 2) : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2 := fun e =>
  Sum.elim (fun a => Sum.elim (fun b => x (a, b)) (fun _ => 0)) (fun _ => 0) e.1 e.2

def emb2 (x : I2 × I2 → ZMod 2) : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2 := fun e =>
  Sum.elim (fun _ => 0) (fun a => Sum.elim (fun _ => 0) (fun b => x (a, b))) e.1 e.2

def pull1 (w : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) : I1 × I1 → ZMod 2 := fun e =>
  w (Sum.inl e.1, Sum.inl e.2)

def pull2 (w : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) : I2 × I2 → ZMod 2 := fun e =>
  w (Sum.inr e.1, Sum.inr e.2)

lemma dot1 (w : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) (x : I1 × I1 → ZMod 2) :
    w ⬝ᵥ emb1 x = pull1 w ⬝ᵥ x := by
  simp [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, emb1, pull1]

lemma dot2 (w : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) (x : I2 × I2 → ZMod 2) :
    w ⬝ᵥ emb2 x = pull2 w ⬝ᵥ x := by
  simp [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, emb2, pull2]

lemma p11 (w : I1 × I1 → ZMod 2) : pull1 (emb1 (I2 := I2) w) = w := by
  funext e; rfl

lemma p12 (w : I2 × I2 → ZMod 2) : pull1 (emb2 (I1 := I1) w) = 0 := by
  funext e; rfl

lemma p21 (w : I1 × I1 → ZMod 2) : pull2 (emb1 (I2 := I2) w) = 0 := by
  funext e; rfl

lemma p22 (w : I2 × I2 → ZMod 2) : pull2 (emb2 (I1 := I1) w) = w := by
  funext e; rfl

lemma pull1_add (w w' : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) : pull1 (w + w') = pull1 w + pull1 w' := by
  funext e; rfl

lemma pull2_add (w w' : (I1 ⊕ I2) × (I1 ⊕ I2) → ZMod 2) : pull2 (w + w') = pull2 w + pull2 w' := by
  funext e; rfl

lemma rep_combine {ι : Type} {a b : ℕ} (x1 : ι → I1 × I1 → ZMod 2) (x2 : ι → I2 × I2 → ZMod 2)
    (F : ι → ZMod 2) (c1 : ZMod 2) (w1 : I1 × I1 → ZMod 2) (u1 v1 : Fin a → I1 × I1 → ZMod 2)
    (c2 : ZMod 2) (w2 : I2 × I2 → ZMod 2) (u2 v2 : Fin b → I2 × I2 → ZMod 2)
    (h : ∀ s, F s = evalQ c1 w1 u1 v1 (x1 s) + evalQ c2 w2 u2 v2 (x2 s)) :
    Rep (fun s => emb1 (x1 s) + emb2 (x2 s)) F (a + b) := by
  refine ⟨c1 + c2, emb1 w1 + emb2 w2, Fin.append (fun i => emb1 (u1 i)) (fun i => emb2 (u2 i)),
    Fin.append (fun i => emb1 (v1 i)) (fun i => emb2 (v2 i)), fun s => ?_⟩
  rw [h s]
  simp only [evalQ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, dotProduct_add,
    dot1, dot2, pull1_add, pull2_add, add_dotProduct, p11, p12, p21, p22, zero_dotProduct, add_zero, zero_add]
  ring

variable [DecidableEq I1] [DecidableEq I2]

lemma xv_sum (π1 : Equiv.Perm I1) (π2 : Equiv.Perm I2) :
    xv (Equiv.Perm.sumCongr π1 π2) = emb1 (xv π1) + emb2 (xv π2) := by
  funext e
  rcases e with ⟨a | a, b | b⟩ <;> simp [xv, emb1, emb2, ind]

lemma sgn_sum (π1 : Equiv.Perm I1) (π2 : Equiv.Perm I2) :
    sgnZ (Equiv.Perm.sumCongr π1 π2) = sgnZ π1 + sgnZ π2 := by
  rw [← chi_eq_iff, chi_add, ← sign_chi, ← sign_chi, ← sign_chi, Equiv.Perm.sign_sumCongr]
  push_cast
  rfl

lemma mem_union' {α : Type} {inst : DecidableEq α} {s t : Finset α} {x : α} :
    (letI := inst; x ∈ s ∪ t) ↔ x ∈ s ∨ x ∈ t := by
  exact @Finset.mem_union α inst s t x

lemma mem_image' {α β : Type} {inst : DecidableEq β} {f : α → β} {s : Finset α} {y : β} :
    y ∈ @Finset.image α β inst f s ↔ ∃ x ∈ s, f x = y := by
  exact @Finset.mem_image α β inst f s y

end Blocks

end PEqualNP.Outside.L_pcx_586

open PEqualNP.Outside.L_pcx_586

theorem PEqualNP.Outside.L_pcx_586 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let fits := fun {I : Type} [Fintype I] [DecidableEq I] (H : Finset (I × I)) (g : ℕ) =>
  let read := fun (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
  ∃ (flip : Bool) (C : Finset (I × I)) (U V : Fin g → Finset (I × I)),
    ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
      (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π *
        ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then -1 else 1
∀ (m n : ℕ) (H : Finset (Fin m × Fin m)) (J : Finset (Fin n × Fin n)),
  (∃ π : Equiv.Perm (Fin m), ∀ i, (i,π i) ∈ H) →
  (∃ τ : Equiv.Perm (Fin n), ∀ j, (j,τ j) ∈ J) →
  let B : Finset ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) :=
    H.image (fun e => (Sum.inl e.1, Sum.inl e.2)) ∪
    J.image (fun e => (Sum.inr e.1, Sum.inr e.2))
  ∀ g : ℕ, fits B g ↔ ∃ a b : ℕ, a+b ≤ g ∧ fits H a ∧ fits J b) := by
  intro fits m n H J h1 h2 B g
  change FitsP B g ↔ ∃ a b : ℕ, a + b ≤ g ∧ FitsP H a ∧ FitsP J b
  classical
  rw [fits_iff]
  simp only [fits_iff]
  obtain ⟨π1₀, hπ1₀⟩ := h1
  obtain ⟨π2₀, hπ2₀⟩ := h2
  have validB : ∀ (π1 : Equiv.Perm (Fin m)) (π2 : Equiv.Perm (Fin n)),
      (∀ i, (i, π1 i) ∈ H) → (∀ j, (j, π2 j) ∈ J) →
      ∀ k, (k, Equiv.Perm.sumCongr π1 π2 k) ∈ B := by
    intro π1 π2 hp1 hp2 k
    rcases k with i | j
    · exact mem_union'.mpr (Or.inl (mem_image'.mpr ⟨(i, π1 i), hp1 i, rfl⟩))
    · exact mem_union'.mpr (Or.inr (mem_image'.mpr ⟨(j, π2 j), hp2 j, rfl⟩))
  constructor
  · rintro ⟨c, w, u, v, h⟩
    obtain ⟨a, b, hab, ha, hb⟩ := split
      (fun π1 : {π : Equiv.Perm (Fin m) // ∀ i, (i, π i) ∈ H} => emb1 (I2 := Fin n) (xv π1.1))
      (fun π2 : {π : Equiv.Perm (Fin n) // ∀ i, (i, π i) ∈ J} => emb2 (I1 := Fin m) (xv π2.1))
      (fun π1 => sgnZ π1.1) (fun π2 => sgnZ π2.1) ⟨π1₀, hπ1₀⟩ ⟨π2₀, hπ2₀⟩ c w u v
      (fun s t => by
        have := h ⟨Equiv.Perm.sumCongr s.1 t.1, validB _ _ s.2 t.2⟩
        simp only [sgn_sum, xv_sum] at this
        convert this using 2)
    exact ⟨a, b, hab, rep_pull emb1 pull1 dot1 ha, rep_pull emb2 pull2 dot2 hb⟩
  · rintro ⟨a, b, hab, ⟨c1, w1, u1, v1, ha⟩, ⟨c2, w2, u2, v2, hb⟩⟩
    refine rep_pad ?_ hab
    have dec : ∀ π : {π : Equiv.Perm (Fin m ⊕ Fin n) // ∀ k, (k, π k) ∈ B},
        ∃ (π1 : {π : Equiv.Perm (Fin m) // ∀ i, (i, π i) ∈ H})
          (π2 : {π : Equiv.Perm (Fin n) // ∀ i, (i, π i) ∈ J}),
          π.1 = Equiv.Perm.sumCongr π1.1 π2.1 := by
      rintro ⟨π, hπ⟩
      have hl : ∀ i, ∃ j, π (Sum.inl i) = Sum.inl j ∧ (i, j) ∈ H := by
        intro i
        rcases mem_union'.mp (hπ (Sum.inl i)) with h | h
        · obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image'.mp h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          obtain ⟨rfl, he⟩ := he
          exact ⟨b, he.symm, hab⟩
        · obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image'.mp h
          simp at he
      have hr : ∀ j, ∃ j', π (Sum.inr j) = Sum.inr j' ∧ (j, j') ∈ J := by
        intro i
        rcases mem_union'.mp (hπ (Sum.inr i)) with h | h
        · obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image'.mp h
          simp at he
        · obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image'.mp h
          simp only [Prod.mk.injEq, Sum.inr.injEq] at he
          obtain ⟨rfl, he⟩ := he
          exact ⟨b, he.symm, hab⟩
      choose φ hφ using hl
      choose ψ hψ using hr
      have iφ : Function.Injective φ := by
        intro i i' hii
        have : π (Sum.inl i) = π (Sum.inl i') := by rw [(hφ i).1, (hφ i').1, hii]
        exact Sum.inl_injective (π.injective this)
      have iψ : Function.Injective ψ := by
        intro i i' hii
        have : π (Sum.inr i) = π (Sum.inr i') := by rw [(hψ i).1, (hψ i').1, hii]
        exact Sum.inr_injective (π.injective this)
      refine ⟨⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp iφ), fun i => (hφ i).2⟩,
        ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp iψ), fun i => (hψ i).2⟩, ?_⟩
      ext k
      rcases k with i | i
      · simp [(hφ i).1]
      · simp [(hψ i).1]
    choose d1 d2 hd using dec
    have hc := rep_combine (fun s => xv (d1 s).1) (fun s => xv (d2 s).1) (fun s => sgnZ s.1)
      c1 w1 u1 v1 c2 w2 u2 v2 (fun s => by
        rw [hd s, sgn_sum]
        exact congrArg₂ (· + ·) (ha (d1 s)) (hb (d2 s)))
    have e : (fun s : {π : Equiv.Perm (Fin m ⊕ Fin n) // ∀ k, (k, π k) ∈ B} => xv s.1) =
        fun s => emb1 (xv (d1 s).1) + emb2 (xv (d2 s).1) := funext fun s => by rw [hd s, xv_sum]
    rw [e]
    exact hc
