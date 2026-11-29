import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2078_aux

open Classical

def lbl (n : Nat) (s : Bool) (i p : Nat) : Nat :=
  (if s then 2 * n * n else 0) + 2 * n * i + p

def edgeEnds (n : Nat) : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))) → Nat × Nat :=
  Sum.elim
    (fun a => (lbl n false a.1.val (2 * a.2.val), lbl n true a.2.val (2 * a.1.val)))
    (fun u => (lbl n u.1 u.2.1.val u.2.2.val, lbl n u.1 u.2.1.val (u.2.2.val + 1)))

def edgeHit (n : Nat) (v : Fin (4 * n * n)) (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) : Prop :=
  v.val = (edgeEnds n e).1 ∨ v.val = (edgeEnds n e).2

lemma edgeEnds_lt (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) :
    (edgeEnds n e).1 < 4 * n * n ∧ (edgeEnds n e).2 < 4 * n * n := by
  cases e with
  | inl a =>
    dsimp only [edgeEnds, Sum.elim_inl, lbl]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    have hm1 : 2 * n * (a.1.val + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
    have hm2 : 2 * n * (a.2.val + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
    have hm3 : 2 * n * (a.1.val + 1) = 2 * n * a.1.val + 2 * n := by ring
    have hm4 : 2 * n * (a.2.val + 1) = 2 * n * a.2.val + 2 * n := by ring
    have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
    omega
  | inr u =>
    rcases u with ⟨s, i, p⟩
    dsimp only [edgeEnds, Sum.elim_inr, lbl]
    have hi := i.isLt
    have hp := p.isLt
    have hm1 : 2 * n * (i.val + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
    have hm2 : 2 * n * (i.val + 1) = 2 * n * i.val + 2 * n := by ring
    have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

def vtxCol (n : Nat) (v : Fin (4 * n * n)) : Bool :=
  xor (decide (2 * n * n ≤ v.val)) (decide ((v.val % (2 * n)) % 2 = 1))

lemma vtxCol_lbl (n : Nat) (s : Bool) (i p : Nat) (hi : i < n) (hp : p < 2 * n)
    (v : Fin (4 * n * n)) (hv : v.val = lbl n s i p) :
    vtxCol n v = xor s (decide (p % 2 = 1)) := by
  have hm1 : 2 * n * (i + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
  have hm2 : 2 * n * (i + 1) = 2 * n * i + 2 * n := by ring
  have hmod : lbl n s i p % (2 * n) = p := by
    dsimp only [lbl]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    · simp only [↓reduceIte]
      have hsum : 2 * n * n + 2 * n * i + p = p + (n + i) * (2 * n) := by ring
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [vtxCol, hv, hmod]
  dsimp only [lbl]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hnot : ¬ (2 * n * n ≤ 2 * n * i + p) := by omega
    simp [hnot]
  · simp only [↓reduceIte]
    have hge : 2 * n * n ≤ 2 * n * n + 2 * n * i + p := by omega
    simp [hge]

lemma edgeEnds_bipartite (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) :
    let hlt := edgeEnds_lt n hn e
    vtxCol n ⟨(edgeEnds n e).1, hlt.1⟩ ≠ vtxCol n ⟨(edgeEnds n e).2, hlt.2⟩ := by
  intro hlt
  cases e with
  | inl a =>
    have h1 := vtxCol_lbl n false a.1.val (2 * a.2.val) a.1.isLt (by have := a.2.isLt; omega)
      ⟨(edgeEnds n (Sum.inl a)).1, hlt.1⟩ rfl
    have h2 := vtxCol_lbl n true a.2.val (2 * a.1.val) a.2.isLt (by have := a.1.isLt; omega)
      ⟨(edgeEnds n (Sum.inl a)).2, hlt.2⟩ rfl
    rw [h1, h2]
    simp [Nat.mul_mod_right]
  | inr u =>
    rcases u with ⟨s, i, p⟩
    have h1 := vtxCol_lbl n s i.val p.val i.isLt (by have := p.isLt; omega)
      ⟨(edgeEnds n (Sum.inr (s, i, p))).1, hlt.1⟩ rfl
    have h2 := vtxCol_lbl n s i.val (p.val + 1) i.isLt (by have := p.isLt; omega)
      ⟨(edgeEnds n (Sum.inr (s, i, p))).2, hlt.2⟩ rfl
    rw [h1, h2]
    have hpar : decide ((p.val + 1) % 2 = 1) = !(decide (p.val % 2 = 1)) := by
      cases hp : p.val % 2 with
      | zero => simp [Nat.add_mod, hp]
      | succ r =>
        have hr : r = 0 := by have := Nat.mod_lt p.val (by decide : 0 < 2); omega
        subst hr; simp [Nat.add_mod, hp]
    rw [hpar]
    cases s <;> cases decide (p.val % 2 = 1) <;> decide

lemma edgeEnds_ne (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) :
    (edgeEnds n e).1 ≠ (edgeEnds n e).2 := by
  intro heq
  have hbip := edgeEnds_bipartite n hn e
  apply hbip
  congr 1; exact Fin.ext heq

def uEnd (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) : Fin (4 * n * n) :=
  ⟨(edgeEnds n e).1, (edgeEnds_lt n hn e).1⟩

def wEnd (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) : Fin (4 * n * n) :=
  ⟨(edgeEnds n e).2, (edgeEnds_lt n hn e).2⟩

def colSgn (n : Nat) (v : Fin (4 * n * n)) : ZMod 3 :=
  if vtxCol n v then 1 else -1

lemma colSgn_mul_self (n : Nat) (v : Fin (4 * n * n)) : colSgn n v * colSgn n v = 1 := by
  dsimp only [colSgn]; split_ifs <;> rfl

lemma colSgn_edge_opp (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) :
    colSgn n (wEnd n hn e) = - colSgn n (uEnd n hn e) := by
  have hne := edgeEnds_bipartite n hn e
  dsimp only [colSgn, uEnd, wEnd] at hne ⊢
  cases hc1 : vtxCol n ⟨(edgeEnds n e).1, (edgeEnds_lt n hn e).1⟩ <;>
    cases hc2 : vtxCol n ⟨(edgeEnds n e).2, (edgeEnds_lt n hn e).2⟩ <;> simp_all

def incVec (n : Nat) (hn : 1 ≤ n)
    (e : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))) : Fin (4 * n * n) → ZMod 3 :=
  Pi.single (uEnd n hn e) (1 : ZMod 3) - Pi.single (wEnd n hn e) (1 : ZMod 3)

noncomputable def spanEdges (n : Nat) (hn : 1 ≤ n)
    (F : Finset (Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))))) :
    Submodule (ZMod 3) (Fin (4 * n * n) → ZMod 3) :=
  Submodule.span (ZMod 3) (F.image (incVec n hn) : Set (Fin (4 * n * n) → ZMod 3))

noncomputable def annEdges (n : Nat) (hn : 1 ≤ n)
    (F : Finset (Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))))) :
    Submodule (ZMod 3) (Fin (4 * n * n) → ZMod 3) :=
  { carrier := { f | ∀ e ∈ F, f (uEnd n hn e) = f (wEnd n hn e) }
    zero_mem' := fun _ _ => rfl, add_mem' := fun hf hg e he => by simp only [Pi.add_apply, hf e he, hg e he]
    smul_mem' := fun c _ hf e he => by simp only [Pi.smul_apply, hf e he] }

lemma card_submodule_eq_three_pow {α : Type} [Fintype α]
    (M : Submodule (ZMod 3) (α → ZMod 3)) :
    Fintype.card M = 3 ^ Module.finrank (ZMod 3) M := by
  let e : M ≃ₗ[ZMod 3] (Fin (Module.finrank (ZMod 3) M) → ZMod 3) :=
    (Module.finBasis (ZMod 3) M).equivFun
  rw [Fintype.card_congr e.toEquiv]
  simp [ZMod.card, Fintype.card_fin]

lemma finrank_span_add_ann (n : Nat) (hn : 1 ≤ n)
    (F : Finset (Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))))) :
    Module.finrank (ZMod 3) (spanEdges n hn F) + Module.finrank (ZMod 3) (annEdges n hn F) =
      4 * n * n := by
  let dot : (Fin (4 * n * n) → ZMod 3) → (Fin (4 * n * n) → ZMod 3) → ZMod 3 :=
    fun f y => ∑ v : Fin (4 * n * n), f v * y v
  let res : (Fin (4 * n * n) → ZMod 3) →ₗ[ZMod 3] (spanEdges n hn F →ₗ[ZMod 3] ZMod 3) :=
    { toFun := fun f =>
        { toFun := fun y => dot f y.1
          map_add' := fun y1 y2 => by
            dsimp only [dot]; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            dsimp only [dot]; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum, mul_left_comm] }
      map_add' := fun f1 f2 => by
        ext y; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext y; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_res : LinearMap.ker res = annEdges n hn F := by
    ext f
    simp only [LinearMap.mem_ker, annEdges, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk]
    constructor
    · intro hf e he
      have hmem : incVec n hn e ∈ spanEdges n hn F :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
      have h0 : res f ⟨incVec n hn e, hmem⟩ = 0 := by rw [hf]; rfl
      have hcalc : dot f (incVec n hn e) = f (uEnd n hn e) - f (wEnd n hn e) := by
        dsimp only [dot, incVec]
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change dot f (incVec n hn e) = 0 at h0
      rw [hcalc] at h0
      exact sub_eq_zero.mp h0
    · intro hf
      ext ⟨y, hy⟩
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨e, he, rfl⟩
        dsimp only [dot, incVec]
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hf e he, sub_self]
      · simp [dot]
      · intro z1 z2 _ _ h1 h2
        dsimp only [dot] at h1 h2 ⊢
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
      · intro c z _ h1
        dsimp only [dot] at h1 ⊢
        have hmul : ∑ v : Fin (4 * n * n), f v * (c • z) v = c * ∑ v : Fin (4 * n * n), f v * z v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hmul, h1, mul_zero]
  have hge : 4 * n * n ≤ Module.finrank (ZMod 3) (spanEdges n hn F) + Module.finrank (ZMod 3) (annEdges n hn F) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    have hVdim : Module.finrank (ZMod 3) (Fin (4 * n * n) → ZMod 3) = 4 * n * n := by simp
    rw [hker_res, hVdim] at hrn
    have hle_rng : Module.finrank (ZMod 3) (LinearMap.range res) ≤
        Module.finrank (ZMod 3) (spanEdges n hn F →ₗ[ZMod 3] ZMod 3) := Submodule.finrank_le _
    have hdual : Module.finrank (ZMod 3) (spanEdges n hn F →ₗ[ZMod 3] ZMod 3) =
        Module.finrank (ZMod 3) (spanEdges n hn F) := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    omega
  have hle : Module.finrank (ZMod 3) (spanEdges n hn F) + Module.finrank (ZMod 3) (annEdges n hn F) ≤ 4 * n * n := by
    let pairQ : spanEdges n hn F →ₗ[ZMod 3] (((Fin (4 * n * n) → ZMod 3) ⧸ annEdges n hn F) →ₗ[ZMod 3] ZMod 3) :=
      { toFun := fun y =>
          Submodule.liftQ (annEdges n hn F)
            { toFun := fun f => dot f y.1
              map_add' := fun f1 f2 => by
                dsimp only [dot]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
              map_smul' := fun c f => by
                dsimp only [dot]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
            (by
              intro f hf
              simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
              have h0 : res f y = 0 := by
                have hfk : f ∈ LinearMap.ker res := by rw [hker_res]; exact hf
                rw [LinearMap.mem_ker.mp hfk]; rfl
              exact h0)
        map_add' := fun y1 y2 => by
          apply Submodule.linearMap_qext
          ext f
          dsimp only [dot]
          simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
            mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          apply Submodule.linearMap_qext
          ext f
          dsimp only [dot]
          simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm] }
    have hinj : Function.Injective pairQ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      apply Subtype.ext
      ext v
      have h0 : pairQ y (Submodule.Quotient.mk (Pi.single v (1 : ZMod 3))) = 0 := by rw [hy]; rfl
      dsimp only [pairQ, dot] at h0
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have hle1 : Module.finrank (ZMod 3) (spanEdges n hn F) ≤
        Module.finrank (ZMod 3) (((Fin (4 * n * n) → ZMod 3) ⧸ annEdges n hn F) →ₗ[ZMod 3] ZMod 3) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hle1
    have hq := Submodule.finrank_quotient_add_finrank (annEdges n hn F)
    have hVdim : Module.finrank (ZMod 3) (Fin (4 * n * n) → ZMod 3) = 4 * n * n := by simp
    rw [hVdim] at hq
    omega
  omega

lemma total_image_eq_span (n : Nat) (hn : 1 ≤ n)
    (order : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))) ≃
      Fin (Fintype.card (Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))))))
    (t : Nat) :
    let E := Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))
    let V := Fin (4 * n * n)
    let total := fun (side : Bool) (x : E → Fin 3) (v : V) =>
      ∑ e : E, if decide ((order e).val < t) = side ∧ edgeHit n v e then x e else 0
    let Ftrue : Finset E := Finset.univ.filter (fun e => (order e).val < t)
    let Ffalse : Finset E := Finset.univ.filter (fun e => ¬ ((order e).val < t))
    (((Finset.univ : Finset (E → Fin 3)).image (total true)) ∩
      ((Finset.univ : Finset (E → Fin 3)).image (total false))).card =
      3 ^ Module.finrank (ZMod 3) ↥(spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse) := by
  intro E V total Ftrue Ffalse
  let toZ3 : (V → Fin 3) ≃ (V → ZMod 3) :=
    { toFun := fun y v => colSgn n v * ((y v).val : ZMod 3)
      invFun := fun z v => ⟨(colSgn n v * z v).val, ZMod.val_lt _⟩
      left_inv := fun y => by
        ext v; dsimp only
        rw [← mul_assoc, colSgn_mul_self, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (y v).isLt]
      right_inv := fun z => by
        ext v; dsimp only
        rw [ZMod.natCast_zmod_val, ← mul_assoc, colSgn_mul_self, one_mul] }
  have hcast_sum : ∀ (S : Finset E) (f : E → Fin 3),
      (((∑ e ∈ S, f e : Fin 3).val : Nat) : ZMod 3) = ∑ e ∈ S, ((f e).val : ZMod 3) := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      have hadd : ((f a + ∑ e ∈ S, f e : Fin 3).val : ZMod 3) = ((f a).val : ZMod 3) + ((∑ e ∈ S, f e : Fin 3).val : ZMod 3) := by
        have hv : (f a + ∑ e ∈ S, f e : Fin 3).val = ((f a).val + (∑ e ∈ S, f e : Fin 3).val) % 3 := rfl
        rw [hv, ZMod.natCast_mod, Nat.cast_add]
      exact hadd
  have himg_eq : ∀ (side : Bool),
      let F : Finset E := if side then Ftrue else Ffalse
      ∀ z : V → ZMod 3,
        (∃ x : E → Fin 3, toZ3 (total side x) = z) ↔ z ∈ spanEdges n hn F := by
    intro side F z
    have hside_mem : ∀ e : E, (decide ((order e).val < t) = side) ↔ e ∈ F := by
      intro e
      cases side
      · simp [F, Ffalse]
      · simp [F, Ftrue]
    have hlin : ∀ (x : E → Fin 3),
        toZ3 (total side x) = ∑ e ∈ F, (colSgn n (uEnd n hn e) * ((x e).val : ZMod 3)) • incVec n hn e := by
      intro x
      ext v
      dsimp only [toZ3, Equiv.coe_fn_mk, total]
      rw [hcast_sum, Finset.mul_sum, Finset.sum_apply]
      rw [show (∑ e : E, colSgn n v * ((if decide ((order e).val < t) = side ∧ edgeHit n v e then x e else 0 : Fin 3).val : ZMod 3)) =
          ∑ e : E, if e ∈ F then colSgn n v * ((if edgeHit n v e then x e else 0 : Fin 3).val : ZMod 3) else 0 by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e ∈ F
        · have hsd : decide ((order e).val < t) = side := (hside_mem e).mpr he
          simp only [he, hsd, true_and, ↓reduceIte]
        · have hsd : ¬ (decide ((order e).val < t) = side) := fun h => he ((hside_mem e).mp h)
          simp only [he, hsd, false_and, ↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero]]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun e : E => e ∈ F) = F := by ext e; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, incVec, Pi.sub_apply, Pi.single_apply]
      by_cases hvu : v = uEnd n hn e
      · subst hvu
        have hne : uEnd n hn e ≠ wEnd n hn e := fun h => edgeEnds_ne n hn e (congrArg Fin.val h)
        have hhit : edgeHit n (uEnd n hn e) e := Or.inl rfl
        simp only [hhit, ↓reduceIte, hne, sub_zero, mul_one]
      · by_cases hvw : v = wEnd n hn e
        · subst hvw
          have hne : wEnd n hn e ≠ uEnd n hn e := fun h => edgeEnds_ne n hn e (congrArg Fin.val h).symm
          have hhit : edgeHit n (wEnd n hn e) e := Or.inr rfl
          simp only [hhit, ↓reduceIte, hne, zero_sub, mul_neg, mul_one, colSgn_edge_opp n hn e]
          ring
        · have hnot : ¬ edgeHit n v e := by
            intro h
            rcases h with h1 | h2
            · exact hvu (Fin.ext h1)
            · exact hvw (Fin.ext h2)
          simp only [hnot, ↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, hvu, hvw, sub_self]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hlin x]
      exact Submodule.sum_mem _ fun e he =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he)))
    · intro hz
      rw [spanEdges, Finset.coe_image, Finsupp.mem_span_image_iff_linearCombination] at hz
      obtain ⟨lcomb, hlcomb_supp, hlcomb_eq⟩ := hz
      let x : E → Fin 3 := fun e => ⟨(colSgn n (uEnd n hn e) * lcomb e).val, ZMod.val_lt _⟩
      refine ⟨x, ?_⟩
      rw [hlin x, ← hlcomb_eq, Finsupp.linearCombination_apply]
      have hsupp : lcomb.support ⊆ F := fun e he => Finset.mem_coe.mp (hlcomb_supp (Finset.mem_coe.mpr he))
      rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => by simp)]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      dsimp only [x]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, colSgn_mul_self, one_mul]
  have hbij : (((Finset.univ : Finset (E → Fin 3)).image (total true)) ∩
      ((Finset.univ : Finset (E → Fin 3)).image (total false))).card =
      Fintype.card ↥(spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun y hy => ⟨toZ3 y, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
      exact ⟨(himg_eq true (toZ3 y)).mp ⟨x1, by rw [hx1]⟩, (himg_eq false (toZ3 y)).mp ⟨x2, by rw [hx2]⟩⟩
    · intro _ _; exact Finset.mem_univ _
    · intro y1 _ y2 _ h
      exact toZ3.injective (congrArg Subtype.val h)
    · intro ⟨z, hz1, hz2⟩ _
      obtain ⟨x1, hx1⟩ := (himg_eq true z).mpr hz1
      obtain ⟨x2, hx2⟩ := (himg_eq false z).mpr hz2
      refine ⟨toZ3.symm z, ?_, by simp⟩
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨x1, by rw [← hx1, Equiv.symm_apply_apply]⟩, ⟨x2, by rw [← hx2, Equiv.symm_apply_apply]⟩⟩
  rw [hbij]
  convert card_submodule_eq_three_pow (spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse)

lemma lower_bound_cut (n : Nat) (hn : 1 ≤ n)
    (order : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))) ≃
      Fin (Fintype.card (Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))))) :
    let E := Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))
    let L := Fintype.card E
    ∃ t : Nat, t ≤ L ∧
      n - 1 ≤ Module.finrank (ZMod 3)
        ↥(spanEdges n hn (Finset.univ.filter (fun e => (order e).val < t)) ⊓
          spanEdges n hn (Finset.univ.filter (fun e => ¬ ((order e).val < t)))) := by
  intro E L
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
  have hn2 : 2 ≤ n := by omega
  let treeEdges : Finset E :=
    Finset.univ.filter (fun e =>
      match e with
      | Sum.inr _ => true
      | Sum.inl a => decide (a.1 = a.2 ∧ a.1.val < n - 1))
  let bagOf : Fin (4 * n * n) → Option (Fin (n + 1)) := fun v =>
    let s := decide (2 * n * n ≤ v.val)
    let rem := if s then v.val - 2 * n * n else v.val
    let i := rem / (2 * n)
    let p := rem % (2 * n)
    if hp : p < 2 * n - 1 then
      if hi : i < n - 1 then some ⟨i, by omega⟩
      else if s then some ⟨n, by omega⟩
      else some ⟨n - 1, by omega⟩
    else none
  have hbag_lbl : ∀ (s : Bool) (i p : Nat) (hi : i < n) (hp : p < 2 * n - 1)
      (v : Fin (4 * n * n)) (hv : v.val = lbl n s i p),
      bagOf v =
        if hi' : i < n - 1 then some ⟨i, by omega⟩
        else if s then some ⟨n, by omega⟩
        else some ⟨n - 1, by omega⟩ := by
    intro s i p hi hp v hv
    simp only [bagOf, hv, lbl]
    have hm1 : 2 * n * (i + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
    have hm2 : 2 * n * (i + 1) = 2 * n * i + 2 * n := by ring
    have hp2 : p < 2 * n := by omega
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hnot : ¬ (2 * n * n ≤ 2 * n * i + p) := by omega
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (2 * n * i + p) / (2 * n) = i := by
        rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hp2, Nat.zero_add]
      have hmod : (2 * n * i + p) % (2 * n) = p := by
        rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2]
      simp only [hdiv, hmod, hp, ↓reduceDIte]
    · simp only [↓reduceIte]
      have hge : 2 * n * n ≤ 2 * n * n + 2 * n * i + p := by omega
      have hsub : 2 * n * n + 2 * n * i + p - 2 * n * n = 2 * n * i + p := by omega
      simp only [hge, decide_true, ↓reduceIte, hsub]
      have hdiv : (2 * n * i + p) / (2 * n) = i := by
        rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hp2, Nat.zero_add]
      have hmod : (2 * n * i + p) % (2 * n) = p := by
        rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2]
      simp only [hdiv, hmod, hp, ↓reduceDIte]
  let repVtx : Fin (n + 1) → Fin (4 * n * n) := fun r =>
    if hr : r.val < n - 1 then
      ⟨lbl n false r.val 0, by
        have hm1 : 2 * n * (r.val + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
        have hm2 : 2 * n * (r.val + 1) = 2 * n * r.val + 2 * n := by ring
        have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
        dsimp only [lbl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega⟩
    else if r.val = n - 1 then
      ⟨lbl n false (n - 1) 0, by
        have hm1 : 2 * n * n = 2 * n * (n - 1) + 2 * n := by
          have hmul : 2 * n * (n - 1 + 1) = 2 * n * (n - 1) + 2 * n := by ring
          rwa [Nat.sub_add_cancel hn] at hmul
        have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
        dsimp only [lbl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega⟩
    else
      ⟨lbl n true (n - 1) 0, by
        have hm1 : 2 * n * n = 2 * n * (n - 1) + 2 * n := by
          have hmul : 2 * n * (n - 1 + 1) = 2 * n * (n - 1) + 2 * n := by ring
          rwa [Nat.sub_add_cancel hn] at hmul
        have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
        dsimp only [lbl]; simp only [↓reduceIte]; omega⟩
  have hbag_rep : ∀ r : Fin (n + 1), bagOf (repVtx r) = some r := by
    intro r
    by_cases hr1 : r.val < n - 1
    · simp only [repVtx, hr1, ↓reduceDIte]
      rw [hbag_lbl false r.val 0 (by omega) (by omega) _ rfl]
      simp only [hr1, ↓reduceDIte]
    · by_cases hr2 : r.val = n - 1
      · simp only [repVtx, hr2, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rw [hbag_lbl false (n - 1) 0 (by omega) (by omega) _ rfl]
        simp only [lt_irrefl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        congr 1; exact Fin.ext hr2.symm
      · simp only [repVtx, hr1, hr2, ↓reduceDIte, ↓reduceIte]
        rw [hbag_lbl true (n - 1) 0 (by omega) (by omega) _ rfl]
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        congr 1; exact Fin.ext (by have := r.isLt; dsimp only; omega)
  have htree_same_bag : ∀ e ∈ treeEdges, bagOf (uEnd n hn e) = bagOf (wEnd n hn e) := by
    intro e he
    simp only [treeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    cases e with
    | inl a =>
      simp only [decide_eq_true_eq] at he
      rcases he with ⟨heq, hlt⟩
      rw [hbag_lbl false a.1.val (2 * a.2.val) a.1.isLt (by have := a.2.isLt; omega) _ rfl,
          hbag_lbl true a.2.val (2 * a.1.val) a.2.isLt (by have := a.1.isLt; omega) _ rfl]
      rw [← heq]
      simp only [hlt, ↓reduceDIte]
    | inr u =>
      rcases u with ⟨s, i, p⟩
      rw [hbag_lbl s i.val p.val i.isLt (by have := p.isLt; omega) _ rfl,
          hbag_lbl s i.val (p.val + 1) i.isLt (by have := p.isLt; omega) _ rfl]
  have hann_const_on_bag : ∀ (f : Fin (4 * n * n) → ZMod 3),
      f ∈ annEdges n hn treeEdges →
      ∀ (s : Bool) (i p : Nat) (hi : i < n) (hp : p < 2 * n - 1) (hlt : lbl n s i p < 4 * n * n),
        ∀ r : Fin (n + 1), bagOf ⟨lbl n s i p, hlt⟩ = some r → f ⟨lbl n s i p, hlt⟩ = f (repVtx r) := by
    intro f hf
    have hpath : ∀ (s : Bool) (i : Fin n) (p : Nat) (hp : p < 2 * n - 1) (hlt : lbl n s i.val p < 4 * n * n)
        (hlt0 : lbl n s i.val 0 < 4 * n * n),
        f ⟨lbl n s i.val p, hlt⟩ = f ⟨lbl n s i.val 0, hlt0⟩ := by
      intro s i p
      induction p with
      | zero => intro _ _ _; rfl
      | succ p ih =>
        intro hp hlt hlt0
        have hp' : p < 2 * (n - 1) := by omega
        let e : E := Sum.inr (s, i, ⟨p, hp'⟩)
        have he_mem : e ∈ treeEdges := by simp [treeEdges, e]
        have hfe := hf e he_mem
        have hltp : lbl n s i.val p < 4 * n * n := (edgeEnds_lt n hn e).1
        have h1 : f ⟨lbl n s i.val (p + 1), hlt⟩ = f ⟨lbl n s i.val p, hltp⟩ := hfe.symm
        rw [h1, ih (by omega) hltp hlt0]
    intro s i p hi hp hlt r hbag
    rw [hbag_lbl s i p hi hp _ rfl] at hbag
    have hlt0 : lbl n s i 0 < 4 * n * n := by
      have hm1 : 2 * n * (i + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
      have hm2 : 2 * n * (i + 1) = 2 * n * i + 2 * n := by ring
      have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
      dsimp only [lbl]; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega
    rw [hpath s ⟨i, hi⟩ p hp hlt hlt0]
    split_ifs at hbag with hi' hs
    · have hr : r = ⟨i, by omega⟩ := Option.some.inj hbag.symm
      subst hr
      cases s
      · simp [repVtx, hi']
      · let ediag : E := Sum.inl (⟨i, hi⟩, ⟨i, hi⟩)
        have hdiag_mem : ediag ∈ treeEdges := by simp [treeEdges, ediag, hi']
        have hfdiag := hf ediag hdiag_mem
        have hl0 : lbl n false i 0 < 4 * n * n := by
          have hm1 : 2 * n * (i + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
          have hm2 : 2 * n * (i + 1) = 2 * n * i + 2 * n := by ring
          have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
          dsimp only [lbl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
        have h1 := hpath true ⟨i, hi⟩ (2 * i) (by omega) (edgeEnds_lt n hn ediag).2 hlt0
        have h2 := hpath false ⟨i, hi⟩ (2 * i) (by omega) (edgeEnds_lt n hn ediag).1 hl0
        have h3 : f ⟨lbl n true i 0, hlt0⟩ = f ⟨lbl n false i 0, hl0⟩ := by
          rw [← h1, ← h2]; exact hfdiag.symm
        rw [h3]; simp [repVtx, hi']
    · have hr : r = ⟨n, by omega⟩ := Option.some.inj hbag.symm
      subst hr
      have hi_eq : i = n - 1 := by omega
      subst hi_eq; subst hs
      simp [repVtx, show ¬ (n < n - 1) by omega, show ¬ (n = n - 1) by omega]
    · have hr : r = ⟨n - 1, by omega⟩ := Option.some.inj hbag.symm
      subst hr
      have hi_eq : i = n - 1 := by omega
      have hs_eq : s = false := by cases s <;> simp_all
      subst hi_eq; subst hs_eq
      simp [repVtx]
  let cliqueEdge : ∀ (a b : Fin (n + 1)), a.val < b.val → E := fun a b hab =>
    if hb1 : b.val < n - 1 then
      Sum.inl (⟨a.val, by omega⟩, ⟨b.val, by omega⟩)
    else if hb2 : b.val = n - 1 then
      Sum.inl (⟨n - 1, by omega⟩, ⟨a.val, by omega⟩)
    else if ha2 : a.val < n - 1 then
      Sum.inl (⟨a.val, by omega⟩, ⟨n - 1, by omega⟩)
    else
      Sum.inl (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hclique_bags : ∀ (a b : Fin (n + 1)) (hab : a.val < b.val),
      (bagOf (uEnd n hn (cliqueEdge a b hab)) = some a ∧ bagOf (wEnd n hn (cliqueEdge a b hab)) = some b) ∨
      (bagOf (uEnd n hn (cliqueEdge a b hab)) = some b ∧ bagOf (wEnd n hn (cliqueEdge a b hab)) = some a) := by
    intro a b hab
    dsimp only [cliqueEdge]
    split_ifs with hb1 hb2 ha2
    · left
      rw [hbag_lbl false a.val (2 * b.val) (by omega) (by omega) _ rfl,
          hbag_lbl true b.val (2 * a.val) (by omega) (by omega) _ rfl]
      simp only [show a.val < n - 1 by omega, hb1, ↓reduceDIte]
      exact ⟨trivial, trivial⟩
    · right
      rw [hbag_lbl false (n - 1) (2 * a.val) (by omega) (by omega) _ rfl,
          hbag_lbl true a.val (2 * (n - 1)) (by omega) (by omega) _ rfl]
      simp only [lt_irrefl, show a.val < n - 1 by omega, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by congr 1; exact Fin.ext (by dsimp only; omega), trivial⟩
    · left
      rw [hbag_lbl false a.val (2 * (n - 1)) (by omega) (by omega) _ rfl,
          hbag_lbl true (n - 1) (2 * a.val) (by omega) (by omega) _ rfl]
      simp only [ha2, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact ⟨trivial, by congr 1; exact Fin.ext (by have := b.isLt; dsimp only; omega)⟩
    · left
      rw [hbag_lbl false (n - 1) (2 * (n - 1)) (by omega) (by omega) _ rfl,
          hbag_lbl true (n - 1) (2 * (n - 1)) (by omega) (by omega) _ rfl]
      simp only [lt_irrefl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by congr 1; exact Fin.ext (by have := b.isLt; dsimp only; omega),
             by congr 1; exact Fin.ext (by have := b.isLt; dsimp only; omega)⟩
  let annK : Nat → Submodule (ZMod 3) (Fin (n + 1) → ZMod 3) := fun t =>
    { carrier := { c | ∀ (a b : Fin (n + 1)) (hab : a.val < b.val),
        (order (cliqueEdge a b hab)).val < t → c a = c b }
      zero_mem' := fun _ _ _ _ => rfl, add_mem' := fun hc hd a b hab ht => by simp only [Pi.add_apply, hc a b hab ht, hd a b hab ht]
      smul_mem' := fun s _ hc a b hab ht => by simp only [Pi.smul_apply, hc a b hab ht] }
  let annKComp : Nat → Submodule (ZMod 3) (Fin (n + 1) → ZMod 3) := fun t =>
    { carrier := { c | ∀ (a b : Fin (n + 1)) (hab : a.val < b.val),
        ¬ ((order (cliqueEdge a b hab)).val < t) → c a = c b }
      zero_mem' := fun _ _ _ _ => rfl, add_mem' := fun hc hd a b hab ht => by simp only [Pi.add_apply, hc a b hab ht, hd a b hab ht]
      smul_mem' := fun s _ hc a b hab ht => by simp only [Pi.smul_apply, hc a b hab ht] }
  let constSub : Submodule (ZMod 3) (Fin (n + 1) → ZMod 3) :=
    { carrier := { c | ∀ a b : Fin (n + 1), c a = c b }
      zero_mem' := fun _ _ => rfl, add_mem' := fun hc hd a b => by simp only [Pi.add_apply, hc a b, hd a b]
      smul_mem' := fun s _ hc a b => by simp only [Pi.smul_apply, hc a b] }
  have hconst_dim : Module.finrank (ZMod 3) constSub = 1 := by
    let eC : constSub ≃ₗ[ZMod 3] ZMod 3 :=
      { toFun := fun c => c.1 0
        invFun := fun s => ⟨fun _ => s, fun _ _ => rfl⟩
        left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun a => hc 0 a)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eC.finrank_eq, Module.finrank_self]
  have hconst_le_annK : ∀ t, constSub ≤ annK t := fun t c hc a b _ _ => hc a b
  have hconst_le_comp : ∀ t, constSub ≤ annKComp t := fun t c hc a b _ _ => hc a b
  have hannK_zero : Module.finrank (ZMod 3) (annK 0) = n + 1 := by
    have htop : annK 0 = ⊤ := by
      ext c; simp [annK]
    rw [htop, finrank_top]; simp
  have hannK_top : annK L = constSub := by
    ext c
    simp only [annK, constSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hc a b
      by_cases hab : a.val < b.val
      · exact hc a b hab (order (cliqueEdge a b hab)).isLt
      · by_cases hba : b.val < a.val
        · exact (hc b a hba (order (cliqueEdge b a hba)).isLt).symm
        · have heq : a = b := Fin.ext (by omega)
          rw [heq]
    · intro hc a b _ _; exact hc a b
  have hannK_top_dim : Module.finrank (ZMod 3) (annK L) = 1 := by rw [hannK_top]; exact hconst_dim
  have hannK_step : ∀ t, Module.finrank (ZMod 3) (annK t) ≤ Module.finrank (ZMod 3) (annK (t + 1)) + 1 := by
    intro t
    by_cases ht : t < L
    · let e0 : E := order.symm ⟨t, ht⟩
      by_cases hex : ∃ (a b : Fin (n + 1)) (hab : a.val < b.val), cliqueEdge a b hab = e0
      · obtain ⟨a0, b0, hab0, he0⟩ := hex
        let eval0 : annK t →ₗ[ZMod 3] ZMod 3 :=
          { toFun := fun c => c.1 a0 - c.1 b0
            map_add' := fun c1 c2 => by simp only [Submodule.coe_add, Pi.add_apply]; ring
            map_smul' := fun s c => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        have hker_le : (LinearMap.ker eval0).map (annK t).subtype ≤ annK (t + 1) := by
          rintro c ⟨⟨c', hc'⟩, hker, rfl⟩
          intro a b hab hlt
          by_cases hlt' : (order (cliqueEdge a b hab)).val < t
          · exact hc' a b hab hlt'
          · have heq_t : (order (cliqueEdge a b hab)).val = t := by omega
            have heq_e : cliqueEdge a b hab = e0 := by
              apply order.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext heq_t
            have hsame_ab : (a = a0 ∧ b = b0) ∨ (a = b0 ∧ b = a0) := by
              have h1 := hclique_bags a b hab
              have h2 := hclique_bags a0 b0 hab0
              rw [heq_e, ← he0] at h1
              rcases h1 with ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩ <;> rcases h2 with ⟨hu2, hw2⟩ | ⟨hu2, hw2⟩
              · left; exact ⟨Option.some.inj (hu1.symm.trans hu2), Option.some.inj (hw1.symm.trans hw2)⟩
              · right; exact ⟨Option.some.inj (hu1.symm.trans hu2), Option.some.inj (hw1.symm.trans hw2)⟩
              · right; exact ⟨Option.some.inj (hw1.symm.trans hw2), Option.some.inj (hu1.symm.trans hu2)⟩
              · left; exact ⟨Option.some.inj (hw1.symm.trans hw2), Option.some.inj (hu1.symm.trans hu2)⟩
            have hdiff0 : c' a0 - c' b0 = 0 := hker
            have heq0 : c' a0 = c' b0 := sub_eq_zero.mp hdiff0
            rcases hsame_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heq0
            · exact heq0.symm
        have hrn := LinearMap.finrank_range_add_finrank_ker eval0
        have hrng : Module.finrank (ZMod 3) (LinearMap.range eval0) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range eval0)
          rwa [Module.finrank_self] at this
        have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker eval0) ≤ Module.finrank (ZMod 3) (annK (t + 1)) := by
          rw [← Submodule.finrank_map_subtype_eq]
          exact Submodule.finrank_mono hker_le
        omega
      · have heq : annK t = annK (t + 1) := by
          ext c; constructor
          · intro hc a b hab hlt
            by_cases hlt' : (order (cliqueEdge a b hab)).val < t
            · exact hc a b hab hlt'
            · exfalso; apply hex
              refine ⟨a, b, hab, ?_⟩
              apply order.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext (by dsimp only; omega)
          · intro hc a b hab hlt; exact hc a b hab (by omega)
        rw [heq]; omega
    · have heq : annK t = annK (t + 1) := by
        ext c; constructor
        · intro hc a b hab _; exact hc a b hab (by have hltL : (order (cliqueEdge a b hab)).val < L := (order (cliqueEdge a b hab)).isLt; omega)
        · intro hc a b hab hlt; exact hc a b hab (by omega)
      rw [heq]; omega
  have hex_t0 : ∃ t0 : Nat, t0 ≤ L ∧ Module.finrank (ZMod 3) (annK t0) = 1 := ⟨L, le_refl L, hannK_top_dim⟩
  set t0 := Nat.find hex_t0
  have ht0_spec : t0 ≤ L ∧ Module.finrank (ZMod 3) (annK t0) = 1 := Nat.find_spec hex_t0
  have ht0_pos : 1 ≤ t0 := by
    by_contra h0
    have hz : t0 = 0 := by omega
    have h1 := ht0_spec.2
    rw [hz, hannK_zero] at h1
    omega
  let t := t0 - 1
  have ht_le : t ≤ L := by omega
  have ht_gt1 : 1 < Module.finrank (ZMod 3) (annK t) := by
    have hge1 : 1 ≤ Module.finrank (ZMod 3) (annK t) := by
      have h1 := Submodule.finrank_mono (hconst_le_annK t)
      omega
    have hne1 : Module.finrank (ZMod 3) (annK t) ≠ 1 := by
      intro heq1
      exact Nat.find_min hex_t0 (show t < t0 by omega) ⟨ht_le, heq1⟩
    omega
  have ht_eq2 : Module.finrank (ZMod 3) (annK t) = 2 := by
    have hst := hannK_step t
    have ht1 : t + 1 = t0 := by omega
    rw [ht1, ht0_spec.2] at hst
    omega
  have hcomp_eq : annKComp t = constSub := by
    apply le_antisymm _ (hconst_le_comp t)
    have hnonconst : ∃ c0 ∈ annK t, c0 ∉ constSub := by
      by_contra hno; push Not at hno
      have hle : annK t ≤ constSub := hno
      have hdim := Submodule.finrank_mono hle
      rw [ht_eq2, hconst_dim] at hdim
      omega
    obtain ⟨c0, hc0_mem, hc0_nc⟩ := hnonconst
    have hne_pair : ∃ a0 b0 : Fin (n + 1), c0 a0 ≠ c0 b0 := by
      by_contra hno; push Not at hno
      exact hc0_nc hno
    obtain ⟨a0, b0, hab0⟩ := hne_pair
    have hcomp_ne : ∀ g ∈ annKComp t, ∀ x y : Fin (n + 1), c0 x ≠ c0 y → g x = g y := by
      intro g hg x y hxy
      by_cases hlt : x.val < y.val
      · have hnot_t : ¬ ((order (cliqueEdge x y hlt)).val < t) := fun h => hxy (hc0_mem x y hlt h)
        exact hg x y hlt hnot_t
      · have hgt : y.val < x.val := by
          have hne : x.val ≠ y.val := fun h => hxy (by rw [Fin.ext h])
          omega
        have hnot_t : ¬ ((order (cliqueEdge y x hgt)).val < t) := fun h => hxy (hc0_mem y x hgt h).symm
        exact (hg y x hgt hnot_t).symm
    intro g hg x y
    have hga0b0 : g a0 = g b0 := hcomp_ne g hg a0 b0 hab0
    have hgx : g x = g a0 := by
      by_cases hxa : c0 x ≠ c0 a0
      · exact hcomp_ne g hg x a0 hxa
      · push Not at hxa
        rw [hga0b0]
        exact hcomp_ne g hg x b0 (by rw [hxa]; exact hab0)
    have hgy : g y = g a0 := by
      by_cases hya : c0 y ≠ c0 a0
      · exact hcomp_ne g hg y a0 hya
      · push Not at hya
        rw [hga0b0]
        exact hcomp_ne g hg y b0 (by rw [hya]; exact hab0)
    rw [hgx, hgy]
  have hsupK_dim : Module.finrank (ZMod 3) ↥(annK t ⊔ annKComp t) ≤ 2 := by
    rw [hcomp_eq, sup_eq_left.mpr (hconst_le_annK t), ht_eq2]
  set Ftrue : Finset E := Finset.univ.filter (fun e => (order e).val < t)
  set Ffalse : Finset E := Finset.univ.filter (fun e => ¬ ((order e).val < t))
  have hM_inf_T : (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse) ⊓ annEdges n hn treeEdges ≤
      (annEdges n hn Ftrue ⊓ annEdges n hn treeEdges) ⊔ (annEdges n hn Ffalse ⊓ annEdges n hn treeEdges) := by
    intro h hh
    rcases hh with ⟨hsup, hT⟩
    change h ∈ annEdges n hn Ftrue ⊔ annEdges n hn Ffalse at hsup
    rw [Submodule.mem_sup] at hsup
    rcases hsup with ⟨f1, hf1, f2, hf2, rfl⟩
    have hf1T : f1 ∈ annEdges n hn treeEdges := by
      intro e he
      by_cases hlt : (order e).val < t
      · exact hf1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩)
      · have h2 := hf2 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩)
        have hsum := hT e he
        simp only [Pi.add_apply] at hsum
        rw [h2] at hsum
        exact add_right_cancel hsum
    have hf2T : f2 ∈ annEdges n hn treeEdges := by
      intro e he
      have h1 := hf1T e he
      have hsum := hT e he
      simp only [Pi.add_apply] at hsum
      rw [h1] at hsum
      exact add_left_cancel hsum
    exact Submodule.mem_sup.mpr ⟨f1, ⟨hf1, hf1T⟩, f2, ⟨hf2, hf2T⟩, rfl⟩
  let Φemb : (Fin (n + 1) → ZMod 3) →ₗ[ZMod 3] (Fin (4 * n * n) → ZMod 3) :=
    { toFun := fun c v => match bagOf v with | some r => c r | none => 0
      map_add' := fun c1 c2 => by ext v; dsimp only [Pi.add_apply]; cases bagOf v <;> simp
      map_smul' := fun s c => by ext v; dsimp only [Pi.smul_apply, RingHom.id_apply]; cases bagOf v <;> simp }
  have hΦ_in_T : ∀ c, Φemb c ∈ annEdges n hn treeEdges := by
    intro c e he
    dsimp only [Φemb, LinearMap.coe_mk, AddHom.coe_mk]
    rw [htree_same_bag e he]
  let Qmap : (Fin (n + 1) → ZMod 3) →ₗ[ZMod 3] ((Fin (4 * n * n) → ZMod 3) ⧸ (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse)) :=
    (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse).mkQ.comp Φemb
  have hker_Q : LinearMap.ker Qmap ≤ annK t ⊔ annKComp t := by
    intro c hc
    have hmem : Φemb c ∈ (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse) ⊓ annEdges n hn treeEdges := by
      refine ⟨?_, hΦ_in_T c⟩
      rw [LinearMap.mem_ker] at hc
      exact (Submodule.Quotient.mk_eq_zero _).mp hc
    have hsplit := hM_inf_T hmem
    rw [Submodule.mem_sup] at hsplit
    rcases hsplit with ⟨f1, ⟨hf1A, hf1T⟩, f2, ⟨hf2B, hf2T⟩, hadd⟩
    let c1 : Fin (n + 1) → ZMod 3 := fun r => f1 (repVtx r)
    let c2 : Fin (n + 1) → ZMod 3 := fun r => f2 (repVtx r)
    have hce : c = c1 + c2 := by
      ext r
      have h1 := congrFun hadd (repVtx r)
      dsimp only [Φemb, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply] at h1
      rw [hbag_rep r] at h1
      exact h1.symm
    have hfun_bag : ∀ (f : Fin (4 * n * n) → ZMod 3), f ∈ annEdges n hn treeEdges →
        ∀ (a b : Fin (n + 1)) (hab : a.val < b.val),
          f (uEnd n hn (cliqueEdge a b hab)) = f (wEnd n hn (cliqueEdge a b hab)) →
          f (repVtx a) = f (repVtx b) := by
      intro f hf a b hab heq_e
      have hbags := hclique_bags a b hab
      have hpt : ∀ (v : Fin (4 * n * n)) (r : Fin (n + 1)), bagOf v = some r → f v = f (repVtx r) := by
        intro v r hbv
        let s := decide (2 * n * n ≤ v.val)
        let rem := if s then v.val - 2 * n * n else v.val
        let i := rem / (2 * n)
        let p := rem % (2 * n)
        have hrem_lt : rem < 2 * n * n := by
          have hv := v.isLt
          have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
          dsimp only [rem, s]
          by_cases hge : 2 * n * n ≤ v.val <;> simp [hge] <;> omega
        have hi : i < n := by
          dsimp only [i]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mpr (Nat.lt_of_lt_of_eq hrem_lt (by ring))
        have hp : p < 2 * n - 1 := by
          by_contra hge
          change (if hp : p < 2 * n - 1 then _ else none) = some r at hbv
          rw [dite_eq_right_iff.mpr (fun h => absurd h hge)] at hbv
          simp at hbv
        have hv_eq : lbl n s i p = v.val := by
          dsimp only [lbl, i, p, rem, s]
          have hdm := Nat.div_add_mod rem (2 * n)
          dsimp only [rem, s] at hdm
          by_cases hge : 2 * n * n ≤ v.val
          · simp only [hge, decide_true, ↓reduceIte] at hdm ⊢; omega
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdm ⊢; omega
        have hlt_l : lbl n s i p < 4 * n * n := by rw [hv_eq]; exact v.isLt
        have hv_fin : v = ⟨lbl n s i p, hlt_l⟩ := Fin.ext hv_eq.symm
        rw [hv_fin] at hbv ⊢
        exact hann_const_on_bag f hf s i p hi hp hlt_l r hbv
      rcases hbags with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · rw [← hpt _ _ hu, ← hpt _ _ hw]; exact heq_e
      · rw [← hpt _ _ hw, ← hpt _ _ hu]; exact heq_e.symm
    have hc1 : c1 ∈ annK t := fun a b hab hlt =>
      hfun_bag f1 hf1T a b hab (hf1A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hc2 : c2 ∈ annKComp t := fun a b hab hlt =>
      hfun_bag f2 hf2T a b hab (hf2B _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rw [hce]
    exact Submodule.add_mem_sup hc1 hc2
  have hquot_ge : n - 1 ≤ Module.finrank (ZMod 3) ((Fin (4 * n * n) → ZMod 3) ⧸ (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Qmap
    have hdom : Module.finrank (ZMod 3) (Fin (n + 1) → ZMod 3) = n + 1 := by simp
    rw [hdom] at hrn
    have hker_le : Module.finrank (ZMod 3) (LinearMap.ker Qmap) ≤ 2 :=
      le_trans (Submodule.finrank_mono hker_Q) hsupK_dim
    have hrng_le : Module.finrank (ZMod 3) (LinearMap.range Qmap) ≤
        Module.finrank (ZMod 3) ((Fin (4 * n * n) → ZMod 3) ⧸ (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse)) :=
      Submodule.finrank_le _
    omega
  have hinf_eq : Module.finrank (ZMod 3) ↥(spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse) =
      Module.finrank (ZMod 3) ((Fin (4 * n * n) → ZMod 3) ⧸ (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse)) := by
    have hsupW : spanEdges n hn Ftrue ⊔ spanEdges n hn Ffalse = spanEdges n hn Finset.univ := by
      unfold spanEdges
      rw [← Submodule.span_union, ← Finset.coe_union, ← Finset.image_union]
      have hU : Ftrue ∪ Ffalse = Finset.univ := by
        ext e
        simp only [Ftrue, Ffalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      rw [hU]
    have hinfA : annEdges n hn Ftrue ⊓ annEdges n hn Ffalse = annEdges n hn Finset.univ := by
      ext f
      simp only [Submodule.mem_inf, annEdges, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
      constructor
      · rintro ⟨h1, h2⟩ e
        by_cases hlt : (order e).val < t
        · exact h1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩)
        · exact h2 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩)
      · intro h; exact ⟨fun e _ => h e, fun e _ => h e⟩
    have hW := Submodule.finrank_sup_add_finrank_inf_eq (spanEdges n hn Ftrue) (spanEdges n hn Ffalse)
    have hA := Submodule.finrank_sup_add_finrank_inf_eq (annEdges n hn Ftrue) (annEdges n hn Ffalse)
    rw [hsupW] at hW
    rw [hinfA] at hA
    have hd1 := finrank_span_add_ann n hn Ftrue
    have hd2 := finrank_span_add_ann n hn Ffalse
    have hdU := finrank_span_add_ann n hn Finset.univ
    have hq := Submodule.finrank_quotient_add_finrank (annEdges n hn Ftrue ⊔ annEdges n hn Ffalse)
    have hVdim : Module.finrank (ZMod 3) (Fin (4 * n * n) → ZMod 3) = 4 * n * n := by simp
    rw [hVdim] at hq
    omega
  exact ⟨t, ht_le, by rw [hinf_eq]; exact hquot_ge⟩

def sweepKey (n : Nat) : Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1))) → Nat
  | Sum.inl a => 5 * (a.1.val * n + a.2.val) + 4
  | Sum.inr (false, i, p) => 5 * (i.val * n + (p.val / 2 + 1)) + p.val % 2
  | Sum.inr (true, j, p) => 5 * ((p.val / 2 + 1) * n + j.val) + 2 + p.val % 2

lemma sweepKey_injective (n : Nat) : Function.Injective (sweepKey n) := by
  intro e1 e2 heq
  cases e1 with
  | inl a1 =>
    cases e2 with
    | inl a2 =>
      dsimp only [sweepKey] at heq
      have h1 : a1.1.val * n + a1.2.val = a2.1.val * n + a2.2.val := by omega
      have ha1 := a1.2.isLt; have ha2 := a2.2.isLt
      have hq1 : (a1.1.val * n + a1.2.val) / n = a1.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha1, Nat.zero_add]
      have hq2 : (a2.1.val * n + a2.2.val) / n = a2.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha2, Nat.zero_add]
      have hr : a1.1.val = a2.1.val := by rw [← hq1, h1, hq2]
      have hc : a1.2.val = a2.2.val := by rw [hr] at h1; omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext hr) (Fin.ext hc))
    | inr u2 =>
      rcases u2 with ⟨s2, i2, p2⟩
      cases s2 <;> dsimp only [sweepKey] at heq <;> omega
  | inr u1 =>
    rcases u1 with ⟨s1, i1, p1⟩
    cases e2 with
    | inl a2 =>
      cases s1 <;> dsimp only [sweepKey] at heq <;> omega
    | inr u2 =>
      rcases u2 with ⟨s2, i2, p2⟩
      cases s1 <;> cases s2 <;> dsimp only [sweepKey] at heq
      · have hmod : p1.val % 2 = p2.val % 2 := by omega
        have h1 : i1.val * n + (p1.val / 2 + 1) = i2.val * n + (p2.val / 2 + 1) := by omega
        have hp1 : p1.val / 2 + 1 < n := by have := p1.isLt; omega
        have hp2 : p2.val / 2 + 1 < n := by have := p2.isLt; omega
        have hq1 : (i1.val * n + (p1.val / 2 + 1)) / n = i1.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp1, Nat.zero_add]
        have hq2 : (i2.val * n + (p2.val / 2 + 1)) / n = i2.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp2, Nat.zero_add]
        have hi : i1.val = i2.val := by rw [← hq1, h1, hq2]
        have hpdiv : p1.val / 2 = p2.val / 2 := by rw [hi] at h1; omega
        have hp : p1.val = p2.val := by omega
        exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (Fin.ext hi) (Fin.ext hp)))
      · omega
      · omega
      · have hmod : p1.val % 2 = p2.val % 2 := by omega
        have h1 : (p1.val / 2 + 1) * n + i1.val = (p2.val / 2 + 1) * n + i2.val := by omega
        have hi1 := i1.isLt; have hi2 := i2.isLt
        have hq1 : ((p1.val / 2 + 1) * n + i1.val) / n = p1.val / 2 + 1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi1, Nat.zero_add]
        have hq2 : ((p2.val / 2 + 1) * n + i2.val) / n = p2.val / 2 + 1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi2, Nat.zero_add]
        have hpdiv : p1.val / 2 = p2.val / 2 := by
          have : p1.val / 2 + 1 = p2.val / 2 + 1 := by rw [← hq1, h1, hq2]
          omega
        have hi : i1.val = i2.val := by rw [hpdiv] at h1; omega
        have hp : p1.val = p2.val := by omega
        exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (Fin.ext hi) (Fin.ext hp)))

lemma upper_bound_sweep (n : Nat) (hn : 1 ≤ n) :
    let E := Sum (Fin n × Fin n) (Bool × Fin n × Fin (2 * (n - 1)))
    let L := Fintype.card E
    ∃ order : E ≃ Fin L, ∀ t : Nat,
      Module.finrank (ZMod 3)
        ↥(spanEdges n hn (Finset.univ.filter (fun e => (order e).val < t)) ⊓
          spanEdges n hn (Finset.univ.filter (fun e => ¬ ((order e).val < t)))) ≤ n := by
  intro E L
  let rk : E → Fin L := fun e =>
    ⟨(Finset.univ.filter (fun e' : E => sweepKey n e' < sweepKey n e)).card, by
      have hss : Finset.univ.filter (fun e' : E => sweepKey n e' < sweepKey n e) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨e, Finset.mem_univ e, by simp⟩
      have hc := Finset.card_lt_card hss
      rwa [Finset.card_univ] at hc⟩
  have hrk_mono : ∀ e1 e2 : E, sweepKey n e1 < sweepKey n e2 → (rk e1).val < (rk e2).val := by
    intro e1 e2 hlt
    dsimp only [rk]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e1, Finset.mem_filter.mpr ⟨Finset.mem_univ e1, hlt⟩, by simp⟩
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      omega
  have hrk_inj : Function.Injective rk := by
    intro e1 e2 heq
    by_contra hne
    have hkne : sweepKey n e1 ≠ sweepKey n e2 := fun h => hne (sweepKey_injective n h)
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have := hrk_mono e1 e2 hlt; rw [heq] at this; omega
    · have := hrk_mono e2 e1 hgt; rw [heq] at this; omega
  let order : E ≃ Fin L :=
    Equiv.ofBijective rk ((Fintype.bijective_iff_injective_and_card rk).mpr ⟨hrk_inj, (Fintype.card_fin L).symm⟩)
  have hord_lt : ∀ e1 e2 : E, (order e1).val < (order e2).val ↔ sweepKey n e1 < sweepKey n e2 := by
    intro e1 e2
    change (rk e1).val < (rk e2).val ↔ _
    constructor
    · intro h
      by_contra hge
      have hle : sweepKey n e2 ≤ sweepKey n e1 := by omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · have := sweepKey_injective n heq; subst this; omega
      · have := hrk_mono e2 e1 hlt; omega
    · exact hrk_mono e1 e2
  refine ⟨order, fun t => ?_⟩
  set Ftrue : Finset E := Finset.univ.filter (fun e => (order e).val < t)
  set Ffalse : Finset E := Finset.univ.filter (fun e => ¬ ((order e).val < t))
  set Kbd : Finset (Fin (4 * n * n)) :=
    Finset.univ.filter (fun v => (∃ e ∈ Ftrue, edgeHit n v e) ∧ (∃ e ∈ Ffalse, edgeHit n v e))
  have hkbd_bound : Kbd.card ≤ n + 1 := by
    by_cases hneF : Ffalse.Nonempty
    · let Tcut : Nat := (Ffalse.image (sweepKey n)).min' (hneF.image _)
      have hT_mem : ∃ eT ∈ Ffalse, sweepKey n eT = Tcut := by
        have h1 : Tcut ∈ Ffalse.image (sweepKey n) := Finset.min'_mem _ _
        exact Finset.mem_image.mp h1
      obtain ⟨eT, heT_F, heT_eq⟩ := hT_mem
      have hkey_lt_T : ∀ e ∈ Ftrue, sweepKey n e < Tcut := by
        intro e he
        rw [← heT_eq, ← hord_lt]
        have h1 := (Finset.mem_filter.mp he).2
        have h2 := (Finset.mem_filter.mp heT_F).2
        omega
      have hkey_ge_T : ∀ e ∈ Ffalse, Tcut ≤ sweepKey n e := fun e he =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
      let rowLo : Nat → Nat → Nat := fun i p =>
        if p % 2 = 0 then 5 * (i * n + p / 2) + 1 else 5 * (i * n + p / 2) + 5
      let rowHi : Nat → Nat → Nat := fun i p =>
        if p % 2 = 0 then 5 * (i * n + p / 2) + 5 else 5 * (i * n + p / 2) + 6
      let colLo : Nat → Nat → Nat := fun j p =>
        if p % 2 = 0 then 5 * ((p / 2) * n + j) + 3 else 5 * ((p / 2 + 1) * n + j) + 2
      let colHi : Nat → Nat → Nat := fun j p =>
        if p % 2 = 0 then 5 * ((p / 2 + 1) * n + j) + 2 else 5 * ((p / 2 + 1) * n + j) + 3
      have hhit_row_iv : ∀ (i p : Nat) (hi : i < n) (hp : p < 2 * n) (hlt : lbl n false i p < 4 * n * n)
          (e : E), edgeHit n ⟨lbl n false i p, hlt⟩ e →
          rowLo i p ≤ sweepKey n e ∧ sweepKey n e ≤ rowHi i p := by
        intro i p hi hp hlt e hhit
        have hdec_lbl : ∀ (s' : Bool) (i' p' : Nat), i' < n → p' < 2 * n →
            lbl n false i p = lbl n s' i' p' → s' = false ∧ i' = i ∧ p' = p := by
          intro s' i' p' hi' hp' heq
          dsimp only [lbl] at heq
          have hm1 : 2 * n * (i + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
          have hm2 : 2 * n * (i + 1) = 2 * n * i + 2 * n := by ring
          cases s'
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at heq
            have hq1 : (2 * n * i + p) / (2 * n) = i := by
              rw [Nat.add_comm, Nat.mul_comm (2 * n) i, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]
            have hq2 : (2 * n * i' + p') / (2 * n) = i' := by
              rw [Nat.add_comm, Nat.mul_comm (2 * n) i', Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp', Nat.zero_add]
            have hi_eq : i' = i := by rw [← hq2, ← heq, hq1]
            exact ⟨rfl, hi_eq, by rw [hi_eq] at heq; omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at heq; omega
        cases e with
        | inl a =>
          rcases hhit with h1 | h2
          · obtain ⟨_, ha1, hp_eq⟩ := hdec_lbl false a.1.val (2 * a.2.val) a.1.isLt (by have := a.2.isLt; omega) h1
            dsimp only [sweepKey, rowLo, rowHi]
            have hpe : p % 2 = 0 := by omega
            have hpd : p / 2 = a.2.val := by omega
            simp only [hpe, ↓reduceIte, hpd, ha1]; omega
          · obtain ⟨hf, _, _⟩ := hdec_lbl true a.2.val (2 * a.1.val) a.2.isLt (by have := a.1.isLt; omega) h2
            exact Bool.noConfusion hf
        | inr u =>
          rcases u with ⟨s', i', p'⟩
          rcases hhit with h1 | h2
          · obtain ⟨hs', hi', hp'⟩ := hdec_lbl s' i'.val p'.val i'.isLt (by have := p'.isLt; omega) h1
            subst hs'
            dsimp only [sweepKey, rowLo, rowHi]
            rw [hi', hp']
            split_ifs with hpe <;> omega
          · obtain ⟨hs', hi', hp'⟩ := hdec_lbl s' i'.val (p'.val + 1) i'.isLt (by have := p'.isLt; omega) h2
            subst hs'
            dsimp only [sweepKey, rowLo, rowHi]
            rw [hi']
            split_ifs with hpe <;> omega
      have hhit_col_iv : ∀ (j p : Nat) (hj : j < n) (hp : p < 2 * n) (hlt : lbl n true j p < 4 * n * n)
          (e : E), edgeHit n ⟨lbl n true j p, hlt⟩ e →
          colLo j p ≤ sweepKey n e ∧ sweepKey n e ≤ colHi j p := by
        intro j p hj hp hlt e hhit
        have hdec_lbl : ∀ (s' : Bool) (i' p' : Nat), i' < n → p' < 2 * n →
            lbl n true j p = lbl n s' i' p' → s' = true ∧ i' = j ∧ p' = p := by
          intro s' i' p' hi' hp' heq
          dsimp only [lbl] at heq
          have hm1 : 2 * n * (i' + 1) ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
          have hm2 : 2 * n * (i' + 1) = 2 * n * i' + 2 * n := by ring
          cases s'
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at heq; omega
          · simp only [↓reduceIte] at heq
            have hsub : 2 * n * j + p = 2 * n * i' + p' := by omega
            have hq1 : (2 * n * j + p) / (2 * n) = j := by
              rw [Nat.add_comm, Nat.mul_comm (2 * n) j, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]
            have hq2 : (2 * n * i' + p') / (2 * n) = i' := by
              rw [Nat.add_comm, Nat.mul_comm (2 * n) i', Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp', Nat.zero_add]
            have hi_eq : i' = j := by rw [← hq2, ← hsub, hq1]
            exact ⟨rfl, hi_eq, by rw [hi_eq] at hsub; omega⟩
        cases e with
        | inl a =>
          rcases hhit with h1 | h2
          · obtain ⟨ht, _, _⟩ := hdec_lbl false a.1.val (2 * a.2.val) a.1.isLt (by have := a.2.isLt; omega) h1
            exact Bool.noConfusion ht
          · obtain ⟨_, ha2, hp_eq⟩ := hdec_lbl true a.2.val (2 * a.1.val) a.2.isLt (by have := a.1.isLt; omega) h2
            dsimp only [sweepKey, colLo, colHi]
            have hpe : p % 2 = 0 := by omega
            have hpd : p / 2 = a.1.val := by omega
            simp only [hpe, ↓reduceIte, hpd, ha2]
            have hmul : (a.1.val + 1) * n = a.1.val * n + n := by ring
            omega
        | inr u =>
          rcases u with ⟨s', j', p'⟩
          rcases hhit with h1 | h2
          · obtain ⟨hs', hj', hp'⟩ := hdec_lbl s' j'.val p'.val j'.isLt (by have := p'.isLt; omega) h1
            subst hs'
            dsimp only [sweepKey, colLo, colHi]
            rw [hj', hp']
            have hmul : (p / 2 + 1) * n = (p / 2) * n + n := by ring
            split_ifs with hpe <;> omega
          · obtain ⟨hs', hj', hp'⟩ := hdec_lbl s' j'.val (p'.val + 1) j'.isLt (by have := p'.isLt; omega) h2
            subst hs'
            dsimp only [sweepKey, colLo, colHi]
            rw [hj']
            split_ifs with hpe
            · have hdiv : p'.val / 2 + 1 = p / 2 := by omega
              have hmod : p'.val % 2 = 1 := by omega
              have hmul : (p / 2 + 1) * n = (p / 2) * n + n := by ring
              rw [hdiv, hmod]; omega
            · have hdiv : p'.val / 2 = p / 2 := by omega
              have hmod : p'.val % 2 = 0 := by omega
              rw [hdiv, hmod]; omega
      let Krow : Finset (Fin (4 * n * n)) := Kbd.filter (fun v => v.val < 2 * n * n)
      let Kcol : Fin n → Finset (Fin (4 * n * n)) := fun j =>
        Kbd.filter (fun v => 2 * n * n ≤ v.val ∧ (v.val - 2 * n * n) / (2 * n) = j.val)
      have hrow_card : Krow.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
        obtain ⟨hv1K, hv1lt⟩ := Finset.mem_filter.mp hv1
        obtain ⟨hv2K, hv2lt⟩ := Finset.mem_filter.mp hv2
        set i1 := v1.val / (2 * n); set p1 := v1.val % (2 * n)
        set i2 := v2.val / (2 * n); set p2 := v2.val % (2 * n)
        have hi1 : i1 < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mpr (Nat.lt_of_lt_of_eq hv1lt (by ring))
        have hi2 : i2 < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mpr (Nat.lt_of_lt_of_eq hv2lt (by ring))
        have hp1 : p1 < 2 * n := Nat.mod_lt _ (by omega)
        have hp2 : p2 < 2 * n := Nat.mod_lt _ (by omega)
        have hv1_eq : lbl n false i1 p1 = v1.val := by
          dsimp only [lbl, i1, p1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.div_add_mod _ _
        have hv2_eq : lbl n false i2 p2 = v2.val := by
          dsimp only [lbl, i2, p2]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact Nat.div_add_mod _ _
        have hlt1 : lbl n false i1 p1 < 4 * n * n := by rw [hv1_eq]; exact v1.isLt
        have hlt2 : lbl n false i2 p2 < 4 * n * n := by rw [hv2_eq]; exact v2.isLt
        have hv1_fin : v1 = ⟨lbl n false i1 p1, hlt1⟩ := Fin.ext hv1_eq.symm
        have hv2_fin : v2 = ⟨lbl n false i2 p2, hlt2⟩ := Fin.ext hv2_eq.symm
        rcases (Finset.mem_filter.mp hv1K).2 with ⟨⟨e1a, he1a, hh1a⟩, ⟨e1b, he1b, hh1b⟩⟩
        rcases (Finset.mem_filter.mp hv2K).2 with ⟨⟨e2a, he2a, hh2a⟩, ⟨e2b, he2b, hh2b⟩⟩
        have h1a := hhit_row_iv i1 p1 hi1 hp1 hlt1 e1a (by rwa [← hv1_fin])
        have h1b := hhit_row_iv i1 p1 hi1 hp1 hlt1 e1b (by rwa [← hv1_fin])
        have h2a := hhit_row_iv i2 p2 hi2 hp2 hlt2 e2a (by rwa [← hv2_fin])
        have h2b := hhit_row_iv i2 p2 hi2 hp2 hlt2 e2b (by rwa [← hv2_fin])
        have ht1a := hkey_lt_T e1a he1a; have ht1b := hkey_ge_T e1b he1b
        have ht2a := hkey_lt_T e2a he2a; have ht2b := hkey_ge_T e2b he2b
        have hlo1 : rowLo i1 p1 < Tcut := by omega
        have hhi1 : Tcut ≤ rowHi i1 p1 := by omega
        have hlo2 : rowLo i2 p2 < Tcut := by omega
        have hhi2 : Tcut ≤ rowHi i2 p2 := by omega
        dsimp only [rowLo, rowHi] at hlo1 hhi1 hlo2 hhi2
        have hidx_eq : i1 * n + p1 / 2 = i2 * n + p2 / 2 ∧ p1 % 2 = p2 % 2 := by
          split_ifs at hlo1 hhi1 hlo2 hhi2 <;> omega
        have hd1 : p1 / 2 < n := by omega
        have hd2 : p2 / 2 < n := by omega
        have hq1 : (i1 * n + p1 / 2) / n = i1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd1, Nat.zero_add]
        have hq2 : (i2 * n + p2 / 2) / n = i2 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd2, Nat.zero_add]
        have hieq : i1 = i2 := by rw [← hq1, hidx_eq.1, hq2]
        have hpeq : p1 = p2 := by rw [hieq] at hidx_eq; omega
        exact Fin.ext (by rw [← hv1_eq, ← hv2_eq, hieq, hpeq])
      have hcol_card : ∀ j : Fin n, (Kcol j).card ≤ 1 := by
        intro j
        refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
        obtain ⟨hv1K, hv1ge, hv1j⟩ := Finset.mem_filter.mp hv1
        obtain ⟨hv2K, hv2ge, hv2j⟩ := Finset.mem_filter.mp hv2
        set p1 := (v1.val - 2 * n * n) % (2 * n)
        set p2 := (v2.val - 2 * n * n) % (2 * n)
        have hp1 : p1 < 2 * n := Nat.mod_lt _ (by omega)
        have hp2 : p2 < 2 * n := Nat.mod_lt _ (by omega)
        have hv1_eq : lbl n true j.val p1 = v1.val := by
          dsimp only [lbl, p1]; simp only [↓reduceIte]
          have hdm := Nat.div_add_mod (v1.val - 2 * n * n) (2 * n)
          rw [hv1j] at hdm; omega
        have hv2_eq : lbl n true j.val p2 = v2.val := by
          dsimp only [lbl, p2]; simp only [↓reduceIte]
          have hdm := Nat.div_add_mod (v2.val - 2 * n * n) (2 * n)
          rw [hv2j] at hdm; omega
        have hlt1 : lbl n true j.val p1 < 4 * n * n := by rw [hv1_eq]; exact v1.isLt
        have hlt2 : lbl n true j.val p2 < 4 * n * n := by rw [hv2_eq]; exact v2.isLt
        have hv1_fin : v1 = ⟨lbl n true j.val p1, hlt1⟩ := Fin.ext hv1_eq.symm
        have hv2_fin : v2 = ⟨lbl n true j.val p2, hlt2⟩ := Fin.ext hv2_eq.symm
        rcases (Finset.mem_filter.mp hv1K).2 with ⟨⟨e1a, he1a, hh1a⟩, ⟨e1b, he1b, hh1b⟩⟩
        rcases (Finset.mem_filter.mp hv2K).2 with ⟨⟨e2a, he2a, hh2a⟩, ⟨e2b, he2b, hh2b⟩⟩
        have h1a := hhit_col_iv j.val p1 j.isLt hp1 hlt1 e1a (by rwa [← hv1_fin])
        have h1b := hhit_col_iv j.val p1 j.isLt hp1 hlt1 e1b (by rwa [← hv1_fin])
        have h2a := hhit_col_iv j.val p2 j.isLt hp2 hlt2 e2a (by rwa [← hv2_fin])
        have h2b := hhit_col_iv j.val p2 j.isLt hp2 hlt2 e2b (by rwa [← hv2_fin])
        have ht1a := hkey_lt_T e1a he1a; have ht1b := hkey_ge_T e1b he1b
        have ht2a := hkey_lt_T e2a he2a; have ht2b := hkey_ge_T e2b he2b
        have hlo1 : colLo j.val p1 < Tcut := by omega
        have hhi1 : Tcut ≤ colHi j.val p1 := by omega
        have hlo2 : colLo j.val p2 < Tcut := by omega
        have hhi2 : Tcut ≤ colHi j.val p2 := by omega
        dsimp only [colLo, colHi] at hlo1 hhi1 hlo2 hhi2
        have hpeq : p1 = p2 := by
          split_ifs at hlo1 hhi1 hlo2 hhi2 with h1e h2e
          · have hlt12 : p1 / 2 < p2 / 2 + 1 := by
              by_contra hge
              have hle : p2 / 2 + 1 ≤ p1 / 2 := by omega
              have hmul : (p2 / 2 + 1) * n ≤ (p1 / 2) * n := Nat.mul_le_mul_right n hle
              omega
            have hlt21 : p2 / 2 < p1 / 2 + 1 := by
              by_contra hge
              have hle : p1 / 2 + 1 ≤ p2 / 2 := by omega
              have hmul : (p1 / 2 + 1) * n ≤ (p2 / 2) * n := Nat.mul_le_mul_right n hle
              omega
            omega
          · exfalso
            by_cases hle : p1 / 2 ≤ p2 / 2
            · have hmul : (p1 / 2 + 1) * n ≤ (p2 / 2 + 1) * n := Nat.mul_le_mul_right n (by omega)
              omega
            · have hmul : (p2 / 2 + 1) * n ≤ (p1 / 2) * n := Nat.mul_le_mul_right n (by omega)
              omega
          · exfalso
            by_cases hle : p2 / 2 ≤ p1 / 2
            · have hmul : (p2 / 2 + 1) * n ≤ (p1 / 2 + 1) * n := Nat.mul_le_mul_right n (by omega)
              omega
            · have hmul : (p1 / 2 + 1) * n ≤ (p2 / 2) * n := Nat.mul_le_mul_right n (by omega)
              omega
          · have hmul_eq : (p1 / 2 + 1) * n = (p2 / 2 + 1) * n := by omega
            have hdiv_eq : p1 / 2 + 1 = p2 / 2 + 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul_eq
            omega
        exact Fin.ext (by rw [← hv1_eq, ← hv2_eq, hpeq])
      have hcov : Kbd ⊆ Krow ∪ Finset.univ.biUnion Kcol := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases hlt : v.val < 2 * n * n
        · left; exact Finset.mem_filter.mpr ⟨hv, hlt⟩
        · right
          have hsub_lt : v.val - 2 * n * n < 2 * n * n := by
            have := v.isLt
            have hm5 : 4 * n * n = 2 * n * n + 2 * n * n := by ring
            omega
          have hj_lt : (v.val - 2 * n * n) / (2 * n) < n :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mpr (Nat.lt_of_lt_of_eq hsub_lt (by ring))
          exact ⟨⟨(v.val - 2 * n * n) / (2 * n), hj_lt⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hv, by omega, rfl⟩⟩
      calc Kbd.card ≤ (Krow ∪ Finset.univ.biUnion Kcol).card := Finset.card_le_card hcov
        _ ≤ Krow.card + (Finset.univ.biUnion Kcol).card := Finset.card_union_le _ _
        _ ≤ Krow.card + ∑ j : Fin n, (Kcol j).card := Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ 1 + ∑ _j : Fin n, 1 := Nat.add_le_add hrow_card (Finset.sum_le_sum fun j _ => hcol_card j)
        _ = n + 1 := by simp; omega
    · have hemp : Kbd = ∅ := by
        ext v; simp only [Kbd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, e, he, _⟩
        exact hneF ⟨e, he⟩
      rw [hemp, Finset.card_empty]; omega
  have hzero_out : ∀ y ∈ spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse,
      ∀ v : Fin (4 * n * n), v ∉ Kbd → y v = 0 := by
    intro y ⟨hy1, hy2⟩ v hv
    have hvanish : ∀ (F : Finset E), y ∈ spanEdges n hn F → (∀ e ∈ F, ¬ edgeHit n v e) → y v = 0 := by
      intro F hyF hno
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hyF
      · intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨e, he, rfl⟩
        have hnh := hno e he
        have hne1 : v ≠ uEnd n hn e := fun h => hnh (Or.inl (congrArg Fin.val h))
        have hne2 : v ≠ wEnd n hn e := fun h => hnh (Or.inr (congrArg Fin.val h))
        simp [incVec, hne1, hne2]
      · rfl
      · intro z1 z2 _ _ h1 h2; simp [h1, h2]
      · intro c z _ h1; simp [h1]
    simp only [Kbd, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists] at hv
    by_cases h1 : ∃ e ∈ Ftrue, edgeHit n v e
    · exact hvanish Ffalse hy2 (hv h1)
    · push Not at h1
      exact hvanish Ftrue hy1 h1
  have hsum_zero : ∀ y ∈ spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse,
      ∑ v : Fin (4 * n * n), y v = 0 := by
    intro y ⟨hy1, _⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy1
    · intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨e, _, rfl⟩
      simp [incVec, Finset.sum_sub_distrib, Pi.single_apply]
    · simp
    · intro z1 z2 _ _ h1 h2; simp [Finset.sum_add_distrib, h1, h2]
    · intro c z _ h1; simp [← Finset.mul_sum, h1]
  by_cases hKne : Kbd.Nonempty
  · obtain ⟨v0, hv0⟩ := hKne
    let rest : Finset (Fin (4 * n * n)) := Kbd.erase v0
    let proj : ↥(spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse) →ₗ[ZMod 3] ({ v // v ∈ rest } → ZMod 3) :=
      { toFun := fun y v => y.1 v.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      apply Subtype.ext
      have hrest0 : ∀ v ∈ rest, y.1 v = 0 := fun v hv => congrFun hy ⟨v, hv⟩
      have hv0_0 : y.1 v0 = 0 := by
        have htot := hsum_zero y.1 y.2
        have hsub : ∑ v ∈ Kbd, y.1 v = 0 := by
          rw [← htot]
          exact Finset.sum_subset (Finset.subset_univ Kbd) fun v _ hv => hzero_out y.1 y.2 v hv
        rw [← Finset.add_sum_erase _ _ hv0] at hsub
        have h0 : ∑ v ∈ Kbd.erase v0, y.1 v = 0 := Finset.sum_eq_zero hrest0
        rwa [h0, add_zero] at hsub
      ext v
      by_cases hvK : v ∈ Kbd
      · by_cases hvv0 : v = v0
        · rw [hvv0]; exact hv0_0
        · exact hrest0 v (Finset.mem_erase.mpr ⟨hvv0, hvK⟩)
      · exact hzero_out y.1 y.2 v hvK
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    have hrest_dim : Module.finrank (ZMod 3) ({ v // v ∈ rest } → ZMod 3) = Kbd.card - 1 := by
      rw [Module.finrank_pi, Fintype.card_coe, Finset.card_erase_of_mem hv0]
    rw [hrest_dim] at hdim
    omega
  · have hbot : spanEdges n hn Ftrue ⊓ spanEdges n hn Ffalse = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      ext v
      exact hzero_out y hy v (fun hv => hKne ⟨v, hv⟩)
    rw [hbot, finrank_bot]
    exact Nat.zero_le n

end PEqualNP.Outside.L_lib_2078_aux

theorem PEqualNP.Outside.L_lib_2078 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let B := Fin n × Fin n
  let E := Sum B (Bool × Fin n × Fin (2*(n-1)))
  let V := Fin (4*n*n)
  let label := fun (s : Bool) (i p : Nat) => (if s then 2*n*n else 0) + 2*n*i + p
  let ends : E → Nat × Nat := Sum.elim
    (fun a : B => (label false a.1.val (2*a.2.val), label true a.2.val (2*a.1.val)))
    (fun u : Bool × Fin n × Fin (2*(n-1)) =>
      (label u.1 u.2.1.val u.2.2.val, label u.1 u.2.1.val (u.2.2.val+1)))
  let hit := fun (v : V) (e : E) => v.val = (ends e).1 ∨ v.val = (ends e).2
  let L := Fintype.card E
  let q := fun (order : E ≃ Fin L) (t : Nat) =>
    let total := fun (side : Bool) (x : E → Fin 3) (v : V) =>
      ∑ e : E, if decide ((order e).val < t) = side ∧ hit v e then x e else 0
    (((Finset.univ : Finset (E → Fin 3)).image (total true)) ∩
      ((Finset.univ : Finset (E → Fin 3)).image (total false))).card
  (∀ order : E ≃ Fin L, ∃ t : Nat, t ≤ L ∧ 3^(n-1) ≤ q order t) ∧
  ∃ order : E ≃ Fin L, ∀ t : Nat, q order t ≤ 3^n := by
  intro n hn B E V label ends hit L q
  classical
  have hq_eq : ∀ (order : E ≃ Fin L) (t : Nat),
      q order t =
        3 ^ Module.finrank (ZMod 3)
          ↥(PEqualNP.Outside.L_lib_2078_aux.spanEdges n hn (Finset.univ.filter (fun e => (order e).val < t)) ⊓
            PEqualNP.Outside.L_lib_2078_aux.spanEdges n hn (Finset.univ.filter (fun e => ¬ ((order e).val < t)))) := by
    intro order t
    have h1 := PEqualNP.Outside.L_lib_2078_aux.total_image_eq_span n hn order t
    rw [← h1]
    dsimp only [q]
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    have htot : ∀ (side : Bool) (x : E → Fin 3)
        (d1 : ∀ e : E, Decidable ((order e).val < t))
        (d2 : ∀ (v : V) (e : E), Decidable (@decide ((order e).val < t) (d1 e) = side ∧ hit v e))
        (d3 : ∀ e : E, Decidable ((order e).val < t))
        (d4 : ∀ (v : V) (e : E), Decidable (@decide ((order e).val < t) (d3 e) = side ∧ PEqualNP.Outside.L_lib_2078_aux.edgeHit n v e)),
        (fun v : V => ∑ e : E, @ite _ (@decide ((order e).val < t) (d1 e) = side ∧ hit v e) (d2 v e) (x e) 0) =
        (fun v : V => ∑ e : E, @ite _ (@decide ((order e).val < t) (d3 e) = side ∧ PEqualNP.Outside.L_lib_2078_aux.edgeHit n v e) (d4 v e) (x e) 0) := by
      intro side x d1 d2 d3 d4; funext v
      apply Finset.sum_congr rfl
      intro e _
      have hd : @decide ((order e).val < t) (d1 e) = @decide ((order e).val < t) (d3 e) :=
        decide_eq_decide.mpr Iff.rfl
      have hlbl : ∀ (s : Bool) (i p : Nat), label s i p = PEqualNP.Outside.L_lib_2078_aux.lbl n s i p :=
        fun s i p => by cases s <;> simp [label, PEqualNP.Outside.L_lib_2078_aux.lbl]
      have hh : hit v e ↔ PEqualNP.Outside.L_lib_2078_aux.edgeHit n v e := by
        cases e <;> simp [hit, ends, PEqualNP.Outside.L_lib_2078_aux.edgeHit, PEqualNP.Outside.L_lib_2078_aux.edgeEnds, hlbl]
      by_cases h : @decide ((order e).val < t) (d3 e) = side ∧ PEqualNP.Outside.L_lib_2078_aux.edgeHit n v e
      · rw [if_pos (by rwa [hd, hh]), if_pos h]
      · rw [if_neg (by rwa [hd, hh]), if_neg h]
    constructor
    · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
      exact ⟨⟨x1, (htot true x1 _ _ _ _).symm.trans hx1⟩, ⟨x2, (htot false x2 _ _ _ _).symm.trans hx2⟩⟩
    · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
      exact ⟨⟨x1, (htot true x1 _ _ _ _).trans hx1⟩, ⟨x2, (htot false x2 _ _ _ _).trans hx2⟩⟩
  constructor
  · intro order
    obtain ⟨t, ht_le, hdim⟩ := PEqualNP.Outside.L_lib_2078_aux.lower_bound_cut n hn order
    exact ⟨t, ht_le, by rw [hq_eq order t]; exact Nat.pow_le_pow_right (by omega) hdim⟩
  · obtain ⟨order, hord⟩ := PEqualNP.Outside.L_lib_2078_aux.upper_bound_sweep n hn
    exact ⟨order, fun t => by rw [hq_eq order t]; exact Nat.pow_le_pow_right (by omega) (hord t)⟩
