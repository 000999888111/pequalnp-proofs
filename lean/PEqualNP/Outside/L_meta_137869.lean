import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_137869_aux
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
private def IsMIS {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) ∧ (∀ u : Fin n, u ∉ I → ∃ v ∈ I, G.Adj u v)

private def Fits {n : ℕ} (G : SimpleGraph (Fin n)) (C : AndCountCircuit n) : Prop :=
  ∀ I : Finset (Fin n), IsMIS G I →
    C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true

private lemma exists_mis_supset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) :
    ∃ I : Finset (Fin n), S ⊆ I ∧ IsMIS G I := by
  classical
  have key : ∀ k : ℕ, ∀ S : Finset (Fin n), n - S.card ≤ k →
      (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) → ∃ I : Finset (Fin n), S ⊆ I ∧ IsMIS G I := by
    intro k
    induction k with
    | zero =>
      intro S hk hI
      refine ⟨S, Finset.Subset.rfl, hI, ?_⟩
      intro u hu
      have hcard : S.card < n := by
        have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ S, fun heq => hu (by rw [heq]; exact Finset.mem_univ u)⟩)
        simpa using hlt
      omega
    | succ k ih =>
      intro S hk hI
      by_cases hmax : ∀ u : Fin n, u ∉ S → ∃ v ∈ S, G.Adj u v
      · exact ⟨S, Finset.Subset.rfl, hI, hmax⟩
      · push_neg at hmax
        obtain ⟨u, huS, hno⟩ := hmax
        have hI' : ∀ v ∈ insert u S, ∀ w ∈ insert u S, ¬ G.Adj v w := by
          intro v hv w hw
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact fun h => G.ne_of_adj h rfl
            · exact hno w hwS
          · rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact fun hadj => hno v hvS ((G.adj_comm _ _).mpr hadj)
            · exact hI v hvS w hwS
        have hcard : (insert u S).card = S.card + 1 := Finset.card_insert_of_notMem huS
        obtain ⟨I, hsub, hmis⟩ := ih (insert u S) (by omega) hI'
        exact ⟨I, (Finset.subset_insert u S).trans hsub, hmis⟩
  exact key (n - S.card) S le_rfl hS

private lemma exists_mis_mem {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ I : Finset (Fin n), v ∈ I ∧ IsMIS G I := by
  have hS : ∀ a ∈ ({v} : Finset (Fin n)), ∀ b ∈ ({v} : Finset (Fin n)), ¬ G.Adj a b := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact fun h => G.ne_of_adj h rfl
  obtain ⟨I, hsub, hmis⟩ := exists_mis_supset G {v} hS
  exact ⟨I, hsub (Finset.mem_singleton_self v), hmis⟩

private lemma mis_apart {n : ℕ} {G : SimpleGraph (Fin n)} {I J : Finset (Fin n)}
    (hI : IsMIS G I) (hJ : IsMIS G J) (hne : I ≠ J) :
    ∃ v ∈ J, v ∉ I := by
  by_contra hsub
  push_neg at hsub
  apply hne
  apply Finset.Subset.antisymm
  · intro u hu
    by_contra huJ
    obtain ⟨v, hvJ, hadj⟩ := hJ.2 u huJ
    exact hI.1 u hu v (hsub v hvJ) hadj
  · exact hsub

private lemma sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v w : Fin k → Bool) (h : ∀ j, j < i → v j = w j) :
    sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [← h j hji]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [h j hji]; exact hv⟩

private lemma sideTrue_iff {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v : Fin k → Bool) :
    sideTrue U B F i v = true ↔ ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ v j = true) := by
  unfold sideTrue
  exact decide_eq_true_iff

private lemma sideTrue_mono {n k : ℕ} (U U' B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v w : Fin k → Bool) (hU : U ⊆ U') (h : ∀ j, j < i → v j = true → w j = true)
    (hs : sideTrue U B F i v = true) : sideTrue U' B F i w = true := by
  rw [sideTrue_iff] at hs ⊢
  rcases hs with ⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩
  · exact Or.inl ⟨x, hx, hU hxU⟩
  · exact Or.inr ⟨j, hj, hji, h j hji hv⟩

private lemma fuel_succ {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d : ℕ, ∀ i : Fin C.size, i.val < d →
      gateValFuel C U (d + 1) i = gateValFuel C U d i := by
  intro d
  induction d with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ d ih =>
    intro i hi
    show (sideTrue U (C.leftVars i) (C.leftGates i) i (gateValFuel C U (d + 1)) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (gateValFuel C U (d + 1))) =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (gateValFuel C U d) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (gateValFuel C U d))
    have hc : ∀ j : Fin C.size, j < i → gateValFuel C U (d + 1) j = gateValFuel C U d j := by
      intro j hji
      exact ih j (by have : j.val < i.val := hji; omega)
    rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hc,
      sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hc]

private lemma gateVal_rec {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) :=
  (fuel_succ C U C.size i i.isLt).symm

private lemma eval_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    C.eval U = true ↔ ((∃ v ∈ C.outVars, v ∈ U) ∨ ∃ j ∈ C.outGates, C.gateVal U j = true) := by
  unfold AndCountCircuit.eval
  exact decide_eq_true_iff

private lemma gateVal_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (i : Fin C.size) (h : C.gateVal U i = true) : C.gateVal U' i = true := by
  have key : ∀ d : ℕ, ∀ i : Fin C.size, gateValFuel C U d i = true → gateValFuel C U' d i = true := by
    intro d
    induction d with
    | zero => intro i hi; simp [gateValFuel] at hi
    | succ d ih =>
      intro i hi
      simp only [gateValFuel, Bool.and_eq_true] at hi ⊢
      exact ⟨sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) hi.1,
        sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) hi.2⟩
  exact key C.size i h

private lemma eval_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (h : C.eval U = true) : C.eval U' = true := by
  rw [eval_iff] at h ⊢
  rcases h with ⟨v, hv, hvU⟩ | ⟨j, hj, hg⟩
  · exact Or.inl ⟨v, hv, hU hvU⟩
  · exact Or.inr ⟨j, hj, gateVal_mono C hU j hg⟩

private def sv {n : ℕ} (C : AndCountCircuit n) (X : Finset (Fin n)) (i : Fin C.size) (s : Bool) : Bool :=
  sideTrue X (cond s (C.rightVars i) (C.leftVars i)) (cond s (C.rightGates i) (C.leftGates i)) i
    (C.gateVal X)

private def varsOf {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (s : Bool) : Finset (Fin n) :=
  cond s (C.rightVars i) (C.leftVars i)

private lemma gate_false_iff {n : ℕ} (C : AndCountCircuit n) (X : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal X i = false ↔ (sv C X i false = false ∨ sv C X i true = false) := by
  rw [gateVal_rec, Bool.and_eq_false_iff]
  rfl

private lemma sv_hit_mem {n : ℕ} (C : AndCountCircuit n) {X : Finset (Fin n)} {v : Fin n}
    (hvX : v ∈ X) (i : Fin C.size) (s : Bool) (hv : v ∈ varsOf C i s) :
    sv C X i s = true := by
  exact (sideTrue_iff _ _ _ _ _).mpr (Or.inl ⟨v, hv, hvX⟩)

private lemma sv_merge {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n)) (i : Fin C.size)
    (s : Bool) (hX : sv C X i s = false) (hY : sv C Y i s = false)
    (ih : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
      C.gateVal (X ∪ Y) j = false) : sv C (X ∪ Y) i s = false := by
  rw [← Bool.not_eq_true] at hX hY ⊢
  unfold sv at hX hY ⊢
  rw [sideTrue_iff] at hX hY ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact hX (Or.inl ⟨x, hx, h⟩)
    · exact hY (Or.inl ⟨x, hx, h⟩)
  · have h1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hX (Or.inr ⟨j, hj, hji, hh⟩)
    have h2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hY (Or.inr ⟨j, hj, hji, hh⟩)
    rw [ih j hji h1 h2] at hv
    exact Bool.noConfusion hv

private lemma merge_eval_gen {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n))
    (f : Fin C.size → Bool)
    (hfX : ∀ i : Fin C.size, C.gateVal X i = false → sv C X i (f i) = false)
    (hfY : ∀ i : Fin C.size, C.gateVal Y i = false → sv C Y i (f i) = false)
    (h1 : C.eval X = false) (h2 : C.eval Y = false) : C.eval (X ∪ Y) = false := by
  have hgate : ∀ m : ℕ, ∀ i : Fin C.size, i.val < m →
      C.gateVal X i = false → C.gateVal Y i = false → C.gateVal (X ∪ Y) i = false := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi hX hY
      have ih' : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
          C.gateVal (X ∪ Y) j = false := by
        intro j hji; exact ih j (by have : j.val < i.val := hji; omega)
      have hm := sv_merge C X Y i (f i) (hfX i hX) (hfY i hY) ih'
      rw [gate_false_iff]
      cases hfi : f i with
      | false => rw [hfi] at hm; exact Or.inl hm
      | true => rw [hfi] at hm; exact Or.inr hm
  rw [← Bool.not_eq_true, eval_iff] at h1 h2 ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact h1 (Or.inl ⟨x, hx, h⟩)
    · exact h2 (Or.inl ⟨x, hx, h⟩)
  · have g1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h1 (Or.inr ⟨j, hj, hh⟩)
    have g2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h2 (Or.inr ⟨j, hj, hh⟩)
    rw [hgate (j.val + 1) j (Nat.lt_succ_self _) g1 g2] at hv
    exact Bool.noConfusion hv

private lemma eval_union_mis_true {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) {I J : Finset (Fin n)} (hI : IsMIS G I) (hJ : IsMIS G J) (hne : I ≠ J) :
    C.eval (I ∪ J) = true := by
  obtain ⟨v, hvJ, hvI⟩ := mis_apart hI hJ hne
  exact eval_mono C (Finset.insert_subset (Finset.mem_union_right _ hvJ) Finset.subset_union_left)
    ((hfit I hI).2 v hvI)

private lemma outVars_empty {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) : C.outVars = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨I, hvI, hmis⟩ := exists_mis_mem G v
  have h1 : C.eval I = true := (eval_iff C I).mpr (Or.inl ⟨v, hv, hvI⟩)
  rw [(hfit I hmis).1] at h1
  exact Bool.noConfusion h1

private def singSet {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) : Finset (Fin n) :=
  Finset.univ.filter (fun v => C.gateVal {v} i = true)

private def stripCircuit {n : ℕ} (C : AndCountCircuit n) : AndCountCircuit n where
  size := C.size
  leftVars i := (C.leftVars i ∪ ((C.leftGates i).filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i
  leftGates := C.leftGates
  rightVars i := (C.rightVars i ∪ ((C.rightGates i).filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i
  rightGates := C.rightGates
  outVars := C.outVars ∪ C.outGates.biUnion (singSet C)
  outGates := C.outGates

private lemma strip_sing_false {n : ℕ} (C : AndCountCircuit n) (v : Fin n) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m → (stripCircuit C).gateVal {v} i = false := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rw [Bool.eq_false_iff]
    intro htrue
    rw [gateVal_rec (stripCircuit C) {v} i, Bool.and_eq_true] at htrue
    unfold sideTrue at htrue
    simp only [decide_eq_true_eq] at htrue
    have hLv : v ∈ (stripCircuit C).leftVars i := by
      rcases htrue.1 with ⟨w, hw, hwv⟩ | ⟨j, _, hji, hjv⟩
      · rwa [Finset.mem_singleton.mp hwv] at hw
      · rw [ih j (by have : j.val < i.val := hji; omega)] at hjv; exact Bool.noConfusion hjv
    have hRv : v ∈ (stripCircuit C).rightVars i := by
      rcases htrue.2 with ⟨w, hw, hwv⟩ | ⟨j, _, hji, hjv⟩
      · rwa [Finset.mem_singleton.mp hwv] at hw
      · rw [ih j (by have : j.val < i.val := hji; omega)] at hjv; exact Bool.noConfusion hjv
    simp only [stripCircuit, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, singSet, Finset.mem_univ, true_and] at hLv hRv
    have hCv : C.gateVal {v} i = true := by
      rw [gateVal_rec C {v} i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff]
      constructor
      · rcases hLv.1 with hv | ⟨j, ⟨hjF, hji⟩, hjv⟩
        · exact Or.inl ⟨v, hv, Finset.mem_singleton_self v⟩
        · exact Or.inr ⟨j, hjF, hji, hjv⟩
      · rcases hRv.1 with hv | ⟨j, ⟨hjF, hji⟩, hjv⟩
        · exact Or.inl ⟨v, hv, Finset.mem_singleton_self v⟩
        · exact Or.inr ⟨j, hjF, hji, hjv⟩
    exact hLv.2 hCv

private lemma strip_disjoint {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) :
    Disjoint ((stripCircuit C).leftVars i) ((stripCircuit C).rightVars i) := by
  rw [Finset.disjoint_left]
  intro v hL hR
  have hf := strip_sing_false C v C.size i i.isLt
  have ht : (stripCircuit C).gateVal {v} i = true := by
    rw [gateVal_rec (stripCircuit C) {v} i, Bool.and_eq_true]
    unfold sideTrue
    simp only [decide_eq_true_eq]
    exact ⟨Or.inl ⟨v, hL, Finset.mem_singleton_self v⟩, Or.inl ⟨v, hR, Finset.mem_singleton_self v⟩⟩
  rw [hf] at ht
  exact Bool.noConfusion ht

private lemma strip_gateVal_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      (C.gateVal U i = true ↔ (∃ v ∈ U, v ∈ singSet C i) ∨ (stripCircuit C).gateVal U i = true) := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    constructor
    · intro hC
      by_cases hsing : ∃ v ∈ U, v ∈ singSet C i
      · exact Or.inl hsing
      · right
        rw [gateVal_rec C U i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff] at hC
        rw [gateVal_rec (stripCircuit C) U i, Bool.and_eq_true]
        unfold sideTrue
        simp only [decide_eq_true_eq]
        have liftSide : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateVal U j = true) →
            ((∃ x ∈ (B ∪ (F.filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i, x ∈ U) ∨
              ∃ j ∈ F, j < i ∧ (stripCircuit C).gateVal U j = true) := by
          intro B F hs
          rcases hs with ⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjval⟩
          · left
            refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxB, fun hxs => hsing ⟨x, hxU, hxs⟩⟩, hxU⟩
          · rcases (ih j (by have : j.val < i.val := hji; omega)).mp hjval with ⟨x, hxU, hxs⟩ | hjstrip
            · left
              refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_filter.mpr ⟨hjF, hji⟩, hxs⟩), fun hx2 => hsing ⟨x, hxU, hx2⟩⟩, hxU⟩
            · exact Or.inr ⟨j, hjF, hji, hjstrip⟩
        exact ⟨liftSide (C.leftVars i) (C.leftGates i) hC.1,
          liftSide (C.rightVars i) (C.rightGates i) hC.2⟩
    · rintro (⟨v, hvU, hvs⟩ | hS)
      · simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvs
        exact gateVal_mono C (Finset.singleton_subset_iff.mpr hvU) i hvs
      · rw [gateVal_rec (stripCircuit C) U i, Bool.and_eq_true] at hS
        unfold sideTrue at hS
        simp only [decide_eq_true_eq] at hS
        rw [gateVal_rec C U i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff]
        have dropSide : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            ((∃ x ∈ (B ∪ (F.filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i, x ∈ U) ∨
              ∃ j ∈ F, j < i ∧ (stripCircuit C).gateVal U j = true) →
            ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateVal U j = true) := by
          intro B F hs
          rcases hs with ⟨x, hx, hxU⟩ | ⟨j, hjF, hji, hjstrip⟩
          · have hx1 := (Finset.mem_sdiff.mp hx).1
            rcases Finset.mem_union.mp hx1 with hxB | hxb
            · exact Or.inl ⟨x, hxB, hxU⟩
            · obtain ⟨j, hjf, hxs⟩ := Finset.mem_biUnion.mp hxb
              obtain ⟨hjF, hji⟩ := Finset.mem_filter.mp hjf
              simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
              exact Or.inr ⟨j, hjF, hji, gateVal_mono C (Finset.singleton_subset_iff.mpr hxU) j hxs⟩
          · exact Or.inr ⟨j, hjF, hji, (ih j (by have : j.val < i.val := hji; omega)).mpr (Or.inr hjstrip)⟩
        exact ⟨dropSide (C.leftVars i) (C.leftGates i) hS.1,
          dropSide (C.rightVars i) (C.rightGates i) hS.2⟩

private lemma strip_eval {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    (stripCircuit C).eval U = C.eval U := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_iff, eval_iff]
  constructor
  · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hjval⟩)
    · rcases Finset.mem_union.mp hv with hv0 | hvb
      · exact Or.inl ⟨v, hv0, hvU⟩
      · obtain ⟨j, hjO, hvs⟩ := Finset.mem_biUnion.mp hvb
        simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvs
        exact Or.inr ⟨j, hjO, gateVal_mono C (Finset.singleton_subset_iff.mpr hvU) j hvs⟩
    · exact Or.inr ⟨j, hj, (strip_gateVal_iff C U C.size j j.isLt).mpr (Or.inr hjval)⟩
  · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hjval⟩)
    · exact Or.inl ⟨v, Finset.mem_union_left _ hv, hvU⟩
    · rcases (strip_gateVal_iff C U C.size j j.isLt).mp hjval with ⟨v, hvU, hvs⟩ | hjs
      · exact Or.inl ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hvs⟩), hvU⟩
      · exact Or.inr ⟨j, hj, hjs⟩

private lemma strip_fits {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n} (h : Fits G C) :
    Fits G (stripCircuit C) := by
  intro I hI
  rw [strip_eval C I]
  refine ⟨(h I hI).1, fun u hu => ?_⟩
  rw [strip_eval C (insert u I)]
  exact (h I hI).2 u hu

private lemma mis_code_bound {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) (S : Finset (Finset (Fin n))) (hS : ∀ I ∈ S, IsMIS G I)
    (F : Finset (Fin C.size)) (fixed : Fin C.size → Bool)
    (hfix : ∀ I ∈ S, ∀ i ∈ F, C.gateVal I i = false → sv C I i (fixed i) = false) :
    S.card ≤ 2 ^ (Finset.univ \ F).card := by
  classical
  let codeFn : {I // I ∈ S} → ({i : Fin C.size // i ∈ Finset.univ \ F} → Bool) :=
    fun I i => sv C I.1 i.1 false
  have hinj : Function.Injective codeFn := by
    intro ⟨I, hI⟩ ⟨J, hJ⟩ heq
    apply Subtype.ext
    by_contra hne
    let f : Fin C.size → Bool := fun i => if i ∈ F then fixed i else sv C I i false
    have hfI : ∀ i : Fin C.size, C.gateVal I i = false → sv C I i (f i) = false := by
      intro i hi
      by_cases hiF : i ∈ F
      · simp only [f, ite_eq_left hiF]
        exact hfix I hI i hiF hi
      · simp only [f, ite_eq_right hiF]
        cases hb : sv C I i false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hi
          rcases hi with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have hfJ : ∀ i : Fin C.size, C.gateVal J i = false → sv C J i (f i) = false := by
      intro i hi
      by_cases hiF : i ∈ F
      · simp only [f, ite_eq_left hiF]
        exact hfix J hJ i hiF hi
      · simp only [f, ite_eq_right hiF]
        have hiNF : i ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiF⟩
        have hEq := congrFun heq ⟨i, hiNF⟩
        change sv C I i false = sv C J i false at hEq
        rw [hEq]
        cases hb : sv C J i false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hi
          rcases hi with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have h0 := merge_eval_gen C I J f hfI hfJ (hfit I (hS I hI)).1 (hfit J (hS J hJ)).1
    have h1 := eval_union_mis_true hfit (hS I hI) (hS J hJ) hne
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hcard := Fintype.card_le_of_injective codeFn hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hcard
  exact hcard

private lemma hit_side_fix {n : ℕ} (C : AndCountCircuit n) {v : Fin n} {I : Finset (Fin n)}
    (hvI : v ∈ I) (i : Fin C.size) (s : Bool) (hv : v ∈ varsOf C i s)
    (hg : C.gateVal I i = false) : sv C I i (!s) = false := by
  have hhit : sv C I i s = true := sv_hit_mem C hvI i s hv
  rw [gate_false_iff] at hg
  cases s with
  | false =>
    rcases hg with h0 | h1
    · rw [hhit] at h0; exact Bool.noConfusion h0
    · exact h1
  | true =>
    rcases hg with h0 | h1
    · exact h0
    · rw [hhit] at h1; exact Bool.noConfusion h1

private def usedGates {n : ℕ} (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter (fun i : Fin C.size => v ∈ C.leftVars i ∨ v ∈ C.rightVars i)

private lemma vertex_mis_bound {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) (v : Fin n) (S : Finset (Finset (Fin n)))
    (hS : ∀ I ∈ S, IsMIS G I ∧ v ∈ I) :
    S.card ≤ 2 ^ (C.size - (usedGates C v).card) := by
  classical
  let F := usedGates C v
  let fixed : Fin C.size → Bool := fun i => if v ∈ C.leftVars i then true else false
  have hfix : ∀ I ∈ S, ∀ i ∈ F, C.gateVal I i = false → sv C I i (fixed i) = false := by
    intro I hI i hiF hg
    have hvI := (hS I hI).2
    have hmem : v ∈ C.leftVars i ∨ v ∈ C.rightVars i := (Finset.mem_filter.mp hiF).2
    by_cases hL : v ∈ C.leftVars i
    · simp only [fixed, ite_eq_left hL]
      exact hit_side_fix C hvI i false hL hg
    · simp only [fixed, ite_eq_right hL]
      have hR : v ∈ C.rightVars i := hmem.resolve_left hL
      exact hit_side_fix C hvI i true hR hg
  have hb := mis_code_bound hfit S (fun I hI => (hS I hI).1) F fixed hfix
  have hcard : (Finset.univ \ F).card = C.size - F.card := by
    rw [Finset.card_sdiff]; simp
  rw [hcard] at hb
  exact hb

private lemma eval_insert_unused {n : ℕ} (C : AndCountCircuit n) (v : Fin n)
    (hov : v ∉ C.outVars) (hg : usedGates C v = ∅) (U : Finset (Fin n)) :
    C.eval (insert v U) = C.eval U := by
  have hno : ∀ i : Fin C.size, v ∉ C.leftVars i ∧ v ∉ C.rightVars i := by
    intro i
    have hi : i ∉ usedGates C v := by rw [hg]; simp
    simp only [usedGates, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact hi
  have hgate : ∀ d : ℕ, ∀ i : Fin C.size,
      gateValFuel C (insert v U) d i = gateValFuel C U d i := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro i
      simp only [gateValFuel]
      have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)), v ∉ B →
          sideTrue (insert v U) B F i (gateValFuel C (insert v U) d) =
          sideTrue U B F i (gateValFuel C U d) := by
        intro B F hvB
        unfold sideTrue
        refine decide_eq_decide.mpr ?_
        constructor
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · rcases Finset.mem_insert.mp hxU with rfl | hxU'
            · exact absurd hxB hvB
            · exact Or.inl ⟨x, hxB, hxU'⟩
          · rw [ih j] at hjv; exact Or.inr ⟨j, hjF, hji, hjv⟩
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · exact Or.inl ⟨x, hxB, Finset.mem_insert_of_mem hxU⟩
          · rw [← ih j] at hjv; exact Or.inr ⟨j, hjF, hji, hjv⟩
      rw [hside _ _ (hno i).1, hside _ _ (hno i).2]
  apply Bool.eq_iff_iff.mpr
  rw [eval_iff, eval_iff]
  constructor
  · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
    · rcases Finset.mem_insert.mp hxU with rfl | hxU'
      · exact absurd hxO hov
      · exact Or.inl ⟨x, hxO, hxU'⟩
    · exact Or.inr ⟨j, hjO, by unfold gateVal at hjv ⊢; rwa [hgate] at hjv⟩
  · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
    · exact Or.inl ⟨x, hxO, Finset.mem_insert_of_mem hxU⟩
    · exact Or.inr ⟨j, hjO, by unfold gateVal at hjv ⊢; rwa [hgate]⟩

private lemma usedGates_nonempty_of_not_isolated {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : AndCountCircuit n} (hfit : Fits G C) (v : Fin n)
    (hni : ∃ I : Finset (Fin n), IsMIS G I ∧ v ∉ I) :
    1 ≤ (usedGates C v).card := by
  by_contra h0
  have hemp : usedGates C v = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨I, hI, hvI⟩ := hni
  have hov : v ∉ C.outVars := by rw [outVars_empty hfit]; simp
  have heq := eval_insert_unused C v hov hemp I
  rw [(hfit I hI).1, (hfit I hI).2 v hvI] at heq
  exact Bool.noConfusion heq

private lemma unique_read_trigger {n : ℕ} (C : AndCountCircuit n) (v : Fin n)
    (g : Fin C.size) (s : Bool) (hov : v ∉ C.outVars)
    (honly : ∀ i : Fin C.size, ∀ t : Bool, v ∈ varsOf C i t → i = g ∧ t = s)
    (I : Finset (Fin n)) (h0 : C.eval I = false) (h1 : C.eval (insert v I) = true) :
    sv C I g s = false ∧ sv C I g (!s) = true := by
  have hsame : ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      (sv C I g s = true ∨ sv C I g (!s) = false) →
      C.gateVal (insert v I) i = C.gateVal I i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi hcond
      have hside_eq : ∀ t : Bool, (i ≠ g ∨ t ≠ s) →
          sv C (insert v I) i t = sv C I i t := by
        intro t hne
        have hvnt : v ∉ varsOf C i t := by
          intro hmem
          have ⟨h1, h2⟩ := honly i t hmem
          rcases hne with h | h
          · exact h h1
          · exact h h2
        unfold sv
        refine decide_eq_decide.mpr ?_
        constructor
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · rcases Finset.mem_insert.mp hxU with rfl | hxU'
            · exact absurd hxB hvnt
            · exact Or.inl ⟨x, hxB, hxU'⟩
          · rw [ih j (by have : j.val < i.val := hji; omega) hcond] at hjv
            exact Or.inr ⟨j, hjF, hji, hjv⟩
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · exact Or.inl ⟨x, hxB, Finset.mem_insert_of_mem hxU⟩
          · rw [← ih j (by have : j.val < i.val := hji; omega) hcond] at hjv
            exact Or.inr ⟨j, hjF, hji, hjv⟩
      by_cases hig : i = g
      · subst i
        rw [gateVal_rec C (insert v I) g, gateVal_rec C I g]
        change (sv C (insert v I) g false && sv C (insert v I) g true) =
               (sv C I g false && sv C I g true)
        have hother : sv C (insert v I) g (!s) = sv C I g (!s) :=
          hside_eq (!s) (Or.inr (by cases s <;> decide))
        cases s with
        | false =>
          change sv C (insert v I) g true = sv C I g true at hother
          rw [hother]
          rcases hcond with hst | hsf
          · have hst' : sv C (insert v I) g false = true :=
              sideTrue_mono I (insert v I) _ _ g _ _ (Finset.subset_insert v I)
                (fun j _ => gateVal_mono C (Finset.subset_insert v I) j) hst
            rw [hst, hst']
          · change sv C I g true = false at hsf
            rw [hsf]; simp
        | true =>
          change sv C (insert v I) g false = sv C I g false at hother
          rw [hother]
          rcases hcond with hst | hsf
          · have hst' : sv C (insert v I) g true = true :=
              sideTrue_mono I (insert v I) _ _ g _ _ (Finset.subset_insert v I)
                (fun j _ => gateVal_mono C (Finset.subset_insert v I) j) hst
            rw [hst, hst']
          · change sv C I g false = false at hsf
            rw [hsf]; simp
      · rw [gateVal_rec C (insert v I) i, gateVal_rec C I i]
        change (sv C (insert v I) i false && sv C (insert v I) i true) =
               (sv C I i false && sv C I i true)
        rw [hside_eq false (Or.inl hig), hside_eq true (Or.inl hig)]
  by_contra hbad
  have hcond : sv C I g s = true ∨ sv C I g (!s) = false := by
    cases h1s : sv C I g s <;> cases h2s : sv C I g (!s)
    · exact Or.inr rfl
    · exact absurd ⟨h1s, h2s⟩ hbad
    · exact Or.inl rfl
    · exact Or.inl rfl
  have heq : C.eval (insert v I) = C.eval I := by
    apply Bool.eq_iff_iff.mpr
    rw [eval_iff, eval_iff]
    constructor
    · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
      · rcases Finset.mem_insert.mp hxU with rfl | hxU'
        · exact absurd hxO hov
        · exact Or.inl ⟨x, hxO, hxU'⟩
      · rw [hsame C.size j j.isLt hcond] at hjv
        exact Or.inr ⟨j, hjO, hjv⟩
    · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
      · exact Or.inl ⟨x, hxO, Finset.mem_insert_of_mem hxU⟩
      · rw [← hsame C.size j j.isLt hcond] at hjv
        exact Or.inr ⟨j, hjO, hjv⟩
  rw [h0, h1] at heq
  exact Bool.noConfusion heq

private lemma two_deg3_kill {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) (a b : Fin n) (hab : G.Adj a b)
    (I0 : Finset (Fin n)) (hI0 : IsMIS G I0) (ha0 : a ∉ I0) (hb0 : b ∉ I0)
    (Sa Sb : Finset (Finset (Fin n)))
    (hSa : ∀ I ∈ Sa, IsMIS G I ∧ a ∈ I) (hSb : ∀ I ∈ Sb, IsMIS G I ∧ b ∈ I)
    (hca : 3 ≤ Sa.card) (hcb : 3 ≤ Sb.card) : 4 ≤ C.size := by
  classical
  by_contra hlt
  have hsle : C.size ≤ 3 := by omega
  let D := stripCircuit C
  have hDfit : Fits G D := strip_fits hfit
  have hDsz : D.size ≤ 3 := hsle
  have hDsz_pos_a := usedGates_nonempty_of_not_isolated hDfit a ⟨I0, hI0, ha0⟩
  have hDsz_pos_b := usedGates_nonempty_of_not_isolated hDfit b ⟨I0, hI0, hb0⟩
  have hba := vertex_mis_bound hDfit a Sa hSa
  have hbb := vertex_mis_bound hDfit b Sb hSb
  have hua_le : (usedGates D a).card ≤ 1 := by
    by_contra hge
    have : D.size - (usedGates D a).card ≤ 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  have hub_le : (usedGates D b).card ≤ 1 := by
    by_contra hge
    have : D.size - (usedGates D b).card ≤ 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  have hua1 : (usedGates D a).card = 1 := by omega
  have hub1 : (usedGates D b).card = 1 := by omega
  obtain ⟨ga, hga_eq⟩ := Finset.card_eq_one.mp hua1
  obtain ⟨gb, hgb_eq⟩ := Finset.card_eq_one.mp hub1
  have hga_mem : a ∈ D.leftVars ga ∨ a ∈ D.rightVars ga := by
    have : ga ∈ usedGates D a := by rw [hga_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hgb_mem : b ∈ D.leftVars gb ∨ b ∈ D.rightVars gb := by
    have : gb ∈ usedGates D b := by rw [hgb_eq]; simp
    exact (Finset.mem_filter.mp this).2
  obtain ⟨sa, hsa⟩ : ∃ s : Bool, a ∈ varsOf D ga s := by
    rcases hga_mem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨sb, hsb⟩ : ∃ s : Bool, b ∈ varsOf D gb s := by
    rcases hgb_mem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have honly_a : ∀ i : Fin D.size, ∀ t : Bool, a ∈ varsOf D i t → i = ga ∧ t = sa := by
    intro i t ht
    have hi : i ∈ usedGates D a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    rw [hga_eq, Finset.mem_singleton] at hi
    subst i
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hdisj := strip_disjoint C ga
    cases sa <;> cases t
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hsa ht
    · exact Finset.disjoint_left.mp hdisj ht hsa
    · exact hne rfl
  have honly_b : ∀ i : Fin D.size, ∀ t : Bool, b ∈ varsOf D i t → i = gb ∧ t = sb := by
    intro i t ht
    have hi : i ∈ usedGates D b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    rw [hgb_eq, Finset.mem_singleton] at hi
    subst i
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hdisj := strip_disjoint C gb
    cases sb <;> cases t
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hsb ht
    · exact Finset.disjoint_left.mp hdisj ht hsb
    · exact hne rfl
  have hov_a : a ∉ D.outVars := by rw [outVars_empty hDfit]; simp
  have hov_b : b ∉ D.outVars := by rw [outVars_empty hDfit]; simp
  by_cases hgab : ga = gb
  · subst gb
    by_cases hsab : sa = sb
    · subst sb
      have hdisjS : Disjoint Sa Sb := by
        rw [Finset.disjoint_left]
        intro I hIa hIb
        exact (hSa I hIa).1.1 a (hSa I hIa).2 b (hSb I hIb).2 hab
      have hUcard : 6 ≤ (Sa ∪ Sb).card := by
        rw [Finset.card_union_of_disjoint hdisjS]; omega
      have hUbound := mis_code_bound hDfit (Sa ∪ Sb)
        (fun I hI => by rcases Finset.mem_union.mp hI with h | h; exact (hSa I h).1; exact (hSb I h).1)
        {ga} (fun _ => !sa) (by
          intro I hI i hi hg
          rw [Finset.mem_singleton.mp hi] at hg ⊢
          rcases Finset.mem_union.mp hI with hIa | hIb
          · exact hit_side_fix D (hSa I hIa).2 ga sa hsa hg
          · exact hit_side_fix D (hSb I hIb).2 ga sa hsb hg)
      have hrem : (Finset.univ \ ({ga} : Finset (Fin D.size))).card ≤ 2 := by
        rw [Finset.card_sdiff]; simp; omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hrem
      omega
    · have ht1 := unique_read_trigger D a ga sa hov_a honly_a I0 (hDfit I0 hI0).1 ((hDfit I0 hI0).2 a ha0)
      have ht2 := unique_read_trigger D b ga sb hov_b honly_b I0 (hDfit I0 hI0).1 ((hDfit I0 hI0).2 b hb0)
      have hsb_eq : sb = !sa := by cases sa <;> cases sb <;> simp_all
      rw [hsb_eq] at ht2
      rw [ht1.2] at ht2
      exact Bool.noConfusion ht2.1
  ·

    have hSb_bound := mis_code_bound hDfit Sb (fun I hI => (hSb I hI).1)
      {ga, gb} (fun i => if i = ga then sa else !sb) (by
        intro I hI i hi hg
        rcases Finset.mem_insert.mp hi with hi_eq | hgb'
        · rw [hi_eq]
          simp only [ite_true]
          have haI : a ∉ I := fun haIn => (hSb I hI).1.1 a haIn b (hSb I hI).2 hab
          exact (unique_read_trigger D a ga sa hov_a honly_a I
            (hDfit I (hSb I hI).1).1 ((hDfit I (hSb I hI).1).2 a haI)).1
        · rw [Finset.mem_singleton.mp hgb'] at hg ⊢
          have hne : gb ≠ ga := Ne.symm hgab
          simp only [ite_eq_right hne]
          exact hit_side_fix D (hSb I hI).2 gb sb hsb hg)
    have hcard2 : ({ga, gb} : Finset (Fin D.size)).card = 2 := Finset.card_pair hgab
    have hrem : (Finset.univ \ ({ga, gb} : Finset (Fin D.size))).card ≤ 1 := by
      rw [Finset.card_sdiff]; simp [hcard2]; omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hrem
    omega
private lemma split_kill {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hf : Fits G C) (hs : C.size ≤ 3) (v : Fin n)
    (A B : Finset (Finset (Fin n)))
    (ha : ∀ I ∈ A, IsMIS G I ∧ v ∈ I) (hb : ∀ I ∈ B, IsMIS G I ∧ v ∉ I)
    (hA : 3 ≤ A.card) (hB : 5 ≤ B.card) : False := by
  classical
  let D := stripCircuit C
  have fit : Fits G D := strip_fits hf
  have size : D.size ≤ 3 := hs
  obtain ⟨I, hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have pos := usedGates_nonempty_of_not_isolated fit v ⟨I, hb I hi⟩
  have bound := vertex_mis_bound fit v A ha
  have one : (usedGates D v).card = 1 := by
    by_contra hn
    have hc : D.size - (usedGates D v).card ≤ 1 := by omega
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp one
  have mem : g ∈ usedGates D v := by rw [hg]; simp
  obtain ⟨s, hside⟩ : ∃ s, v ∈ varsOf D g s := by
    rcases (Finset.mem_filter.mp mem).2 with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  have onlyAt : ∀ i : Fin D.size, ∀ t : Bool, v ∈ varsOf D i t → i = g ∧ t = s := by
    intro i t ht
    have hmem : i ∈ usedGates D v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    rw [hg, Finset.mem_singleton] at hmem
    subst i
    refine ⟨rfl, ?_⟩
    by_contra ne
    have hd := strip_disjoint C g
    cases s <;> cases t
    · exact ne rfl
    · exact Finset.disjoint_left.mp hd hside ht
    · exact Finset.disjoint_left.mp hd ht hside
    · exact ne rfl
  have hov : v ∉ D.outVars := by rw [outVars_empty fit]; simp
  have fixed := mis_code_bound fit B (fun J hj => (hb J hj).1) {g} (fun _ => s) (by
    intro J hj i hi _
    have heq : i = g := Finset.mem_singleton.mp hi
    subst i
    have ev := fit J (hb J hj).1
    exact (unique_read_trigger D v g s hov onlyAt J ev.1 (ev.2 v (hb J hj).2)).1)
  have hc : (Finset.univ \ {g}).card = D.size - 1 := by rw [Finset.card_sdiff]; simp
  rw [hc] at fixed
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show D.size - 1 ≤ 2 by omega)
  omega

private def adjacency (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)
private instance : DecidableRel adjacency := fun _ _ => by unfold adjacency; infer_instance
private def graph : SimpleGraph (Fin 8) where
  Adj := adjacency
  symm := by constructor; decide
  loopless := by constructor; decide
private instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacency)
private def outside : Finset (Fin 8) := {0, 2, 4}
private theorem outsideMIS : IsMIS graph outside := by unfold IsMIS; decide
private def family0 : Finset (Finset (Fin 8)) := {{0, 1, 2}, {1, 2, 3}, {1, 5}}
private theorem members0 : ∀ I ∈ family0, IsMIS graph I ∧ (1 : Fin 8) ∈ I := by
  intro I hI
  simp only [family0, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl
  all_goals unfold IsMIS
  all_goals decide
private def family1 : Finset (Finset (Fin 8)) := {{0, 2, 4}, {2, 3, 4}, {0, 6}, {5, 6}, {0, 7}}
private theorem members1 : ∀ I ∈ family1, IsMIS graph I ∧ (1 : Fin 8) ∉ I := by
  intro I hI
  simp only [family1, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl
  all_goals unfold IsMIS
  all_goals decide
private theorem refutes (C : AndCountCircuit 8) (hs : C.size ≤ 3) (hf : Fits graph C) : False := by
  exact split_kill hf hs 1 family0 family1 members0 members1 (by decide) (by decide)
end PEqualNP.Outside.L_meta_137869_aux
open PEqualNP.Outside.L_meta_137869_aux in
theorem PEqualNP.Outside.L_meta_137869 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, hs, hf⟩
  exact refutes C hs hf
