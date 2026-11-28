import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1497_aux

def wireStep (d : Nat) (r1 : Fin d) (b1 : Bool) (r2 : Fin d) (b2 : Bool) : Prop :=
  (b1 = false ∧ b2 = true ∧ r1 = r2) ∨
  (2 ≤ d ∧ b1 = true ∧ b2 = false ∧ (r1.val + 1) % d = r2.val)

def wireAdj (d : Nat) (x y : Fin d × Bool) : Prop :=
  wireStep d x.1 x.2 y.1 y.2 ∨ wireStep d y.1 y.2 x.1 x.2

lemma wire_cover_card_ge {d : Nat} (S : Finset (Fin d × Bool))
    (hcov : ∀ x y, wireAdj d x y → x ∈ S ∨ y ∈ S) : d ≤ S.card := by
  classical
  have h1 : ∀ r : Fin d, 1 ≤ (S.filter (fun x => x.1 = r)).card := by
    intro r
    have hxy : wireAdj d (r, false) (r, true) := Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
    rcases hcov (r, false) (r, true) hxy with h | h
    · exact Finset.card_pos.mpr ⟨(r, false), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
    · exact Finset.card_pos.mpr ⟨(r, true), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
  have hsum : ∑ r : Fin d, (S.filter (fun x => x.1 = r)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro r1 _ r2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  calc d = ∑ _r : Fin d, 1 := by simp
    _ ≤ ∑ r : Fin d, (S.filter (fun x => x.1 = r)).card := Finset.sum_le_sum fun r _ => h1 r
    _ = S.card := hsum

lemma wire_cover_eq_val {d : Nat} (hd : 0 < d) (S : Finset (Fin d × Bool))
    (hcov : ∀ x y, wireAdj d x y → x ∈ S ∨ y ∈ S) (hcard : S.card = d) :
    ∃ val : Bool, ∀ r b, (r, b) ∈ S ↔ b = val := by
  classical
  have h1 : ∀ r : Fin d, (S.filter (fun x => x.1 = r)).card = 1 := by
    have hge : ∀ r : Fin d, 1 ≤ (S.filter (fun x => x.1 = r)).card := by
      intro r
      rcases hcov (r, false) (r, true) (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) with h | h
      · exact Finset.card_pos.mpr ⟨(r, false), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
      · exact Finset.card_pos.mpr ⟨(r, true), Finset.mem_filter.mpr ⟨h, rfl⟩⟩
    have hsum : ∑ r : Fin d, (S.filter (fun x => x.1 = r)).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro r1 _ r2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    intro r
    by_contra hne
    have hgt : 2 ≤ (S.filter (fun x => x.1 = r)).card := by have := hge r; omega
    have htot : d + 1 ≤ ∑ r' : Fin d, (S.filter (fun x => x.1 = r')).card := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun r' => (S.filter (fun x => x.1 = r')).card) (Finset.mem_univ r)
      have hrest : d - 1 ≤ ∑ r' ∈ Finset.univ.erase r, (S.filter (fun x => x.1 = r')).card := by
        calc d - 1 = ∑ _r' ∈ Finset.univ.erase r, 1 := by simp [Finset.card_erase_of_mem]
          _ ≤ ∑ r' ∈ Finset.univ.erase r, (S.filter (fun x => x.1 = r')).card := Finset.sum_le_sum fun r' _ => hge r'
      omega
    omega
  have hxor : ∀ r : Fin d, ((r, true) ∈ S ↔ (r, false) ∉ S) := by
    intro r
    constructor
    · intro ht hf
      have hsub : ({(r, true), (r, false)} : Finset (Fin d × Bool)) ⊆ S.filter (fun x => x.1 = r) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hf, rfl⟩
      have h2 : 2 ≤ (S.filter (fun x => x.1 = r)).card := by
        calc 2 = ({(r, true), (r, false)} : Finset (Fin d × Bool)).card := (Finset.card_pair (by simp)).symm
          _ ≤ (S.filter (fun x => x.1 = r)).card := Finset.card_le_card hsub
      have := h1 r; omega
    · intro hnf
      rcases hcov (r, false) (r, true) (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)) with hf | ht
      · exact absurd hf hnf
      · exact ht
  let val : Bool := decide ((⟨0, hd⟩, true) ∈ S)
  refine ⟨val, ?_⟩
  by_cases hd2 : 2 ≤ d
  · have hstep : ∀ r : Fin d, (r, true) ∉ S → (⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩, true) ∉ S := by
      intro r hr
      have hadj : wireAdj d (r, true) (⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩, false) :=
        Or.inl (Or.inr ⟨hd2, rfl, rfl, rfl⟩)
      rcases hcov _ _ hadj with h1' | h2'
      · exact absurd h1' hr
      · exact fun ht => (hxor _).mp ht h2'
    have hiter : ∀ (t : Nat) (r : Fin d), (r, true) ∉ S → (⟨(r.val + t) % d, Nat.mod_lt _ hd⟩, true) ∉ S := by
      intro t
      induction t with
      | zero => intro r hr; simpa [Nat.mod_eq_of_lt r.isLt] using hr
      | succ t' ih =>
        intro r hr
        have h1' := hstep ⟨(r.val + t') % d, Nat.mod_lt _ hd⟩ (ih r hr)
        have heq : ((r.val + t') % d + 1) % d = (r.val + (t' + 1)) % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [heq] using h1'
    have hall : ∀ r : Fin d, ((r, true) ∈ S ↔ val = true) := by
      intro r
      by_cases hv : (⟨0, hd⟩, true) ∈ S
      · have hval : val = true := by simp [val, hv]
        rw [hval]
        simp only [iff_true]
        by_contra hr
        have h0 := hiter (d - r.val) r hr
        have hmod : (⟨(r.val + (d - r.val)) % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨0, hd⟩ := by
          apply Fin.ext; dsimp
          rw [Nat.add_sub_cancel' (le_of_lt r.isLt), Nat.mod_self]
        rw [hmod] at h0
        exact h0 hv
      · have hval : val = false := by simp [val, hv]
        rw [hval]
        simp only [Bool.false_eq_true, iff_false]
        have h0 := hiter r.val ⟨0, hd⟩ hv
        have hmod : (⟨(0 + r.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := by
          apply Fin.ext; dsimp; simp [Nat.mod_eq_of_lt r.isLt]
        rwa [hmod] at h0
    intro r b
    cases b
    · simp only [Bool.false_eq]
      constructor
      · intro hf
        have hnt : (r, true) ∉ S := fun ht => (hxor r).mp ht hf
        have hnt' := (hall r).not.mp hnt
        cases h : val
        · rfl
        · exact absurd h hnt'
      · intro hvf
        have hnt : (r, true) ∉ S := by rw [hall r, hvf]; decide
        by_contra hnf
        exact hnt ((hxor r).mpr hnf)
    · simpa using hall r
  · have hd1 : d = 1 := by omega
    intro r b
    have hr0 : r = ⟨0, hd⟩ := Fin.ext (by omega)
    rw [hr0]
    cases b
    · simp only [Bool.false_eq]
      constructor
      · intro hf
        have hnt : (⟨0, hd⟩, true) ∉ S := fun ht => (hxor _).mp ht hf
        simp [val, hnt]
      · intro hvf
        have hnt : (⟨0, hd⟩, true) ∉ S := by simpa [val] using hvf
        by_contra hnf
        exact hnt ((hxor _).mpr hnf)
    · simp [val]

lemma wire_val_covers {d : Nat} (val : Bool) :
    ∀ x y : Fin d × Bool, wireAdj d x y → x.2 = val ∨ y.2 = val := by
  intro x y h
  rcases h with (⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩) | (⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩) <;>
    cases val <;> simp [h1, h2]

lemma wire_val_card (d : Nat) (val : Bool) :
    (Finset.univ.filter (fun x : Fin d × Bool => x.2 = val)).card = d := by
  have heq : Finset.univ.filter (fun x : Fin d × Bool => x.2 = val) =
      Finset.univ.image (fun r : Fin d => (r, val)) := by
    ext ⟨r, b⟩
    simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]

lemma triangle_cover_card_ge (S : Finset (Fin 3))
    (hcov : ∀ a b : Fin 3, a ≠ b → a ∈ S ∨ b ∈ S) : 2 ≤ S.card := by
  by_contra hlt
  have hne : ∃ a b : Fin 3, a ≠ b ∧ a ∉ S ∧ b ∉ S := by
    have hcomp : 2 ≤ (Finset.univ \ S).card := by
      have : (Finset.univ \ S).card + S.card = 3 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    exact ⟨a, b, hab, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2⟩
  obtain ⟨a, b, hab, ha, hb⟩ := hne
  rcases hcov a b hab with h | h
  · exact ha h
  · exact hb h

lemma triangle_cover_exists_notMem (S : Finset (Fin 3)) (hcard : S.card = 2) :
    ∃ c : Fin 3, c ∉ S := by
  have hcomp : (Finset.univ \ S).card = 1 := by
    have : (Finset.univ \ S).card + S.card = 3 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
  exact ⟨c, (Finset.mem_sdiff.mp hc).2⟩

lemma or_gate_bool (a b z s0 s1 s2 : Bool)
    (h1 : a = false ∨ z = true) (h2 : b = false ∨ z = true)
    (h3 : s0 = false ∨ a = true) (h4 : s1 = false ∨ a = false) (h5 : s1 = false ∨ b = true)
    (h6 : s2 = false ∨ a = false) (h7 : s2 = false ∨ b = false) (h8 : s2 = false ∨ z = false)
    (h9 : s0 = true ∨ s1 = true ∨ s2 = true) :
    z = (a || b) ∧ s0 = a ∧ s1 = (!a && b) ∧ s2 = (!a && !b) := by
  revert a b z s0 s1 s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
  decide

def bonPred (a b : Bool) (c : Fin 3) : Bool :=
  if c.val = 0 then !a
  else if c.val = 1 then !(!a && b)
  else !(!a && !b)

lemma init_bool (x pol z : Bool)
    (h1 : pol = x ∨ false = z) (h2 : (!pol) = x ∨ true = z) :
    z = decide (x = pol) := by
  revert x pol z h1 h2; decide

lemma bon_card2_bool (a b : Bool) :
    (Finset.univ.filter fun c : Fin 3 => bonPred a b c = true).card = 2 := by
  revert a b; decide

lemma bon_cov_bool (a b : Bool) (x y : Fin 3) (hne : x ≠ y) :
    bonPred a b x = true ∨ bonPred a b y = true := by
  revert a b x y hne; decide

section Construction

variable {k m : Nat} (F : Fin m → List (Fin k × Bool))

abbrev Pos := Σ i : Fin m, Fin (F i).length

def litOf (p : Pos F) : Fin k × Bool := (F p.1).get p.2

def varOf (p : Pos F) : Fin k := (litOf F p).1

def polOf (p : Pos F) : Bool := (litOf F p).2

def occSet (j : Fin k) : Finset (Pos F) := Finset.univ.filter (fun p => varOf F p = j)

def dVar (j : Fin k) : Nat := 1 + 2 * (occSet F j).card

noncomputable def eOcc (j : Fin k) : (occSet F j) ≃ Fin (occSet F j).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (occSet F j))

noncomputable def occIdx (p : Pos F) : Fin (occSet F (varOf F p)).card :=
  eOcc F (varOf F p) ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩

noncomputable def r0Of (p : Pos F) : Fin (dVar F (varOf F p)) :=
  ⟨1 + 2 * (occIdx F p).val, by dsimp [dVar]; omega⟩

noncomputable def r1Of (p : Pos F) : Fin (dVar F (varOf F p)) :=
  ⟨2 + 2 * (occIdx F p).val, by dsimp [dVar]; omega⟩

abbrev PosGt := { p : Pos F // 0 < p.2.val }

abbrev EmptyCl := { i : Fin m // (F i).length = 0 }

def prevPos (q : PosGt F) : Pos F := ⟨q.1.1, ⟨q.1.2.val - 1, by omega⟩⟩

abbrev VarVtx := Σ j : Fin k, Fin (dVar F j) × Bool

abbrev Vtx :=
  VarVtx F ⊕
  (Fin m × Bool) ⊕
  EmptyCl F ⊕
  (Pos F × Fin 4 × Bool) ⊕
  (PosGt F × Bool) ⊕
  (PosGt F × Bool) ⊕
  (PosGt F × Fin 3 × Bool) ⊕
  (PosGt F × Fin 3)

noncomputable local instance instDecEqVtx : DecidableEq (Vtx F) := Classical.decEq (Vtx F)

def mkVar (j : Fin k) (r : Fin (dVar F j)) (b : Bool) : Vtx F := Sum.inl ⟨j, r, b⟩
def mkSw (i : Fin m) (b : Bool) : Vtx F := Sum.inr (Sum.inl (i, b))
def mkSwPad (e : EmptyCl F) : Vtx F := Sum.inr (Sum.inr (Sum.inl e))
def mkPre (p : Pos F) (r : Fin 4) (b : Bool) : Vtx F := Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, r, b))))
def mkS0 (q : PosGt F) (b : Bool) : Vtx F := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))
def mkS1 (q : PosGt F) (b : Bool) : Vtx F := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))
def mkS2 (q : PosGt F) (r : Fin 3) (b : Bool) : Vtx F := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, b)))))))
def mkBon (q : PosGt F) (c : Fin 3) : Vtx F := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, c)))))))

inductive DirEdge : Vtx F → Vtx F → Prop where
  | var (j : Fin k) (r1 : Fin (dVar F j)) (b1 : Bool) (r2 : Fin (dVar F j)) (b2 : Bool)
      (hw : wireStep (dVar F j) r1 b1 r2 b2) : DirEdge (mkVar F j r1 b1) (mkVar F j r2 b2)
  | sw (i : Fin m) : DirEdge (mkSw F i false) (mkSw F i true)
  | swPad (e : EmptyCl F) : DirEdge (mkSw F e.1 false) (mkSwPad F e)
  | swLast (i : Fin m) (hi : 0 < (F i).length) :
      DirEdge (mkSw F i false) (mkPre F ⟨i, ⟨(F i).length - 1, by omega⟩⟩ 3 true)
  | pre (p : Pos F) (r1 : Fin 4) (b1 : Bool) (r2 : Fin 4) (b2 : Bool)
      (hw : wireStep 4 r1 b1 r2 b2) : DirEdge (mkPre F p r1 b1) (mkPre F p r2 b2)
  | initA (p : Pos F) (hp0 : p.2.val = 0) :
      DirEdge (mkVar F (varOf F p) (r0Of F p) (polOf F p)) (mkPre F p 0 false)
  | initB (p : Pos F) (hp0 : p.2.val = 0) :
      DirEdge (mkVar F (varOf F p) (r0Of F p) (!(polOf F p))) (mkPre F p 0 true)
  | s0 (q : PosGt F) : DirEdge (mkS0 F q false) (mkS0 F q true)
  | s1 (q : PosGt F) : DirEdge (mkS1 F q false) (mkS1 F q true)
  | s2 (q : PosGt F) (r1 : Fin 3) (b1 : Bool) (r2 : Fin 3) (b2 : Bool)
      (hw : wireStep 3 r1 b1 r2 b2) : DirEdge (mkS2 F q r1 b1) (mkS2 F q r2 b2)
  | bon (q : PosGt F) (c1 c2 : Fin 3) (hne : c1 ≠ c2) : DirEdge (mkBon F q c1) (mkBon F q c2)
  | orA (q : PosGt F) : DirEdge (mkPre F (prevPos F q) 2 false) (mkPre F q.1 0 true)
  | orB (q : PosGt F) : DirEdge (mkVar F (varOf F q.1) (r0Of F q.1) (!(polOf F q.1))) (mkPre F q.1 1 true)
  | s0A (q : PosGt F) : DirEdge (mkS0 F q false) (mkPre F (prevPos F q) 2 true)
  | s1A (q : PosGt F) : DirEdge (mkS1 F q false) (mkPre F (prevPos F q) 3 false)
  | s1B (q : PosGt F) : DirEdge (mkS1 F q false) (mkVar F (varOf F q.1) (r0Of F q.1) (polOf F q.1))
  | s2A (q : PosGt F) : DirEdge (mkS2 F q 0 false) (mkPre F (prevPos F q) 1 false)
  | s2B (q : PosGt F) : DirEdge (mkS2 F q 1 false) (mkVar F (varOf F q.1) (r1Of F q.1) (!(polOf F q.1)))
  | s2Z (q : PosGt F) : DirEdge (mkS2 F q 2 false) (mkPre F q.1 0 false)
  | bon0 (q : PosGt F) : DirEdge (mkBon F q 0) (mkS0 F q true)
  | bon1 (q : PosGt F) : DirEdge (mkBon F q 1) (mkS1 F q true)
  | bon2 (q : PosGt F) : DirEdge (mkBon F q 2) (mkS2 F q 0 true)

def adj (u v : Vtx F) : Prop := DirEdge F u v ∨ DirEdge F v u

lemma adj_symm {u v : Vtx F} (h : adj F u v) : adj F v u := h.symm

lemma adj_irrefl (u : Vtx F) : ¬ adj F u u := by
  have hdir : ∀ x y, DirEdge F x y → x ≠ y := by
    intro x y h heq
    cases h with
    | var j r1 b1 r2 b2 hw =>
      simp only [mkVar, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, _, hb⟩
      rcases hw with ⟨hb1, hb2, _⟩ | ⟨_, hb1, hb2, _⟩ <;> simp_all
    | pre p r1 b1 r2 b2 hw =>
      simp only [mkPre, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, _, hb⟩
      rcases hw with ⟨hb1, hb2, _⟩ | ⟨_, hb1, hb2, _⟩ <;> simp_all
    | s2 q r1 b1 r2 b2 hw =>
      simp only [mkS2, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, _, hb⟩
      rcases hw with ⟨hb1, hb2, _⟩ | ⟨_, hb1, hb2, _⟩ <;> simp_all
    | bon q c1 c2 hne =>
      simp only [mkBon, Sum.inr.injEq, Prod.mk.injEq] at heq
      exact hne heq.2
    | orA q =>
      simp only [mkPre, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
      exact absurd heq.2.2 (by decide)
    | _ =>
      simp [mkVar, mkSw, mkSwPad, mkPre, mkS0, mkS1, mkS2, mkBon] at heq
  intro h
  rcases h with h | h <;> exact hdir u u h rfl

noncomputable def wireNbrs {d : Nat} (r : Fin d) (b : Bool) : List (Fin d × Bool) :=
  if h2 : 2 ≤ d then
    if b then [(r, false), (⟨(r.val + 1) % d, Nat.mod_lt _ (by omega)⟩, false)]
    else [(r, true), (⟨(r.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩, true)]
  else [(r, !b)]

lemma wireNbrs_length_le_two {d : Nat} (r : Fin d) (b : Bool) :
    (wireNbrs r b).length ≤ 2 := by
  unfold wireNbrs
  split_ifs <;> simp

lemma mem_wireNbrs_of_wireAdj {d : Nat} {x y : Fin d × Bool} (h : wireAdj d x y) :
    y ∈ wireNbrs x.1 x.2 := by
  rcases x with ⟨r1, b1⟩
  rcases y with ⟨r2, b2⟩
  unfold wireNbrs
  rcases h with (⟨hb1, hb2, hr⟩ | ⟨hd2, hb1, hb2, hr⟩) | (⟨hb1, hb2, hr⟩ | ⟨hd2, hb1, hb2, hr⟩)
  · subst hb1 hb2 hr; by_cases h2 : 2 ≤ d <;> simp [h2]
  · subst hb1 hb2
    rw [dif_pos hd2, if_pos rfl]
    apply List.mem_cons_of_mem
    simp only [List.mem_singleton, Prod.mk.injEq, and_true]
    exact Fin.ext hr.symm
  · subst hb1 hb2 hr; by_cases h2 : 2 ≤ d <;> simp [h2]
  · subst hb1 hb2
    rw [dif_pos hd2, if_neg Bool.false_ne_true]
    apply List.mem_cons_of_mem
    simp only [List.mem_singleton, Prod.mk.injEq, and_true]
    apply Fin.ext
    dsimp only
    have h1 : (r2.val + 1) % d = r1.val := hr
    have hlt2 : r2.val < d := r2.isLt
    by_cases hlast : r2.val + 1 < d
    · have : r1.val = r2.val + 1 := by rw [← h1, Nat.mod_eq_of_lt hlast]
      rw [this]
      have : r2.val + 1 + d - 1 = r2.val + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    · have hr2 : r2.val = d - 1 := by omega
      have hr1 : r1.val = 0 := by rw [← h1, hr2, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hr1, hr2]; simp [Nat.mod_eq_of_lt (by omega : d - 1 < d)]

def varExtNbrsOf (p : Pos F) (isR0 : Bool) (b : Bool) : List (Vtx F) :=
  if isR0 then
    if b = polOf F p then
      if hp : p.2.val = 0 then [mkPre F p 0 false]
      else [mkS1 F ⟨p, by omega⟩ false]
    else
      if hp : p.2.val = 0 then [mkPre F p 0 true]
      else [mkPre F p 1 true]
  else
    if b = !(polOf F p) then
      if hp : 0 < p.2.val then [mkS2 F ⟨p, hp⟩ 1 false]
      else []
    else []

lemma varExtNbrsOf_length_le_one (p : Pos F) (isR0 : Bool) (b : Bool) :
    (varExtNbrsOf F p isR0 b).length ≤ 1 := by
  unfold varExtNbrsOf
  split_ifs <;> simp

noncomputable def nbrs (u : Vtx F) : List (Vtx F) :=
  match u with
  | Sum.inl ⟨j, r, b⟩ =>
    (wireNbrs r b).map (fun x => mkVar F j x.1 x.2) ++
    if hr : r.val = 0 then []
    else
      let idx : Fin (occSet F j).card := ⟨(r.val - 1) / 2, by have := r.isLt; dsimp [dVar] at this; omega⟩
      varExtNbrsOf F ((eOcc F j).symm idx).1 (decide ((r.val - 1) % 2 = 0)) b
  | Sum.inr (Sum.inl (i, b)) =>
    [mkSw F i (!b)] ++
    if b then []
    else if h0 : (F i).length = 0 then [mkSwPad F ⟨i, h0⟩]
    else [mkPre F ⟨i, ⟨(F i).length - 1, by omega⟩⟩ 3 true]
  | Sum.inr (Sum.inr (Sum.inl e)) =>
    [mkSw F e.1 false]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, r, b)))) =>
    (wireNbrs r b).map (fun x => mkPre F p x.1 x.2) ++
    match r.val, b with
    | 0, false =>
      if hp : p.2.val = 0 then [mkVar F (varOf F p) (r0Of F p) (polOf F p)]
      else [mkS2 F ⟨p, by omega⟩ 2 false]
    | 0, true =>
      if hp : p.2.val = 0 then [mkVar F (varOf F p) (r0Of F p) (!(polOf F p))]
      else [mkPre F (prevPos F ⟨p, by omega⟩) 2 false]
    | 1, false =>
      if hn : p.2.val + 1 < (F p.1).length then [mkS2 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ 0 false]
      else []
    | 1, true =>
      if hp : 0 < p.2.val then [mkVar F (varOf F p) (r0Of F p) (!(polOf F p))]
      else []
    | 2, false =>
      if hn : p.2.val + 1 < (F p.1).length then [mkPre F ⟨p.1, ⟨p.2.val + 1, hn⟩⟩ 0 true]
      else []
    | 2, true =>
      if hn : p.2.val + 1 < (F p.1).length then [mkS0 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ false]
      else []
    | 3, false =>
      if hn : p.2.val + 1 < (F p.1).length then [mkS1 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ false]
      else []
    | 3, true =>
      if hn : p.2.val + 1 = (F p.1).length then [mkSw F p.1 false]
      else []
    | _, _ => []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))) =>
    if b then [mkS0 F q false, mkBon F q 0]
    else [mkS0 F q true, mkPre F (prevPos F q) 2 true]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))) =>
    if b then [mkS1 F q false, mkBon F q 1]
    else [mkS1 F q true, mkPre F (prevPos F q) 3 false, mkVar F (varOf F q.1) (r0Of F q.1) (polOf F q.1)]
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r, b))))))) =>
    (wireNbrs r b).map (fun x => mkS2 F q x.1 x.2) ++
    match r.val, b with
    | 0, false => [mkPre F (prevPos F q) 1 false]
    | 1, false => [mkVar F (varOf F q.1) (r1Of F q.1) (!(polOf F q.1))]
    | 2, false => [mkPre F q.1 0 false]
    | 0, true => [mkBon F q 2]
    | _, _ => []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, c))))))) =>
    match c.val with
    | 0 => [mkBon F q 1, mkBon F q 2, mkS0 F q true]
    | 1 => [mkBon F q 0, mkBon F q 2, mkS1 F q true]
    | _ => [mkBon F q 0, mkBon F q 1, mkS2 F q 0 true]

lemma nbrs_length_le_three (u : Vtx F) : (nbrs F u).length ≤ 3 := by
  rcases u with ⟨j, r, b⟩ | ⟨i, b⟩ | e | ⟨p, r, b⟩ | ⟨q, b⟩ | ⟨q, b⟩ | ⟨q, r, b⟩ | ⟨q, c⟩
  · simp only [nbrs, List.length_append, List.length_map]
    have h1 := wireNbrs_length_le_two r b
    have h2 : (if hr : r.val = 0 then ([] : List (Vtx F))
        else
          let idx : Fin (occSet F j).card := ⟨(r.val - 1) / 2, by have := r.isLt; dsimp [dVar] at this; omega⟩
          varExtNbrsOf F ((eOcc F j).symm idx).1 (decide ((r.val - 1) % 2 = 0)) b).length ≤ 1 := by
      by_cases h0 : r.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        exact varExtNbrsOf_length_le_one F _ _ _
    exact Nat.add_le_add h1 h2
  · simp only [nbrs, List.length_append]; split_ifs <;> simp
  · simp [nbrs]
  · simp only [nbrs, List.length_append, List.length_map]
    have h1 := wireNbrs_length_le_two r b
    have h2 : (match r.val, b with
      | 0, false =>
        if hp : p.2.val = 0 then [mkVar F (varOf F p) (r0Of F p) (polOf F p)]
        else [mkS2 F ⟨p, by omega⟩ 2 false]
      | 0, true =>
        if hp : p.2.val = 0 then [mkVar F (varOf F p) (r0Of F p) (!(polOf F p))]
        else [mkPre F (prevPos F ⟨p, by omega⟩) 2 false]
      | 1, false =>
        if hn : p.2.val + 1 < (F p.1).length then [mkS2 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ 0 false]
        else []
      | 1, true =>
        if hp : 0 < p.2.val then [mkVar F (varOf F p) (r0Of F p) (!(polOf F p))]
        else []
      | 2, false =>
        if hn : p.2.val + 1 < (F p.1).length then [mkPre F ⟨p.1, ⟨p.2.val + 1, hn⟩⟩ 0 true]
        else []
      | 2, true =>
        if hn : p.2.val + 1 < (F p.1).length then [mkS0 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ false]
        else []
      | 3, false =>
        if hn : p.2.val + 1 < (F p.1).length then [mkS1 F ⟨⟨p.1, ⟨p.2.val + 1, hn⟩⟩, by simp⟩ false]
        else []
      | 3, true =>
        if hn : p.2.val + 1 = (F p.1).length then [mkSw F p.1 false]
        else []
      | _, _ => []).length ≤ 1 := by
      rcases r with ⟨rv, hrv⟩
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> cases b <;> dsimp only <;> (try split_ifs) <;> simp
    omega
  · cases b <;> simp [nbrs]
  · cases b <;> simp [nbrs]
  · simp only [nbrs, List.length_append, List.length_map]
    have h1 := wireNbrs_length_le_two r b
    have h2 : (match r.val, b with
      | 0, false => [mkPre F (prevPos F q) 1 false]
      | 1, false => [mkVar F (varOf F q.1) (r1Of F q.1) (!(polOf F q.1))]
      | 2, false => [mkPre F q.1 0 false]
      | 0, true => [mkBon F q 2]
      | _, _ => []).length ≤ 1 := by
      rcases r with ⟨rv, hrv⟩
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> cases b <;> simp
    omega
  · rcases c with ⟨cv, hcv⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [nbrs]

lemma eOcc_symm_occIdx (p : Pos F) :
    ((eOcc F (varOf F p)).symm (occIdx F p)).1 = p := by
  simp [occIdx]

lemma mem_nbrs_of_dirEdge {u v : Vtx F} (h : DirEdge F u v) :
    v ∈ nbrs F u ∧ u ∈ nbrs F v := by
  cases h with
  | var j r1 b1 r2 b2 hw =>
    constructor
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r2, b2), mem_wireNbrs_of_wireAdj (x := (r1, b1)) (y := (r2, b2)) (Or.inl hw), rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r1, b1), mem_wireNbrs_of_wireAdj (x := (r2, b2)) (y := (r1, b1)) (Or.inr hw), rfl⟩)
  | sw i =>
    constructor <;> simp [nbrs, mkSw]
  | swPad e =>
    constructor
    · simp only [nbrs, mkSw, mkSwPad, Bool.false_eq_true, ↓reduceIte, e.2, ↓reduceDIte]; simp
    · simp [nbrs, mkSw, mkSwPad]
  | swLast i hi =>
    constructor
    · simp only [nbrs, mkSw, mkPre, Bool.false_eq_true, ↓reduceIte]
      have hne0 : ¬ (F i).length = 0 := by omega
      simp [hne0]
    · apply List.mem_append_right
      have hlast : (F i).length - 1 + 1 = (F i).length := by omega
      simp [hlast]
  | pre p r1 b1 r2 b2 hw =>
    constructor
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r2, b2), mem_wireNbrs_of_wireAdj (x := (r1, b1)) (y := (r2, b2)) (Or.inl hw), rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r1, b1), mem_wireNbrs_of_wireAdj (x := (r2, b2)) (y := (r1, b1)) (Or.inr hw), rfl⟩)
  | initA p hp0 =>
    constructor
    · dsimp only [nbrs, mkVar]
      apply List.mem_append_right
      have hne0 : (r0Of F p).val ≠ 0 := by dsimp [r0Of]; omega
      have hidx : ∀ hlt, (⟨((r0Of F p).val - 1) / 2, hlt⟩ : Fin (occSet F (varOf F p)).card) = occIdx F p :=
        fun _ => Fin.ext (by dsimp [r0Of]; omega)
      have hmod : ((r0Of F p).val - 1) % 2 = 0 := by dsimp [r0Of]; omega
      rw [dif_neg hne0, hidx, eOcc_symm_occIdx]
      simp [varExtNbrsOf, hmod, hp0]
    · apply List.mem_append_right
      simp [hp0]
  | initB p hp0 =>
    constructor
    · dsimp only [nbrs, mkVar]
      apply List.mem_append_right
      have hne0 : (r0Of F p).val ≠ 0 := by dsimp [r0Of]; omega
      have hidx : ∀ hlt, (⟨((r0Of F p).val - 1) / 2, hlt⟩ : Fin (occSet F (varOf F p)).card) = occIdx F p :=
        fun _ => Fin.ext (by dsimp [r0Of]; omega)
      have hmod : ((r0Of F p).val - 1) % 2 = 0 := by dsimp [r0Of]; omega
      have hpol : (!(polOf F p) = polOf F p) = False := by cases polOf F p <;> decide
      rw [dif_neg hne0, hidx, eOcc_symm_occIdx]
      simp [varExtNbrsOf, hmod, hpol, hp0]
    · apply List.mem_append_right
      simp [hp0]
  | s0 q =>
    constructor <;> simp [nbrs, mkS0]
  | s1 q =>
    constructor <;> simp [nbrs, mkS1]
  | s2 q r1 b1 r2 b2 hw =>
    constructor
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r2, b2), mem_wireNbrs_of_wireAdj (x := (r1, b1)) (y := (r2, b2)) (Or.inl hw), rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r1, b1), mem_wireNbrs_of_wireAdj (x := (r2, b2)) (y := (r1, b1)) (Or.inr hw), rfl⟩)
  | bon q c1 c2 hne =>
    rcases c1 with ⟨v1, hv1⟩; rcases c2 with ⟨v2, hv2⟩
    have h1 : v1 = 0 ∨ v1 = 1 ∨ v1 = 2 := by omega
    have h2 : v2 = 0 ∨ v2 = 1 ∨ v2 = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals constructor <;> simp [nbrs, mkBon]
  | orA q =>
    constructor
    · apply List.mem_append_right
      have hlt : (prevPos F q).2.val + 1 < (F (prevPos F q).1).length := by
        dsimp [prevPos]; have := q.1.2.isLt; have := q.2; omega
      have heq : (⟨(prevPos F q).1, ⟨(prevPos F q).2.val + 1, hlt⟩⟩ : Pos F) = q.1 := by
        rcases q with ⟨⟨i, ⟨v, hv⟩⟩, hpos⟩
        have hvpos : 0 < v := hpos
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (v - 1) + 1 = v; omega)))
      simp [hlt, heq]
    · apply List.mem_append_right
      have hne0 : ¬ q.1.2.val = 0 := by have := q.2; omega
      simp [hne0]
  | orB q =>
    constructor
    · dsimp only [nbrs, mkVar]
      apply List.mem_append_right
      have hne0 : (r0Of F q.1).val ≠ 0 := by dsimp [r0Of]; omega
      have hidx : ∀ hlt, (⟨((r0Of F q.1).val - 1) / 2, hlt⟩ : Fin (occSet F (varOf F q.1)).card) = occIdx F q.1 :=
        fun _ => Fin.ext (by dsimp [r0Of]; omega)
      have hmod : ((r0Of F q.1).val - 1) % 2 = 0 := by dsimp [r0Of]; omega
      have hpol : (!(polOf F q.1) = polOf F q.1) = False := by cases polOf F q.1 <;> decide
      have hqne0 : ¬ q.1.2.val = 0 := by have := q.2; omega
      rw [dif_neg hne0, hidx, eOcc_symm_occIdx]
      simp [varExtNbrsOf, hmod, hpol, hqne0]
    · apply List.mem_append_right
      simp [q.2]
  | s0A q =>
    constructor
    · simp [nbrs, mkS0]
    · apply List.mem_append_right
      have hlt : (prevPos F q).2.val + 1 < (F (prevPos F q).1).length := by
        dsimp [prevPos]; have := q.1.2.isLt; have := q.2; omega
      have heq : (⟨⟨(prevPos F q).1, ⟨(prevPos F q).2.val + 1, hlt⟩⟩, by simp⟩ : PosGt F) = q := by
        apply Subtype.ext; rcases q with ⟨⟨i, ⟨v, hv⟩⟩, hpos⟩
        have hvpos : 0 < v := hpos
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (v - 1) + 1 = v; omega)))
      simp [hlt, heq]
  | s1A q =>
    constructor
    · simp [nbrs, mkS1]
    · apply List.mem_append_right
      have hlt : (prevPos F q).2.val + 1 < (F (prevPos F q).1).length := by
        dsimp [prevPos]; have := q.1.2.isLt; have := q.2; omega
      have heq : (⟨⟨(prevPos F q).1, ⟨(prevPos F q).2.val + 1, hlt⟩⟩, by simp⟩ : PosGt F) = q := by
        apply Subtype.ext; rcases q with ⟨⟨i, ⟨v, hv⟩⟩, hpos⟩
        have hvpos : 0 < v := hpos
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (v - 1) + 1 = v; omega)))
      simp [hlt, heq]
  | s1B q =>
    constructor
    · simp [nbrs, mkS1]
    · dsimp only [nbrs, mkVar]
      apply List.mem_append_right
      have hne0 : (r0Of F q.1).val ≠ 0 := by dsimp [r0Of]; omega
      have hidx : ∀ hlt, (⟨((r0Of F q.1).val - 1) / 2, hlt⟩ : Fin (occSet F (varOf F q.1)).card) = occIdx F q.1 :=
        fun _ => Fin.ext (by dsimp [r0Of]; omega)
      have hmod : ((r0Of F q.1).val - 1) % 2 = 0 := by dsimp [r0Of]; omega
      have hqne0 : ¬ q.1.2.val = 0 := by have := q.2; omega
      rw [dif_neg hne0, hidx, eOcc_symm_occIdx]
      simp [varExtNbrsOf, hmod, hqne0]
  | s2A q =>
    constructor
    · apply List.mem_append_right; simp
    · apply List.mem_append_right
      have hlt : (prevPos F q).2.val + 1 < (F (prevPos F q).1).length := by
        dsimp [prevPos]; have := q.1.2.isLt; have := q.2; omega
      have heq : (⟨⟨(prevPos F q).1, ⟨(prevPos F q).2.val + 1, hlt⟩⟩, by simp⟩ : PosGt F) = q := by
        apply Subtype.ext; rcases q with ⟨⟨i, ⟨v, hv⟩⟩, hpos⟩
        have hvpos : 0 < v := hpos
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (v - 1) + 1 = v; omega)))
      simp [hlt, heq]
  | s2B q =>
    constructor
    · apply List.mem_append_right; simp
    · dsimp only [nbrs, mkVar]
      apply List.mem_append_right
      have hne0 : (r1Of F q.1).val ≠ 0 := by dsimp [r1Of]; omega
      have hidx : ∀ hlt, (⟨((r1Of F q.1).val - 1) / 2, hlt⟩ : Fin (occSet F (varOf F q.1)).card) = occIdx F q.1 :=
        fun _ => Fin.ext (by dsimp [r1Of]; omega)
      have hmod : ¬ ((r1Of F q.1).val - 1) % 2 = 0 := by dsimp [r1Of]; omega
      rw [dif_neg hne0, hidx, eOcc_symm_occIdx]
      simp [varExtNbrsOf, hmod, q.2]
  | s2Z q =>
    constructor
    · apply List.mem_append_right; simp
    · apply List.mem_append_right
      have hqne0 : ¬ q.1.2.val = 0 := by have := q.2; omega
      simp [hqne0]
  | bon0 q =>
    constructor
    · simp [nbrs, mkBon, mkS0]
    · simp [nbrs, mkS0, mkBon]
  | bon1 q =>
    constructor
    · simp [nbrs, mkBon, mkS1]
    · simp [nbrs, mkS1, mkBon]
  | bon2 q =>
    constructor
    · simp [nbrs, mkBon, mkS2]
    · apply List.mem_append_right; simp

lemma mem_nbrs_of_adj {u v : Vtx F} (h : adj F u v) : v ∈ nbrs F u := by
  rcases h with h | h
  · exact (mem_nbrs_of_dirEdge F h).1
  · exact (mem_nbrs_of_dirEdge F h).2

def prefOr (X : Finset (Fin k)) (p : Pos F) : Bool :=
  decide (∃ r : Nat, r ≤ p.2.val ∧ ∃ hr : r < (F p.1).length,
    decide (((F p.1).get ⟨r, hr⟩).1 ∈ X) = ((F p.1).get ⟨r, hr⟩).2)

lemma prefOr_zero (X : Finset (Fin k)) (p : Pos F) (hp0 : p.2.val = 0) :
    prefOr F X p = decide (decide (varOf F p ∈ X) = polOf F p) := by
  unfold prefOr
  rw [decide_eq_decide]
  constructor
  · rintro ⟨r, hr, hlt, heq⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have hpeq : (⟨0, hlt⟩ : Fin (F p.1).length) = p.2 := Fin.ext hp0.symm
    rw [hpeq] at heq
    exact heq
  · intro heq
    refine ⟨0, by omega, by have := p.2.isLt; omega, ?_⟩
    have hpeq : (⟨0, by have := p.2.isLt; omega⟩ : Fin (F p.1).length) = p.2 := Fin.ext hp0.symm
    rw [hpeq]
    exact heq

lemma prefOr_succ (X : Finset (Fin k)) (q : PosGt F) :
    prefOr F X q.1 = (prefOr F X (prevPos F q) || decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) := by
  unfold prefOr
  by_cases h1 : ∃ r : Nat, r ≤ (prevPos F q).2.val ∧ ∃ hr : r < (F (prevPos F q).1).length,
      decide (((F (prevPos F q).1).get ⟨r, hr⟩).1 ∈ X) = ((F (prevPos F q).1).get ⟨r, hr⟩).2
  · have h2 : ∃ r : Nat, r ≤ q.1.2.val ∧ ∃ hr : r < (F q.1.1).length,
        decide (((F q.1.1).get ⟨r, hr⟩).1 ∈ X) = ((F q.1.1).get ⟨r, hr⟩).2 := by
      obtain ⟨r, hr, hlt, heq⟩ := h1
      exact ⟨r, by dsimp [prevPos] at hr; omega, hlt, heq⟩
    simp only [h1, h2, decide_true, Bool.true_or]
  · simp only [h1, decide_false, Bool.false_or]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨r, hr, hlt, heq⟩
      have hreq : r = q.1.2.val := by
        by_contra hne
        exact h1 ⟨r, by dsimp [prevPos]; omega, hlt, heq⟩
      have hfin : (⟨r, hlt⟩ : Fin (F q.1.1).length) = q.1.2 := Fin.ext hreq
      rw [hfin] at heq
      exact heq
    · intro heq
      exact ⟨q.1.2.val, le_rfl, q.1.2.isLt, heq⟩

lemma prefOr_last_iff (X : Finset (Fin k)) (i : Fin m) (hi : 0 < (F i).length) :
    prefOr F X ⟨i, ⟨(F i).length - 1, by omega⟩⟩ = true ↔
      ∃ lit ∈ F i, decide (lit.1 ∈ X) = lit.2 := by
  unfold prefOr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨r, _, hlt, heq⟩
    exact ⟨(F i).get ⟨r, hlt⟩, List.get_mem (F i) ⟨r, hlt⟩, heq⟩
  · rintro ⟨lit, hmem, heq⟩
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hmem
    exact ⟨idx.val, by omega, idx.isLt, heq⟩

def encVtxBool (X : Finset (Fin k)) (A : Finset (Fin m)) (u : Vtx F) : Bool :=
  match u with
  | Sum.inl ⟨j, _, b⟩ => decide (decide (j ∈ X) = b)
  | Sum.inr (Sum.inl (i, b)) => decide (decide (i ∈ A) = b)
  | Sum.inr (Sum.inr (Sum.inl _)) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, _, b)))) => decide (prefOr F X p = b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))) => decide (prefOr F X (prevPos F q) = b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))) =>
      decide (((!(prefOr F X (prevPos F q))) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) = b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, _, b))))))) =>
      decide (((!(prefOr F X (prevPos F q))) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))) = b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, c))))))) =>
      bonPred (prefOr F X (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) c

def encVtx (X : Finset (Fin k)) (A : Finset (Fin m)) : Finset (Vtx F) :=
  Finset.univ.filter (fun u => encVtxBool F X A u = true)

lemma mem_encVtx_var (X : Finset (Fin k)) (A : Finset (Fin m)) (j : Fin k) (r : Fin (dVar F j)) (b : Bool) :
    mkVar F j r b ∈ encVtx F X A ↔ decide (j ∈ X) = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkVar]

lemma mem_encVtx_sw (X : Finset (Fin k)) (A : Finset (Fin m)) (i : Fin m) (b : Bool) :
    mkSw F i b ∈ encVtx F X A ↔ decide (i ∈ A) = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkSw]

lemma mem_encVtx_swPad (X : Finset (Fin k)) (A : Finset (Fin m)) (e : EmptyCl F) :
    mkSwPad F e ∈ encVtx F X A ↔ False := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkSwPad]

lemma mem_encVtx_pre (X : Finset (Fin k)) (A : Finset (Fin m)) (p : Pos F) (r : Fin 4) (b : Bool) :
    mkPre F p r b ∈ encVtx F X A ↔ prefOr F X p = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkPre]

lemma mem_encVtx_s0 (X : Finset (Fin k)) (A : Finset (Fin m)) (q : PosGt F) (b : Bool) :
    mkS0 F q b ∈ encVtx F X A ↔ prefOr F X (prevPos F q) = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkS0]

lemma mem_encVtx_s1 (X : Finset (Fin k)) (A : Finset (Fin m)) (q : PosGt F) (b : Bool) :
    mkS1 F q b ∈ encVtx F X A ↔ ((!(prefOr F X (prevPos F q))) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkS1]

lemma mem_encVtx_s2 (X : Finset (Fin k)) (A : Finset (Fin m)) (q : PosGt F) (r : Fin 3) (b : Bool) :
    mkS2 F q r b ∈ encVtx F X A ↔ ((!(prefOr F X (prevPos F q))) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))) = b := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkS2]

lemma mem_encVtx_bon (X : Finset (Fin k)) (A : Finset (Fin m)) (q : PosGt F) (c : Fin 3) :
    mkBon F q c ∈ encVtx F X A ↔ bonPred (prefOr F X (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) c = true := by
  rw [encVtx, Finset.mem_filter]; simp [encVtxBool, mkBon]

def targetT : Nat :=
  (Finset.univ.sum (fun j : Fin k => dVar F j)) +
  m +
  4 * Fintype.card (Pos F) +
  7 * Fintype.card (PosGt F)

lemma card_pos_eq : Fintype.card (Pos F) = Finset.univ.sum (fun i : Fin m => (F i).length) := by
  simp [Pos]

lemma sum_occSet_card :
    Finset.univ.sum (fun j : Fin k => (occSet F j).card) = Fintype.card (Pos F) := by
  rw [← Finset.card_biUnion]
  · have heq : Finset.univ.biUnion (occSet F) = (Finset.univ : Finset (Pos F)) := by
      ext p; simp [occSet]
    rw [heq, Finset.card_univ]
  · intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma card_vtx_le :
    Fintype.card (Vtx F) ≤ 2 * k + 70 * m + 101 * Finset.univ.sum (fun i : Fin m => (F i).length) := by
  have hL : Fintype.card (Pos F) = Finset.univ.sum (fun i : Fin m => (F i).length) := card_pos_eq F
  have hgt : Fintype.card (PosGt F) ≤ Fintype.card (Pos F) := Fintype.card_subtype_le _
  have hemp : Fintype.card (EmptyCl F) ≤ m := by
    calc Fintype.card (EmptyCl F) ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
      _ = m := Fintype.card_fin m
  have hvar : Fintype.card (VarVtx F) = 2 * k + 4 * Fintype.card (Pos F) := by
    rw [Fintype.card_sigma]
    have h1 : (∑ j : Fin k, Fintype.card (Fin (dVar F j) × Bool)) =
        ∑ j : Fin k, (2 + 4 * (occSet F j).card) := by
      apply Finset.sum_congr rfl; intro j _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      dsimp only [dVar]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_occSet_card F]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  simp only [Vtx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hvar, ← hL]
  omega

lemma vtx_card_decomp (S : Finset (Vtx F)) :
    S.card =
      (Finset.univ.sum fun j : Fin k => (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ S).card) +
      (Finset.univ.sum fun i : Fin m => (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card) +
      (Finset.univ.filter fun e : EmptyCl F => mkSwPad F e ∈ S).card +
      (Finset.univ.sum fun p : Pos F => (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card) +
      (Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card) +
      (Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card) +
      (Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card) +
      (Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card) := by
  have h1 : S.card = ∑ u : Vtx F, if u ∈ S then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp
  rw [h1]
  simp only [Finset.card_filter]
  simp only [Vtx, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
    mkVar, mkSw, mkSwPad, mkPre, mkS0, mkS1, mkS2, mkBon, add_assoc]
  rfl

lemma encVtx_card (X : Finset (Fin k)) (A : Finset (Fin m)) :
    (encVtx F X A).card = targetT F := by
  let C := encVtx F X A
  rw [vtx_card_decomp F C]
  have hvar : ∀ j : Fin k, (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ C).card = dVar F j := by
    intro j
    have heq : (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ C) =
        Finset.univ.filter (fun x : Fin (dVar F j) × Bool => x.2 = decide (j ∈ X)) := by
      ext ⟨r, b⟩; simp [C, mem_encVtx_var, eq_comm]
    rw [heq]; exact wire_val_card (dVar F j) (decide (j ∈ X))
  have hsw : ∀ i : Fin m, (Finset.univ.filter fun b : Bool => mkSw F i b ∈ C).card = 1 := by
    intro i
    have heq : (Finset.univ.filter fun b : Bool => mkSw F i b ∈ C) = {decide (i ∈ A)} := by
      ext b; simp [C, mem_encVtx_sw, eq_comm]
    rw [heq]; simp
  have hpad : (Finset.univ.filter fun e : EmptyCl F => mkSwPad F e ∈ C).card = 0 := by
    simp [C, mem_encVtx_swPad]
  have hpre : ∀ p : Pos F, (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ C).card = 4 := by
    intro p
    have heq : (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ C) =
        Finset.univ.filter (fun x : Fin 4 × Bool => x.2 = prefOr F X p) := by
      ext ⟨r, b⟩; simp [C, mem_encVtx_pre, eq_comm]
    rw [heq]; exact wire_val_card 4 (prefOr F X p)
  have hs0 : ∀ q : PosGt F, (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ C).card = 1 := by
    intro q
    have heq : (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ C) = {prefOr F X (prevPos F q)} := by
      ext b; simp [C, mem_encVtx_s0, eq_comm]
    rw [heq]; simp
  have hs1 : ∀ q : PosGt F, (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ C).card = 1 := by
    intro q
    let val := (!(prefOr F X (prevPos F q))) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)
    have heq : (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ C) = {val} := by
      ext b; simp [C, mem_encVtx_s1, val, eq_comm]
    rw [heq]; simp
  have hs2 : ∀ q : PosGt F, (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ C).card = 3 := by
    intro q
    let val := (!(prefOr F X (prevPos F q))) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))
    have heq : (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ C) =
        Finset.univ.filter (fun x : Fin 3 × Bool => x.2 = val) := by
      ext ⟨r, b⟩; simp [C, mem_encVtx_s2, val, eq_comm]
    rw [heq]; exact wire_val_card 3 val
  have hbon : ∀ q : PosGt F, (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ C).card = 2 := by
    intro q
    have heq : (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ C) =
        Finset.univ.filter (fun c : Fin 3 => bonPred (prefOr F X (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) c = true) := by
      ext c; simp [C, mem_encVtx_bon]
    rw [heq]
    exact bon_card2_bool (prefOr F X (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1))
  simp only [hvar, hsw, hpad, hpre, hs0, hs1, hs2, hbon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  unfold targetT
  ring

lemma encVtx_covers (X : Finset (Fin k)) (A : Finset (Fin m))
    (hsat : ∀ i ∈ A, ∃ lit ∈ F i, decide (lit.1 ∈ X) = lit.2) :
    ∀ u v : Vtx F, adj F u v → u ∈ encVtx F X A ∨ v ∈ encVtx F X A := by
  have hdir : ∀ u v : Vtx F, DirEdge F u v → u ∈ encVtx F X A ∨ v ∈ encVtx F X A := by
    intro u v h
    cases h with
    | var j r1 b1 r2 b2 hw =>
      have h1 := wire_val_covers (decide (j ∈ X)) (r1, b1) (r2, b2) (Or.inl hw)
      simpa [mem_encVtx_var, eq_comm] using h1
    | sw i =>
      rw [mem_encVtx_sw, mem_encVtx_sw]; cases decide (i ∈ A) <;> simp
    | swPad e =>
      left; rw [mem_encVtx_sw, decide_eq_false_iff_not]
      intro hiA
      obtain ⟨lit, hmem, _⟩ := hsat e.1 hiA
      have := List.length_pos_of_mem hmem
      have := e.2; omega
    | swLast i hi =>
      rw [mem_encVtx_sw, mem_encVtx_pre]
      by_cases hiA : i ∈ A
      · right; exact (prefOr_last_iff F X i hi).mpr (hsat i hiA)
      · left; simp [hiA]
    | pre p r1 b1 r2 b2 hw =>
      have h1 := wire_val_covers (prefOr F X p) (r1, b1) (r2, b2) (Or.inl hw)
      simpa [mem_encVtx_pre, eq_comm] using h1
    | initA p hp0 =>
      rw [mem_encVtx_var, mem_encVtx_pre, prefOr_zero F X p hp0]
      cases decide (varOf F p ∈ X) <;> cases polOf F p <;> decide
    | initB p hp0 =>
      rw [mem_encVtx_var, mem_encVtx_pre, prefOr_zero F X p hp0]
      cases decide (varOf F p ∈ X) <;> cases polOf F p <;> decide
    | s0 q =>
      rw [mem_encVtx_s0, mem_encVtx_s0]; cases prefOr F X (prevPos F q) <;> simp
    | s1 q =>
      rw [mem_encVtx_s1, mem_encVtx_s1]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | s2 q r1 b1 r2 b2 hw =>
      have h1 := wire_val_covers ((!(prefOr F X (prevPos F q))) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1)))
        (r1, b1) (r2, b2) (Or.inl hw)
      simpa [mem_encVtx_s2, eq_comm] using h1
    | bon q c1 c2 hne =>
      rw [mem_encVtx_bon, mem_encVtx_bon]
      exact bon_cov_bool (prefOr F X (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) c1 c2 hne
    | orA q =>
      rw [mem_encVtx_pre, mem_encVtx_pre, prefOr_succ F X q]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | orB q =>
      rw [mem_encVtx_var, mem_encVtx_pre, prefOr_succ F X q]
      cases prefOr F X (prevPos F q) <;> cases decide (varOf F q.1 ∈ X) <;> cases polOf F q.1 <;> decide
    | s0A q =>
      rw [mem_encVtx_s0, mem_encVtx_pre]
      cases prefOr F X (prevPos F q) <;> decide
    | s1A q =>
      rw [mem_encVtx_s1, mem_encVtx_pre]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | s1B q =>
      rw [mem_encVtx_s1, mem_encVtx_var]
      cases prefOr F X (prevPos F q) <;> cases decide (varOf F q.1 ∈ X) <;> cases polOf F q.1 <;> decide
    | s2A q =>
      rw [mem_encVtx_s2, mem_encVtx_pre]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | s2B q =>
      rw [mem_encVtx_s2, mem_encVtx_var]
      cases prefOr F X (prevPos F q) <;> cases decide (varOf F q.1 ∈ X) <;> cases polOf F q.1 <;> decide
    | s2Z q =>
      rw [mem_encVtx_s2, mem_encVtx_pre, prefOr_succ F X q]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | bon0 q =>
      rw [mem_encVtx_bon, mem_encVtx_s0]; simp only [bonPred, Fin.val_zero, ↓reduceIte]
      cases prefOr F X (prevPos F q) <;> decide
    | bon1 q =>
      rw [mem_encVtx_bon, mem_encVtx_s1]; simp only [bonPred, Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
    | bon2 q =>
      rw [mem_encVtx_bon, mem_encVtx_s2]; simp only [bonPred, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
  intro u v h
  rcases h with h | h
  · exact hdir u v h
  · exact (hdir v u h).symm

lemma cover_card_ge_targetT (S : Finset (Vtx F))
    (hcov : ∀ u v : Vtx F, adj F u v → u ∈ S ∨ v ∈ S) :
    targetT F ≤ S.card := by
  rw [vtx_card_decomp F S]
  have hvar : ∀ j : Fin k, dVar F j ≤ (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ S).card := by
    intro j
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.var j x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.var j y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsw : ∀ i : Fin m, 1 ≤ (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card := by
    intro i
    rcases hcov _ _ (Or.inl (DirEdge.sw i)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hpre : ∀ p : Pos F, 4 ≤ (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card := by
    intro p
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.pre p x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.pre p y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hs0 : ∀ q : PosGt F, 1 ≤ (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card := by
    intro q
    rcases hcov _ _ (Or.inl (DirEdge.s0 q)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hs1 : ∀ q : PosGt F, 1 ≤ (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card := by
    intro q
    rcases hcov _ _ (Or.inl (DirEdge.s1 q)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hs2 : ∀ q : PosGt F, 3 ≤ (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card := by
    intro q
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.s2 q x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.s2 q y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hbon : ∀ q : PosGt F, 2 ≤ (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card := by
    intro q
    apply triangle_cover_card_ge
    intro c1 c2 hne
    rcases hcov _ _ (Or.inl (DirEdge.bon q c1 c2 hne)) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hvar j
  have s2 : m ≤ Finset.univ.sum fun i : Fin m => (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hsw i
  have s3 : 4 * Fintype.card (Pos F) ≤ Finset.univ.sum fun p : Pos F => (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card := by
    calc 4 * Fintype.card (Pos F) = ∑ _p : Pos F, 4 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p _ => hpre p
  have s4 : Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card := by
    calc Fintype.card (PosGt F) = ∑ _q : PosGt F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs0 q
  have s5 : Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card := by
    calc Fintype.card (PosGt F) = ∑ _q : PosGt F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs1 q
  have s6 : 3 * Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card := by
    calc 3 * Fintype.card (PosGt F) = ∑ _q : PosGt F, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs2 q
  have s7 : 2 * Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card := by
    calc 2 * Fintype.card (PosGt F) = ∑ _q : PosGt F, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => hbon q
  unfold targetT
  omega

lemma eq_of_sum_le_eq {ι : Type*} (s : Finset ι) (f g : ι → Nat)
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∑ i ∈ s, g i = ∑ i ∈ s, f i) :
    ∀ i ∈ s, g i = f i := by
  intro i hi
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) (Ne.symm hne)
  have hsum_lt : ∑ j ∈ s, f j < ∑ j ∈ s, g j := Finset.sum_lt_sum hle ⟨i, hi, hlt⟩
  omega

lemma min_cover_eq_encVtx (S : Finset (Vtx F))
    (hcov : ∀ u v : Vtx F, adj F u v → u ∈ S ∨ v ∈ S) (hcard : S.card = targetT F) :
    ∃ X A, (∀ i ∈ A, ∃ lit ∈ F i, decide (lit.1 ∈ X) = lit.2) ∧ S = encVtx F X A := by
  have hdecomp := vtx_card_decomp F S
  have hvar_ge : ∀ j : Fin k, dVar F j ≤ (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ S).card := by
    intro j
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.var j x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.var j y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsw_ge : ∀ i : Fin m, 1 ≤ (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card := by
    intro i
    rcases hcov _ _ (Or.inl (DirEdge.sw i)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hpre_ge : ∀ p : Pos F, 4 ≤ (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card := by
    intro p
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.pre p x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.pre p y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hs0_ge : ∀ q : PosGt F, 1 ≤ (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card := by
    intro q
    rcases hcov _ _ (Or.inl (DirEdge.s0 q)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hs1_ge : ∀ q : PosGt F, 1 ≤ (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card := by
    intro q
    rcases hcov _ _ (Or.inl (DirEdge.s1 q)) with h | h
    · exact Finset.card_pos.mpr ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Finset.card_pos.mpr ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hs2_ge : ∀ q : PosGt F, 3 ≤ (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card := by
    intro q
    apply wire_cover_card_ge
    intro x y hxy
    rcases hxy with hxy | hxy
    · rcases hcov _ _ (Or.inl (DirEdge.s2 q x.1 x.2 y.1 y.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rcases hcov _ _ (Or.inr (DirEdge.s2 q y.1 y.2 x.1 x.2 hxy)) with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hbon_ge : ∀ q : PosGt F, 2 ≤ (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card := by
    intro q
    apply triangle_cover_card_ge
    intro c1 c2 hne
    rcases hcov _ _ (Or.inl (DirEdge.bon q c1 c2 hne)) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hvar_ge j
  have s2 : m ≤ Finset.univ.sum fun i : Fin m => (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hsw_ge i
  have s3 : 4 * Fintype.card (Pos F) ≤ Finset.univ.sum fun p : Pos F => (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card := by
    calc 4 * Fintype.card (Pos F) = ∑ _p : Pos F, 4 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p _ => hpre_ge p
  have s4 : Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card := by
    calc Fintype.card (PosGt F) = ∑ _q : PosGt F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs0_ge q
  have s5 : Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card := by
    calc Fintype.card (PosGt F) = ∑ _q : PosGt F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs1_ge q
  have s6 : 3 * Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card := by
    calc 3 * Fintype.card (PosGt F) = ∑ _q : PosGt F, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => hs2_ge q
  have s7 : 2 * Fintype.card (PosGt F) ≤ Finset.univ.sum fun q : PosGt F => (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card := by
    calc 2 * Fintype.card (PosGt F) = ∑ _q : PosGt F, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => hbon_ge q
  rw [hcard] at hdecomp
  unfold targetT at hdecomp
  have hvar_eq : ∀ j : Fin k, (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ S).card = dVar F j :=
    fun j => eq_of_sum_le_eq Finset.univ _ _ (fun j' _ => hvar_ge j') (by omega) j (Finset.mem_univ j)
  have hsw_eq : ∀ i : Fin m, (Finset.univ.filter fun b : Bool => mkSw F i b ∈ S).card = 1 :=
    fun i => eq_of_sum_le_eq Finset.univ (fun _ => 1) _ (fun i' _ => hsw_ge i') (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega) i (Finset.mem_univ i)
  have hpad_eq : (Finset.univ.filter fun e : EmptyCl F => mkSwPad F e ∈ S).card = 0 := by omega
  have hpre_eq : ∀ p : Pos F, (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S).card = 4 :=
    fun p => eq_of_sum_le_eq Finset.univ (fun _ => 4) _ (fun p' _ => hpre_ge p') (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; omega) p (Finset.mem_univ p)
  have hs0_eq : ∀ q : PosGt F, (Finset.univ.filter fun b : Bool => mkS0 F q b ∈ S).card = 1 :=
    fun q => eq_of_sum_le_eq Finset.univ (fun _ => 1) _ (fun q' _ => hs0_ge q') (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; omega) q (Finset.mem_univ q)
  have hs1_eq : ∀ q : PosGt F, (Finset.univ.filter fun b : Bool => mkS1 F q b ∈ S).card = 1 :=
    fun q => eq_of_sum_le_eq Finset.univ (fun _ => 1) _ (fun q' _ => hs1_ge q') (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]; omega) q (Finset.mem_univ q)
  have hs2_eq : ∀ q : PosGt F, (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S).card = 3 :=
    fun q => eq_of_sum_le_eq Finset.univ (fun _ => 3) _ (fun q' _ => hs2_ge q') (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; omega) q (Finset.mem_univ q)
  have hbon_eq : ∀ q : PosGt F, (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S).card = 2 :=
    fun q => eq_of_sum_le_eq Finset.univ (fun _ => 2) _ (fun q' _ => hbon_ge q') (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; omega) q (Finset.mem_univ q)
  have hvar_val : ∀ j : Fin k, ∃ val : Bool, ∀ r b, mkVar F j r b ∈ S ↔ b = val := by
    intro j
    obtain ⟨val, hval⟩ := wire_cover_eq_val (by dsimp [dVar]; omega) (Finset.univ.filter fun x : Fin (dVar F j) × Bool => mkVar F j x.1 x.2 ∈ S)
      (fun x y hxy => by
        rcases hxy with hxy | hxy
        · rcases hcov _ _ (Or.inl (DirEdge.var j x.1 x.2 y.1 y.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · rcases hcov _ _ (Or.inr (DirEdge.var j y.1 y.2 x.1 x.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hvar_eq j)
    exact ⟨val, fun r b => by simpa using hval r b⟩
  have hbool_card1 : ∀ (P : Bool → Prop) [DecidablePred P], (Finset.univ.filter P).card = 1 → ∃ val : Bool, ∀ b, P b ↔ b = val := by
    intro P _ hc
    by_cases ht : P true
    · refine ⟨true, fun b => ?_⟩
      cases b
      · simp only [Bool.false_eq_true, iff_false]
        intro hf
        have : Finset.univ.filter P = Finset.univ := by ext x; cases x <;> simp [ht, hf]
        rw [this] at hc; simp at hc
      · simp [ht]
    · have hf : P false := by
        by_contra hnf
        have : Finset.univ.filter P = ∅ := by ext x; cases x <;> simp [ht, hnf]
        rw [this] at hc; simp at hc
      refine ⟨false, fun b => ?_⟩
      cases b <;> simp [ht, hf]
  have hsw_val : ∀ i : Fin m, ∃ val : Bool, ∀ b, mkSw F i b ∈ S ↔ b = val :=
    fun i => hbool_card1 _ (hsw_eq i)
  have hpre_val : ∀ p : Pos F, ∃ val : Bool, ∀ r b, mkPre F p r b ∈ S ↔ b = val := by
    intro p
    obtain ⟨val, hval⟩ := wire_cover_eq_val (by omega) (Finset.univ.filter fun x : Fin 4 × Bool => mkPre F p x.1 x.2 ∈ S)
      (fun x y hxy => by
        rcases hxy with hxy | hxy
        · rcases hcov _ _ (Or.inl (DirEdge.pre p x.1 x.2 y.1 y.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · rcases hcov _ _ (Or.inr (DirEdge.pre p y.1 y.2 x.1 x.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hpre_eq p)
    exact ⟨val, fun r b => by simpa using hval r b⟩
  have hs0_val : ∀ q : PosGt F, ∃ val : Bool, ∀ b, mkS0 F q b ∈ S ↔ b = val :=
    fun q => hbool_card1 _ (hs0_eq q)
  have hs1_val : ∀ q : PosGt F, ∃ val : Bool, ∀ b, mkS1 F q b ∈ S ↔ b = val :=
    fun q => hbool_card1 _ (hs1_eq q)
  have hs2_val : ∀ q : PosGt F, ∃ val : Bool, ∀ r b, mkS2 F q r b ∈ S ↔ b = val := by
    intro q
    obtain ⟨val, hval⟩ := wire_cover_eq_val (by omega) (Finset.univ.filter fun x : Fin 3 × Bool => mkS2 F q x.1 x.2 ∈ S)
      (fun x y hxy => by
        rcases hxy with hxy | hxy
        · rcases hcov _ _ (Or.inl (DirEdge.s2 q x.1 x.2 y.1 y.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · rcases hcov _ _ (Or.inr (DirEdge.s2 q y.1 y.2 x.1 x.2 hxy)) with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hs2_eq q)
    exact ⟨val, fun r b => by simpa using hval r b⟩
  choose vVar hvVar using hvar_val
  choose vSw hvSw using hsw_val
  choose vPre hvPre using hpre_val
  choose vS0 hvS0 using hs0_val
  choose vS1 hvS1 using hs1_val
  choose vS2 hvS2 using hs2_val
  have hpad_not : ∀ e : EmptyCl F, mkSwPad F e ∉ S := by
    intro e he
    have hpos : 0 < (Finset.univ.filter fun e' : EmptyCl F => mkSwPad F e' ∈ S).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    omega
  let X : Finset (Fin k) := Finset.univ.filter (fun j => vVar j = true)
  let A : Finset (Fin m) := Finset.univ.filter (fun i => vSw i = true)
  have hvVar_eq : ∀ j, vVar j = decide (j ∈ X) := by
    intro j; cases h : vVar j <;> simp [X, h]
  have hvSw_eq : ∀ i, vSw i = decide (i ∈ A) := by
    intro i; cases h : vSw i <;> simp [A, h]
  have hvPre_zero : ∀ p : Pos F, p.2.val = 0 → vPre p = prefOr F X p := by
    intro p hp0
    have h1 := hcov _ _ (Or.inl (DirEdge.initA p hp0))
    have h2 := hcov _ _ (Or.inl (DirEdge.initB p hp0))
    rw [hvVar, hvPre, hvVar_eq] at h1 h2
    rw [prefOr_zero F X p hp0]
    exact init_bool (decide (varOf F p ∈ X)) (polOf F p) (vPre p) h1 h2
  have hgate : ∀ q : PosGt F,
      vPre q.1 = (vPre (prevPos F q) || decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) ∧
      vS0 q = vPre (prevPos F q) ∧
      vS1 q = (!(vPre (prevPos F q)) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) ∧
      vS2 q = (!(vPre (prevPos F q)) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))) ∧
      ∀ c : Fin 3, mkBon F q c ∈ S ↔
        (match c.val with
         | 0 => vPre (prevPos F q) = false
         | 1 => (!(vPre (prevPos F q)) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) = false
         | _ => (!(vPre (prevPos F q)) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))) = false) := by
    intro q
    have ha_z := hcov _ _ (Or.inl (DirEdge.orA q))
    have hb_z := hcov _ _ (Or.inl (DirEdge.orB q))
    have hs0_a := hcov _ _ (Or.inl (DirEdge.s0A q))
    have hs1_a := hcov _ _ (Or.inl (DirEdge.s1A q))
    have hs1_b := hcov _ _ (Or.inl (DirEdge.s1B q))
    have hs2_a := hcov _ _ (Or.inl (DirEdge.s2A q))
    have hs2_b := hcov _ _ (Or.inl (DirEdge.s2B q))
    have hs2_z := hcov _ _ (Or.inl (DirEdge.s2Z q))
    have hb0 := hcov _ _ (Or.inl (DirEdge.bon0 q))
    have hb1 := hcov _ _ (Or.inl (DirEdge.bon1 q))
    have hb2 := hcov _ _ (Or.inl (DirEdge.bon2 q))
    rw [hvPre, hvPre] at ha_z
    rw [hvVar, hvPre, hvVar_eq] at hb_z
    rw [hvS0, hvPre] at hs0_a
    rw [hvS1, hvPre] at hs1_a
    rw [hvS1, hvVar, hvVar_eq] at hs1_b
    rw [hvS2, hvPre] at hs2_a
    rw [hvS2, hvVar, hvVar_eq] at hs2_b
    rw [hvS2, hvPre] at hs2_z
    rw [hvS0] at hb0
    rw [hvS1] at hb1
    rw [hvS2] at hb2
    obtain ⟨c0, hc0⟩ := triangle_cover_exists_notMem (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S) (hbon_eq q)
    have hc0' : mkBon F q c0 ∉ S := by simpa using hc0
    have hsome : vS0 q = true ∨ vS1 q = true ∨ vS2 q = true := by
      rcases c0 with ⟨cv, hcv⟩
      have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; rcases hb0 with h | h; exact absurd h hc0'; exact h.symm
      · right; left; rcases hb1 with h | h; exact absurd h hc0'; exact h.symm
      · right; right; rcases hb2 with h | h; exact absurd h hc0'; exact h.symm
    have hvals : vPre q.1 = (vPre (prevPos F q) || decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) ∧
        vS0 q = vPre (prevPos F q) ∧
        vS1 q = (!(vPre (prevPos F q)) && decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) ∧
        vS2 q = (!(vPre (prevPos F q)) && !(decide (decide (varOf F q.1 ∈ X) = polOf F q.1))) := by
      have hlit_eq : ∀ x pol : Bool, (((!pol) = x) ↔ (decide (x = pol) = false)) ∧ ((pol = x) ↔ (decide (x = pol) = true)) := by
        decide
      have hb_z' : decide (decide (varOf F q.1 ∈ X) = polOf F q.1) = false ∨ vPre q.1 = true := by
        rcases hb_z with h | h
        · left; exact (hlit_eq _ _).1.mp h
        · right; exact h.symm
      have hs1_b' : vS1 q = false ∨ decide (decide (varOf F q.1 ∈ X) = polOf F q.1) = true := by
        rcases hs1_b with h | h
        · left; exact h.symm
        · right; exact (hlit_eq _ _).2.mp h
      have hs2_b' : vS2 q = false ∨ decide (decide (varOf F q.1 ∈ X) = polOf F q.1) = false := by
        rcases hs2_b with h | h
        · left; exact h.symm
        · right; exact (hlit_eq _ _).1.mp h
      exact or_gate_bool (vPre (prevPos F q)) (decide (decide (varOf F q.1 ∈ X) = polOf F q.1)) (vPre q.1) (vS0 q) (vS1 q) (vS2 q)
        (ha_z.imp Eq.symm Eq.symm) hb_z' (hs0_a.imp Eq.symm Eq.symm) (hs1_a.imp Eq.symm Eq.symm) hs1_b'
        (hs2_a.imp Eq.symm Eq.symm) hs2_b' (hs2_z.imp Eq.symm Eq.symm) hsome
    refine ⟨hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2, ?_⟩
    have hbon_mem : ∀ c : Fin 3, mkBon F q c ∈ S ↔
        (match c.val with
         | 0 => vS0 q = false
         | 1 => vS1 q = false
         | _ => vS2 q = false) := by
      have huniq : (vS0 q = true ∧ vS1 q = false ∧ vS2 q = false) ∨
          (vS0 q = false ∧ vS1 q = true ∧ vS2 q = false) ∨
          (vS0 q = false ∧ vS1 q = false ∧ vS2 q = true) := by
        rw [hvals.2.1, hvals.2.2.1, hvals.2.2.2]
        cases vPre (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide
      have hcard2 := hbon_eq q
      rcases huniq with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have h1m : mkBon F q 1 ∈ S := by rcases hb1 with h | h; exact h; rw [h1] at h; exact absurd h (by decide)
        have h2m : mkBon F q 2 ∈ S := by rcases hb2 with h | h; exact h; rw [h2] at h; exact absurd h (by decide)
        have h0n : mkBon F q 0 ∉ S := by
          intro h0m
          have : (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S) = Finset.univ := by
            ext c; fin_cases c <;> simp [h0m, h1m, h2m]
          rw [this] at hcard2; simp at hcard2
        intro c; fin_cases c <;> simp [h0, h1, h2, h0n, h1m, h2m]
      · have h0m : mkBon F q 0 ∈ S := by rcases hb0 with h | h; exact h; rw [h0] at h; exact absurd h (by decide)
        have h2m : mkBon F q 2 ∈ S := by rcases hb2 with h | h; exact h; rw [h2] at h; exact absurd h (by decide)
        have h1n : mkBon F q 1 ∉ S := by
          intro h1m
          have : (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S) = Finset.univ := by
            ext c; fin_cases c <;> simp [h0m, h1m, h2m]
          rw [this] at hcard2; simp at hcard2
        intro c; fin_cases c <;> simp [h0, h1, h2, h0m, h1n, h2m]
      · have h0m : mkBon F q 0 ∈ S := by rcases hb0 with h | h; exact h; rw [h0] at h; exact absurd h (by decide)
        have h1m : mkBon F q 1 ∈ S := by rcases hb1 with h | h; exact h; rw [h1] at h; exact absurd h (by decide)
        have h2n : mkBon F q 2 ∉ S := by
          intro h2m
          have : (Finset.univ.filter fun c : Fin 3 => mkBon F q c ∈ S) = Finset.univ := by
            ext c; fin_cases c <;> simp [h0m, h1m, h2m]
          rw [this] at hcard2; simp at hcard2
        intro c; fin_cases c <;> simp [h0, h1, h2, h0m, h1m, h2n]
    intro c
    rw [hbon_mem c, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
  have hvPre_eq : ∀ p : Pos F, vPre p = prefOr F X p := by
    rintro ⟨i, ⟨r, hr⟩⟩
    induction r with
    | zero => exact hvPre_zero ⟨i, ⟨0, hr⟩⟩ rfl
    | succ r' ih =>
      let q : PosGt F := ⟨⟨i, ⟨r' + 1, hr⟩⟩, Nat.succ_pos r'⟩
      have h1 := (hgate q).1
      have hprev : prevPos F q = ⟨i, ⟨r', by omega⟩⟩ := rfl
      rw [hprev, ih (by omega)] at h1
      rw [prefOr_succ F X q, hprev]
      exact h1
  have hsat : ∀ i ∈ A, ∃ lit ∈ F i, decide (lit.1 ∈ X) = lit.2 := by
    intro i hiA
    have hswT : vSw i = true := (Finset.mem_filter.mp hiA).2
    by_cases h0 : (F i).length = 0
    · exfalso
      have he := hcov _ _ (Or.inl (DirEdge.swPad ⟨i, h0⟩))
      rcases he with h | h
      · rw [hvSw, hswT] at h; exact absurd h (by decide)
      · exact hpad_not ⟨i, h0⟩ h
    · have hi : 0 < (F i).length := by omega
      have he := hcov _ _ (Or.inl (DirEdge.swLast i hi))
      rw [hvSw, hvPre, hswT, hvPre_eq] at he
      rcases he with h | h
      · exact absurd h (by decide)
      · exact (prefOr_last_iff F X i hi).mp h.symm
  refine ⟨X, A, hsat, ?_⟩
  ext u
  rcases u with ⟨j, r, b⟩ | ⟨i, b⟩ | e | ⟨p, r, b⟩ | ⟨q, b⟩ | ⟨q, b⟩ | ⟨q, r, b⟩ | ⟨q, c⟩
  · change mkVar F j r b ∈ S ↔ mkVar F j r b ∈ encVtx F X A
    rw [mem_encVtx_var, hvVar, hvVar_eq, eq_comm]
  · change mkSw F i b ∈ S ↔ mkSw F i b ∈ encVtx F X A
    rw [mem_encVtx_sw, hvSw, hvSw_eq, eq_comm]
  · change mkSwPad F e ∈ S ↔ mkSwPad F e ∈ encVtx F X A
    rw [mem_encVtx_swPad]; simp [hpad_not e]
  · change mkPre F p r b ∈ S ↔ mkPre F p r b ∈ encVtx F X A
    rw [mem_encVtx_pre, hvPre, hvPre_eq, eq_comm]
  · change mkS0 F q b ∈ S ↔ mkS0 F q b ∈ encVtx F X A
    rw [mem_encVtx_s0, hvS0, (hgate q).2.1, hvPre_eq, eq_comm]
  · change mkS1 F q b ∈ S ↔ mkS1 F q b ∈ encVtx F X A
    rw [mem_encVtx_s1, hvS1, (hgate q).2.2.1, hvPre_eq, eq_comm]
  · change mkS2 F q r b ∈ S ↔ mkS2 F q r b ∈ encVtx F X A
    rw [mem_encVtx_s2, hvS2, (hgate q).2.2.2.1, hvPre_eq, eq_comm]
  · have hb := (hgate q).2.2.2.2 c
    rw [hvPre_eq] at hb
    change mkBon F q c ∈ S ↔ mkBon F q c ∈ encVtx F X A
    rw [mem_encVtx_bon, hb]
    fin_cases c <;> simp only [bonPred] <;>
      cases prefOr F X (prevPos F q) <;> cases decide (decide (varOf F q.1 ∈ X) = polOf F q.1) <;> decide

lemma dVar_pos (j : Fin k) : 0 < dVar F j := by
  dsimp [dVar]; omega

lemma main_thm :
    let L := Finset.univ.sum (fun i : Fin m => (F i).length)
    let sat := fun (X : Finset (Fin k)) (A : Finset (Fin m)) =>
      ∀ i ∈ A, ∃ lit ∈ F i, decide (lit.1 ∈ X) = lit.2
    ∃ (N t : Nat) (G : Finset (Fin N × Fin N))
      (bits : Fin k × Bool → Fin N) (switch : Fin m × Bool → Fin N)
      (enc : Finset (Fin k) → Finset (Fin m) → Finset (Fin N)),
      N ≤ 2*k+70*m+101*L ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ v : Fin N, (G.filter (fun e => e.1=v ∨ e.2=v)).card ≤ 3) ∧
      Function.Injective bits ∧ Function.Injective switch ∧ (∀ a b, bits a ≠ switch b) ∧
      (∀ X A j b, bits (j,b) ∈ enc X A ↔ decide (j ∈ X)=b) ∧
      (∀ X A i b, switch (i,b) ∈ enc X A ↔ decide (i ∈ A)=b) ∧
      let cover := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (∃ C, cover C ∧ C.card=t) ∧ (∀ C, cover C → t ≤ C.card) ∧
      ∀ C, (cover C ∧ C.card=t) ↔ ∃ X A, sat X A ∧ C=enc X A := by
  classical
  let N := Fintype.card (Vtx F)
  let e : Vtx F ≃ Fin N := Fintype.equivFin (Vtx F)
  let G : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2 ∧ adj F (e.symm p.1) (e.symm p.2))
  let bits : Fin k × Bool → Fin N := fun jb => e (mkVar F jb.1 ⟨0, dVar_pos F jb.1⟩ jb.2)
  let switch : Fin m × Bool → Fin N := fun ib => e (mkSw F ib.1 ib.2)
  let enc : Finset (Fin k) → Finset (Fin m) → Finset (Fin N) := fun X A => (encVtx F X A).image e
  have hcover_iff : ∀ C : Finset (Fin N),
      (∀ ed ∈ G, ed.1 ∈ C ∨ ed.2 ∈ C) ↔
      (∀ u v : Vtx F, adj F u v → u ∈ C.image e.symm ∨ v ∈ C.image e.symm) := by
    intro C
    constructor
    · intro hC u v huv
      have hne : e u ≠ e v := fun h => adj_irrefl F u (e.injective h ▸ huv)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hed : (e u, e v) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using huv⟩
        rcases hC _ hed with h | h
        · exact Or.inl (Finset.mem_image.mpr ⟨e u, h, e.symm_apply_apply u⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨e v, h, e.symm_apply_apply v⟩)
      · have hed : (e v, e u) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by simpa using adj_symm F huv⟩
        rcases hC _ hed with h | h
        · exact Or.inr (Finset.mem_image.mpr ⟨e v, h, e.symm_apply_apply v⟩)
        · exact Or.inl (Finset.mem_image.mpr ⟨e u, h, e.symm_apply_apply u⟩)
    · intro hC ed hed
      obtain ⟨_, _, hadj⟩ := Finset.mem_filter.mp hed
      rcases hC _ _ hadj with h | h
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
        left; have := e.symm.injective hxe; subst this; exact hx
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
        right; have := e.symm.injective hxe; subst this; exact hx
  refine ⟨N, targetT F, G, bits, switch, enc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact card_vtx_le F
  · intro ed hed; exact (Finset.mem_filter.mp hed).2.1
  · intro v
    let other : Fin N × Fin N → Vtx F := fun ed => if ed.1 = v then e.symm ed.2 else e.symm ed.1
    have hinj : Set.InjOn other (G.filter (fun ed => ed.1 = v ∨ ed.2 = v) : Set (Fin N × Fin N)) := by
      intro ed1 h1 ed2 h2 heq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hlt1 : ed1.1 < ed1.2 := (Finset.mem_filter.mp h1'.1).2.1
      have hlt2 : ed2.1 < ed2.2 := (Finset.mem_filter.mp h2'.1).2.1
      dsimp only [other] at heq
      rcases h1'.2 with h1l | h1r <;> rcases h2'.2 with h2l | h2r
      · simp only [h1l, h2l, ↓reduceIte] at heq
        exact Prod.ext (h1l.trans h2l.symm) (e.symm.injective heq)
      · have h2ne : ed2.1 ≠ v := ne_of_lt (h2r ▸ hlt2)
        simp only [h1l, h2ne, ↓reduceIte] at heq
        have h12 : ed1.2 = ed2.1 := e.symm.injective heq
        exact absurd (lt_trans (h1l ▸ hlt1) (h12 ▸ hlt2)) (by rw [h2r]; exact lt_irrefl v)
      · have h1ne : ed1.1 ≠ v := ne_of_lt (h1r ▸ hlt1)
        simp only [h1ne, h2l, ↓reduceIte] at heq
        have h12 : ed1.1 = ed2.2 := e.symm.injective heq
        exact absurd (lt_trans (h2l ▸ hlt2) (h12 ▸ hlt1)) (by rw [h1r]; exact lt_irrefl v)
      · have h1ne : ed1.1 ≠ v := ne_of_lt (h1r ▸ hlt1)
        have h2ne : ed2.1 ≠ v := ne_of_lt (h2r ▸ hlt2)
        simp only [h1ne, h2ne, ↓reduceIte] at heq
        exact Prod.ext (e.symm.injective heq) (h1r.trans h2r.symm)
    have hsub : (G.filter (fun ed => ed.1 = v ∨ ed.2 = v)).image other ⊆ (nbrs F (e.symm v)).toFinset := by
      intro w hw
      obtain ⟨ed, hed, rfl⟩ := Finset.mem_image.mp hw
      have hed' := Finset.mem_filter.mp hed
      have hadj : adj F (e.symm ed.1) (e.symm ed.2) := (Finset.mem_filter.mp hed'.1).2.2
      have hlt : ed.1 < ed.2 := (Finset.mem_filter.mp hed'.1).2.1
      rw [List.mem_toFinset]
      dsimp only [other]
      rcases hed'.2 with hl | hr
      · rw [if_pos hl, ← hl]; exact mem_nbrs_of_adj F hadj
      · rw [if_neg (ne_of_lt (hr ▸ hlt)), ← hr]; exact mem_nbrs_of_adj F (adj_symm F hadj)
    calc (G.filter (fun ed => ed.1 = v ∨ ed.2 = v)).card
        = ((G.filter (fun ed => ed.1 = v ∨ ed.2 = v)).image other).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (nbrs F (e.symm v)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (nbrs F (e.symm v)).length := List.toFinset_card_le _
      _ ≤ 3 := nbrs_length_le_three F (e.symm v)
  · intro a b hab
    have h1 := e.injective hab
    rcases a with ⟨j1, b1⟩; rcases b with ⟨j2, b2⟩
    simp only [mkVar, Sum.inl.injEq, Sigma.mk.injEq] at h1
    rcases h1 with ⟨rfl, h2⟩
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    exact Prod.ext rfl h3.2
  · intro a b hab
    have h1 := e.injective hab
    rcases a with ⟨i1, b1⟩; rcases b with ⟨i2, b2⟩
    simp only [mkSw, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  · intro a b hab
    have h1 := e.injective hab
    simp [mkVar, mkSw] at h1
  · intro X A j b
    simp only [enc, bits, Finset.mem_image, e.injective.eq_iff, exists_eq_right, mem_encVtx_var]
  · intro X A i b
    simp only [enc, switch, Finset.mem_image, e.injective.eq_iff, exists_eq_right, mem_encVtx_sw]
  · refine ⟨enc ∅ ∅, ?_, ?_⟩
    · dsimp only; rw [hcover_iff]
      have himg : (enc ∅ ∅).image e.symm = encVtx F ∅ ∅ := by
        ext u; simp only [enc, Finset.mem_image]
        constructor
        · rintro ⟨v, ⟨u', hu', rfl⟩, h⟩; rw [e.symm_apply_apply] at h; exact h ▸ hu'
        · intro hu; exact ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩
      rw [himg]
      exact encVtx_covers F ∅ ∅ (fun _ hi => False.elim (Finset.notMem_empty _ hi))
    · rw [Finset.card_image_of_injective _ e.injective, encVtx_card]
  · intro C hC
    have h1 := cover_card_ge_targetT F (C.image e.symm) ((hcover_iff C).mp hC)
    rwa [Finset.card_image_of_injective _ e.symm.injective] at h1
  · intro C
    constructor
    · rintro ⟨hC, hcard⟩
      have hcard' : (C.image e.symm).card = targetT F := by
        rw [Finset.card_image_of_injective _ e.symm.injective]; exact hcard
      obtain ⟨X, A, hsat, heq⟩ := min_cover_eq_encVtx F (C.image e.symm) ((hcover_iff C).mp hC) hcard'
      refine ⟨X, A, hsat, ?_⟩
      ext v
      have h1 : e.symm v ∈ C.image e.symm ↔ e.symm v ∈ encVtx F X A := by rw [heq]
      simp only [Finset.mem_image, e.symm.injective.eq_iff, exists_eq_right] at h1
      rw [h1]
      simp only [enc, Finset.mem_image]
      constructor
      · intro hv; exact ⟨e.symm v, hv, e.apply_symm_apply v⟩
      · rintro ⟨u, hu, rfl⟩; simpa using hu
    · rintro ⟨X, A, hsat, rfl⟩
      refine ⟨?_, ?_⟩
      · dsimp only; rw [hcover_iff]
        have himg : (enc X A).image e.symm = encVtx F X A := by
          ext u; simp only [enc, Finset.mem_image]
          constructor
          · rintro ⟨v, ⟨u', hu', rfl⟩, h⟩; rw [e.symm_apply_apply] at h; exact h ▸ hu'
          · intro hu; exact ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩
        rw [himg]
        exact encVtx_covers F X A hsat
      · rw [Finset.card_image_of_injective _ e.injective, encVtx_card]

end Construction

end PEqualNP.Outside.L_lib_1497_aux

theorem PEqualNP.Outside.L_lib_1497 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k m : Nat) (F : Fin m → List (Fin k × Bool)),
  let L := Finset.univ.sum (fun i : Fin m => (F i).length)
  let sat := fun (X : Finset (Fin k)) (A : Finset (Fin m)) =>
    ∀ i ∈ A, ∃ lit ∈ F i, decide (lit.1 ∈ X)=lit.2
  ∃ (N t : Nat) (G : Finset (Fin N × Fin N))
    (bits : Fin k × Bool → Fin N) (switch : Fin m × Bool → Fin N)
    (enc : Finset (Fin k) → Finset (Fin m) → Finset (Fin N)),
    N ≤ 2*k+70*m+101*L ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ v : Fin N, (G.filter (fun e => e.1=v ∨ e.2=v)).card ≤ 3) ∧
    Function.Injective bits ∧ Function.Injective switch ∧ (∀ a b, bits a ≠ switch b) ∧
    (∀ X A j b, bits (j,b) ∈ enc X A ↔ decide (j ∈ X)=b) ∧
    (∀ X A i b, switch (i,b) ∈ enc X A ↔ decide (i ∈ A)=b) ∧
    let cover := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∃ C, cover C ∧ C.card=t) ∧ (∀ C, cover C → t ≤ C.card) ∧
    ∀ C, (cover C ∧ C.card=t) ↔ ∃ X A, sat X A ∧ C=enc X A) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro k m F
  obtain ⟨N, t, G, bits, switch, enc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    PEqualNP.Outside.L_lib_1497_aux.main_thm F
  refine ⟨N, t, G, bits, switch, enc, h1, h2, ?_, h4, h5, h6, ?_, ?_, h9, h10, ?_⟩
  · intro v; convert h3 v using 2; ext ed; simp
  · intro X A j b
    convert h7 X A j b using 2
    exact congrArg (@decide (j ∈ X)) (Subsingleton.elim _ _)
  · intro X A i b
    convert h8 X A i b using 2
    exact congrArg (@decide (i ∈ A)) (Subsingleton.elim _ _)
  · intro C; rw [h11 C]; constructor <;> (rintro ⟨X, A, hsat, rfl⟩; refine ⟨X, A, fun i hi => ?_, rfl⟩; obtain ⟨lit, hmem, heq⟩ := hsat i hi; refine ⟨lit, hmem, ?_⟩; rw [← heq]; exact congrArg (@decide (lit.1 ∈ X)) (Subsingleton.elim _ _))
