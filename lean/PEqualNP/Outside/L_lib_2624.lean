import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_lib_2624_aux

-- The oriented meet/join argument follows the cover lattice formalized by TheoN70
-- for L-lib-1508 (upstream PR #62735). For nested pinned assignments the two
-- optimality inequalities give exact optimal covers at both lattice corners.
-- The successive differences and the induced hosts below preserve each block's
-- full price function and allocate pairwise disjoint sets of private vertices.

namespace K2624
noncomputable section

def Legal {V L R : Type} (E : Finset (L × (V ⊕ R))) (X : Finset V) (A : Finset L) (B : Finset R) : Prop :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i=>i∈X) (fun h=>h∈B)

def Cost {V L R : Type} (u : L→Nat) (v : V→Nat) (z : R→Nat) (X : Finset V) (A : Finset L) (B : Finset R) : Int :=
  ((A.sum u + X.sum v + B.sum z : Nat) : Int)

def Host (V L R : Type) (v : V→Nat) (price : Finset V→Int) : Prop :=
  ∃ (E : Finset (L × (V ⊕ R))) (u : L→Nat) (z : R→Nat) (c : Nat), ∀ X : Finset V,
    (∃ A B, Legal E X A B ∧ Cost u v z X A B = (c:Int)+price X) ∧
    ∀ A B, Legal E X A B → (c:Int)+price X ≤ Cost u v z X A B

abbrev Ports {b : Nat} (k : Fin b→Nat) := Sigma (fun j=>Fin (k j))
def row {b : Nat} {k : Fin b→Nat} (X : Finset (Ports k)) (j : Fin b) : Finset (Fin (k j)) :=
  Finset.univ.filter (fun i=> (⟨j,i⟩ : Ports k) ∈ X)
def Value {b : Nat} {k : Fin b→Nat} (x : (j : Fin b)→Fin (k j)→Nat) (p : Ports k) := x p.1 p.2
def Price {b : Nat} {k : Fin b→Nat} (f : (j : Fin b)→Finset (Fin (k j))→Int) (X : Finset (Ports k)) :=
  ∑ j, f j (row X j)
end
end K2624

namespace K2624
noncomputable section
def pre {b : Nat} (k : Fin b→Nat) (q : Nat) : Finset (Ports k) :=
  Finset.univ.filter (fun p=>p.1.val<q)
def splice {b : Nat} {k : Fin b→Nat} (j : Fin b) (X : Finset (Fin (k j))) : Finset (Ports k) :=
  pre k j.val ∪ X.image (Sigma.mk j)
def layerL {L : Type} [DecidableEq L] (A0 A1 : Finset L) := A0 \ A1
def layerR {R : Type} [DecidableEq R] (B0 B1 : Finset R) := B1 \ B0
end
end K2624

namespace K2624
noncomputable section
theorem map_back {V W : Type} (e : V ≃ W) (X : Finset W) :
    (X.map e.symm.toEmbedding).map e.toEmbedding = X := by
  ext i
  simp

theorem legal_map {V L R V' L' R' : Type} (ev : V ≃ V') (el : L ≃ L') (er : R ≃ R')
    (E : Finset (L × (V ⊕ R))) (X : Finset V) (A : Finset L) (B : Finset R) :
    Legal (E.map (el.prodCongr (ev.sumCongr er)).toEmbedding) (X.map ev.toEmbedding)
      (A.map el.toEmbedding) (B.map er.toEmbedding) ↔ Legal E X A B := by
  constructor
  · intro h a ha
    have ht := h ((el.prodCongr (ev.sumCongr er)) a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
    rcases a with ⟨i,j|j⟩ <;> simpa using ht
  · rintro h a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    have ht := h u hu
    rcases u with ⟨i,j|j⟩ <;> simpa using ht

theorem cost_map {V L R V' L' R' : Type} (ev : V ≃ V') (el : L ≃ L') (er : R ≃ R')
    (u : L → Nat) (v : V → Nat) (v' : V' → Nat) (z : R → Nat) (hv : ∀ a, v' (ev a) = v a)
    (X : Finset V) (A : Finset L) (B : Finset R) :
    Cost (fun a => u (el.symm a)) v' (fun b => z (er.symm b))
      (X.map ev.toEmbedding) (A.map el.toEmbedding) (B.map er.toEmbedding) = Cost u v z X A B := by
  simp [Cost,Finset.sum_map,hv]

theorem host_transport {V L R V' L' R' : Type} (ev : V ≃ V') (el : L ≃ L') (er : R ≃ R')
    {v : V→Nat} {v' : V'→Nat} {p : Finset V→Int} {p' : Finset V'→Int}
    (hv : ∀ a, v' (ev a) = v a) (hp : ∀ X, p' (X.map ev.toEmbedding) = p X)
    (h : Host V L R v p) : Host V' L' R' v' p' := by
  classical
  obtain ⟨E,u,z,c,H⟩ := h
  refine ⟨E.map (el.prodCongr (ev.sumCongr er)).toEmbedding,fun a=>u (el.symm a),fun b=>z (er.symm b),c,?_⟩
  intro Y
  let X := Y.map ev.symm.toEmbedding
  have hy : X.map ev.toEmbedding = Y := map_back ev Y
  rw [←hy,hp]
  obtain ⟨⟨A,B,ha,hc⟩,hmin⟩ := H X
  constructor
  · exact ⟨A.map el.toEmbedding,B.map er.toEmbedding,(legal_map ev el er E X A B).mpr ha,
       (cost_map ev el er u v v' z hv X A B).trans hc⟩
  · intro C D hlegal
    let C₀ := C.map el.symm.toEmbedding
    let D₀ := D.map er.symm.toEmbedding
    have hC : C₀.map el.toEmbedding = C := map_back el C
    have hD : D₀.map er.toEmbedding = D := map_back er D
    rw [←hC,←hD] at hlegal ⊢
    rw [cost_map ev el er u v v' z hv]
    exact hmin C₀ D₀ ((legal_map ev el er E X C₀ D₀).mp hlegal)
end
end K2624

namespace K2624
noncomputable section
variable {V L R : Type}
def Best (E : Finset (L × (V ⊕ R))) (u : L→Nat) (v : V→Nat) (z : R→Nat)
    (W : Finset V→Int) (X : Finset V) (A : Finset L) (B : Finset R) : Prop :=
  Legal E X A B ∧ Cost u v z X A B = W X

variable (E : Finset (L × (V ⊕ R))) (u : L→Nat) (v : V→Nat) (z : R→Nat)
    (W : Finset V→Int)
variable (hw : ∀ X, (∃ A B, Best E u v z W X A B) ∧
    ∀ A B, Legal E X A B → W X ≤ Cost u v z X A B)

include hw

private theorem lattice_best [DecidableEq L] [DecidableEq R]
    {X Y : Finset V} (xy : X ⊆ Y) {A C : Finset L} {B D : Finset R}
    (a : Best E u v z W X A B) (c : Best E u v z W Y C D) :
    Best E u v z W X (A ∪ C) (B ∩ D) ∧ Best E u v z W Y (A ∩ C) (B ∪ D) := by
  have m : Legal E X (A ∪ C) (B ∩ D) := by
    rintro ⟨i, j | j⟩ he
    · rcases a.1 _ he with ha|hh
      · exact Or.inl (Finset.mem_union_left _ ha)
      · exact Or.inr hh
    · rcases a.1 _ he with ha|hb
      · exact Or.inl (Finset.mem_union_left _ ha)
      rcases c.1 _ he with hc|hd
      · exact Or.inl (Finset.mem_union_right _ hc)
      · exact Or.inr (Finset.mem_inter.mpr ⟨hb,hd⟩)
  have j : Legal E Y (A ∩ C) (B ∪ D) := by
    rintro ⟨i, j | j⟩ he
    · rcases a.1 _ he with ha|hh
      · rcases c.1 _ he with hc|hs
        · exact Or.inl (Finset.mem_inter.mpr ⟨ha,hc⟩)
        · exact Or.inr hs
      · exact Or.inr (xy hh)
    · rcases a.1 _ he with ha|hb
      · rcases c.1 _ he with hc|hd
        · exact Or.inl (Finset.mem_inter.mpr ⟨ha,hc⟩)
        · exact Or.inr (Finset.mem_union_right _ hd)
      · exact Or.inr (Finset.mem_union_left _ hb)
  have sumEq : Cost u v z X (A ∪ C) (B ∩ D) + Cost u v z Y (A ∩ C) (B ∪ D) =
      Cost u v z X A B + Cost u v z Y C D := by
    have hl := Finset.sum_union_inter (s₁:=A) (s₂:=C) (f:=u)
    have hr := Finset.sum_union_inter (s₁:=B) (s₂:=D) (f:=z)
    change (A ∪ C).sum u + (A ∩ C).sum u = A.sum u + C.sum u at hl
    change (B ∪ D).sum z + (B ∩ D).sum z = B.sum z + D.sum z at hr
    simp only [Cost, Nat.cast_add]
    omega
  rw [a.2,c.2] at sumEq
  have hm := (hw X).2 _ _ m
  have hj := (hw Y).2 _ _ j
  exact ⟨⟨m,by omega⟩,⟨j,by omega⟩⟩

theorem chain_best (T : Nat→Finset V) (hT : Monotone T) :
    ∃ A : Nat→Finset L, ∃ B : Nat→Finset R, Antitone A ∧ Monotone B ∧
      ∀ q, Best E u v z W (T q) (A q) (B q) := by
  classical
  choose a b hb using fun q : Nat => (hw (T q)).1
  let s : Nat → Finset L × Finset R := fun q =>
    Nat.rec (a 0,b 0) (fun d prev => (prev.1 ∩ a (d+1),prev.2 ∪ b (d+1))) q
  refine ⟨fun q=>(s q).1,fun q=>(s q).2,?_,?_,?_⟩
  · exact antitone_nat_of_succ_le fun _=>Finset.inter_subset_left
  · exact monotone_nat_of_le_succ fun _=>Finset.subset_union_left
  · intro q
    induction q with
    | zero => exact hb 0
    | succ d ih =>
      exact (lattice_best E u v z W hw (hT (Nat.le_succ d)) ih (hb (d+1))).2

theorem sandwich_best {X0 X X1 : Finset V} (h0 : X0 ⊆ X) (h1 : X ⊆ X1)
    {A0 A1 : Finset L} {B0 B1 : Finset R}
    (hb0 : Best E u v z W X0 A0 B0) (hb1 : Best E u v z W X1 A1 B1)
    (hA : A1 ⊆ A0) (hB : B0 ⊆ B1) :
    ∃ A B, A1 ⊆ A ∧ A ⊆ A0 ∧ B0 ⊆ B ∧ B ⊆ B1 ∧ Best E u v z W X A B := by
  classical
  obtain ⟨a,b,hb⟩ := (hw X).1
  have lo := (lattice_best E u v z W hw h0 hb0 hb).2
  have mid := (lattice_best E u v z W hw h1 lo hb1).1
  exact ⟨_,_,Finset.subset_union_right,Finset.union_subset Finset.inter_subset_left hA,
    Finset.subset_inter Finset.subset_union_left hB,Finset.inter_subset_right,mid⟩
end
end K2624

namespace K2624
noncomputable section
variable {b : Nat} {k : Fin b → Nat}

theorem pre_mono : Monotone (pre k) := by
  intro a d h p hp
  simp only [pre,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
  omega

theorem splice_lower (j : Fin b) (X : Finset (Fin (k j))) :
    pre k j.val ⊆ splice j X := Finset.subset_union_left

theorem splice_upper (j : Fin b) (X : Finset (Fin (k j))) :
    splice j X ⊆ pre k (j.val+1) := by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  · exact pre_mono (Nat.le_succ _) h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    simp [pre]

theorem row_splice_same (j : Fin b) (X : Finset (Fin (k j))) :
    row (splice j X) j=X := by
  ext i
  simp [row,splice,pre]

theorem row_splice_ne (j t : Fin b) (ht : t ≠ j) (X : Finset (Fin (k j))) :
    row (splice j X) t=row (pre k j.val) t := by
  ext i
  simp [row,splice,pre,ht.symm]

theorem row_pre_same (j : Fin b) : row (pre k j.val) j=∅ := by
  ext i
  simp [row,pre]

theorem splice_price (f : (j : Fin b)→Finset (Fin (k j))→Int)
    (hf : ∀j,f j ∅=0) (j : Fin b) (X : Finset (Fin (k j))) :
    Price f (splice j X) = Price f (pre k j.val)+f j X := by
  classical
  unfold Price
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  conv_rhs => lhs; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [row_splice_same,row_pre_same,hf,zero_add,add_comm (f j X)]
  apply congrArg (· + f j X)
  apply Finset.sum_congr rfl
  intro t ht
  rw [row_splice_ne j t (Finset.mem_erase.mp ht).1]

theorem splice_sum (x : (j : Fin b)→Fin (k j)→Nat) (j : Fin b) (X : Finset (Fin (k j))) :
    (splice j X).sum (Value x) = (pre k j.val).sum (Value x)+X.sum (x j) := by
  have hd : Disjoint (pre k j.val) (X.image (Sigma.mk j)) := by
    rw [Finset.disjoint_left]
    intro q hq h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    simp [pre] at hq
  rw [splice,Finset.sum_union hd,Finset.sum_image (by
    rintro i _ i' _ e
    exact (Sigma.mk.inj_iff.mp e).2 |> eq_of_heq)]
  rfl

theorem budget_down {L : Type} [DecidableEq L] [Fintype L]
    (A : Nat→Finset L) (h : Antitone A) (b : Nat) :
    (∑ j : Fin b, (layerL (A j.val) (A (j.val+1))).card) ≤ Fintype.card L := by
  have aux (d:Nat) : (∑ j : Fin d, (layerL (A j.val) (A (j.val+1))).card) + (A d).card = (A 0).card := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      have hs := Finset.card_sdiff_of_subset (h (Nat.le_succ d))
      have hn := Finset.card_le_card (h (Nat.le_succ d))
      unfold layerL at *
      simp only [Nat.succ_eq_add_one] at *
      omega
  have hb := aux b
  have hd := Finset.card_le_univ (A 0)
  omega

theorem budget_up {R : Type} [DecidableEq R] [Fintype R]
    (B : Nat→Finset R) (h : Monotone B) (b : Nat) :
    (∑ j : Fin b, (layerR (B j.val) (B (j.val+1))).card) ≤ Fintype.card R := by
  have aux (d:Nat) : (∑ j : Fin d, (layerR (B j.val) (B (j.val+1))).card) + (B 0).card = (B d).card := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      have hs := Finset.card_sdiff_of_subset (h (Nat.le_succ d))
      have hn := Finset.card_le_card (h (Nat.le_succ d))
      unfold layerR at *
      simp only [Nat.succ_eq_add_one] at *
      omega
  have hb := aux b
  have hd := Finset.card_le_univ (B b)
  omega
end
end K2624

namespace K2624Join
noncomputable section
open scoped Classical
variable {b : Nat} {k : Fin b → Nat} {V : Type} [Fintype V]

def sel (e : Sigma (fun j => Fin (k j)) → V) (A : Finset V) (j : Fin b) : Finset (Fin (k j)) :=
  Finset.univ.filter fun i => e ⟨j,i⟩ ∈ A

def weight (e : Sigma (fun j => Fin (k j)) → V) (u : (j : Fin b) → Fin (k j) → Nat) (v : V) : Nat :=
  ∑ m : Sigma (fun j => Fin (k j)), if e m=v then u m.1 m.2 else 0

theorem sum_weight (e : Sigma (fun j => Fin (k j)) → V) (u : (j : Fin b) → Fin (k j) → Nat) (A : Finset V) :
    A.sum (weight e u) = ∑ j, (sel e A j).sum (u j) := by
  classical
  unfold weight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp [sel,Finset.sum_filter]

def glue (e : Sigma (fun j => Fin (k j)) ↪ V) (A : (j : Fin b) → Finset (Fin (k j))) : Finset V :=
  (Finset.univ.sigma A).map e

theorem sel_glue (e : Sigma (fun j => Fin (k j)) ↪ V) (A : (j : Fin b) → Finset (Fin (k j))) :
    sel e (glue e A) = A := by
  funext j; ext i
  simp [sel,glue,Finset.mem_map']

end
end K2624Join

namespace K2624
noncomputable section
open scoped Classical
open K2624Join

def edgeMap {b} {k a h : Fin b → Nat} {l r : Nat}
    (el : Ports a ↪ Fin l) (er : Ports h ↪ Fin r) (j : Fin b)
    (e : Fin (a j) × (Fin (k j) ⊕ Fin (h j))) : Fin l × (Ports k ⊕ Fin r) :=
  (el ⟨j,e.1⟩, Sum.map (fun i => (⟨j,i⟩:Ports k)) (fun v=>er ⟨j,v⟩) e.2)

def allEdges {b} {k a h : Fin b→Nat} {l r : Nat}
    (el : Ports a ↪ Fin l) (er : Ports h ↪ Fin r)
    (E : (j : Fin b)→ Finset (Fin (a j) × (Fin (k j) ⊕ Fin (h j)))) : Finset (Fin l × (Ports k ⊕ Fin r)) :=
  Finset.univ.biUnion fun j => (E j).image (edgeMap el er j)

theorem legal_parts {b} {k a h : Fin b→Nat} {l r : Nat}
    (el : Ports a ↪ Fin l) (er : Ports h ↪ Fin r)
    (E : (j : Fin b)→ Finset (Fin (a j) × (Fin (k j) ⊕ Fin (h j))))
    (X : Finset (Ports k)) (A : Finset (Fin l)) (B : Finset (Fin r)) :
    Legal (allEdges el er E) X A B ↔ ∀ j, Legal (E j) (row X j) (sel el A j) (sel er B j) := by
  classical
  constructor
  · intro hg j e he
    have hm : edgeMap el er j e ∈ allEdges el er E :=
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ he⟩
    have hc := hg _ hm
    rcases e with ⟨u,v|v⟩ <;> simpa [edgeMap,sel,row] using hc
  · intro hp e he
    rcases Finset.mem_biUnion.mp he with ⟨j,_,he⟩
    rcases Finset.mem_image.mp he with ⟨w,hw,rfl⟩
    have hc := hp j w hw
    rcases w with ⟨u,v|v⟩ <;> simpa [edgeMap,sel,row] using hc

theorem sum_value {b} {k : Fin b→Nat} (x : (j:Fin b)→ Fin (k j) → Nat) (X : Finset (Ports k)) :
    X.sum (Value x) = ∑ j, (row X j).sum (x j) := by
  classical
  have he : weight (id : Ports k→Ports k) x = Value x := by
    funext v
    dsimp only [weight,Value,id_eq]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  have h := sum_weight (id : Ports k→Ports k) x X
  rw [he] at h
  simpa [sel,row] using h

theorem cost_parts {b} {k a h : Fin b→Nat} {l r : Nat}
    (el : Ports a ↪ Fin l) (er : Ports h ↪ Fin r)
    (u : (j : Fin b) → Fin (a j)→Nat) (x : (j:Fin b)→ Fin (k j)→Nat)
    (z : (j : Fin b) → Fin (h j)→Nat)
    (X : Finset (Ports k)) (A : Finset (Fin l)) (B : Finset (Fin r)) :
    Cost (weight el u) (Value x) (weight er z) X A B =
    ∑ j, Cost (u j) (x j) (z j) (row X j) (sel el A j) (sel er B j) := by
  unfold Cost
  rw [sum_weight,sum_value,sum_weight]
  push_cast
  simp only [Finset.sum_add_distrib]

theorem reverse {b l r : Nat} {k : Fin b→Nat}
    (x : (j : Fin b)→Fin (k j)→Nat) (f : (j : Fin b)→Finset (Fin (k j))→Int)
    (a h : Fin b → Nat) (ha : ∑ j,a j ≤ l) (hh : ∑ j,h j ≤ r)
    (hr : ∀j, Host (Fin (k j)) (Fin (a j)) (Fin (h j)) (x j) (f j)) :
    Host (Ports k) (Fin l) (Fin r) (Value x) (Price f) := by
  classical
  choose E u z c hc using hr
  let el : Ports a ↪ Fin l := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Ports] using ha))
  let er : Ports h ↪ Fin r := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Ports] using hh))
  refine ⟨allEdges el er E, weight el u, weight er z, ∑ j,c j, ?_⟩
  intro X
  have hcX (j) := hc j (row X j)
  have ex (j) := (hcX j).1
  choose A B hl he using ex
  have hsum : (∑ j, (((c j : Nat):Int) + f j (row X j))) =
      ((∑ j,c j : Nat) : Int)+Price f X := by
    simp [Price,Finset.sum_add_distrib]
  constructor
  · refine ⟨glue el A,glue er B,?_,?_⟩
    · apply (legal_parts el er E X _ _).mpr
      simpa only [sel_glue] using hl
    · rw [cost_parts,sel_glue,sel_glue,←hsum]
      exact Finset.sum_congr rfl (fun j _=>he j)
  · intro A B hAB
    rw [cost_parts,←hsum]
    have hl' := (legal_parts el er E X A B).mp hAB
    exact Finset.sum_le_sum fun j _=>(hcX j).2 _ _ (hl' j)

end
end K2624

namespace K2624
noncomputable section
variable {b : Nat} {k : Fin b → Nat} {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def upSet {U : Type} [DecidableEq U] (fixed aux : Finset U) (Z : Finset aux) := fixed ∪ Z.image Subtype.val

def downSet {U : Type} (aux X : Finset U) [DecidableEq U] : Finset aux := aux.attach.filter (fun v=> v.val ∈ X)

theorem mem_up_local {U : Type} [DecidableEq U] {a d : Finset U} {Z : Finset d} {v : d}
    (hv : v.val ∉ a) : v.val ∈ upSet a d Z ↔ v ∈ Z := by
  classical simp [upSet,hv]

theorem mem_up_fixed {U : Type} [DecidableEq U] {a d : Finset U} {Z : Finset d} {v : U}
    (hv : v ∈ a) : v ∈ upSet a d Z := Finset.mem_union_left _ hv

theorem mem_down {U : Type} [DecidableEq U] {d X : Finset U} (v : d) : v∈downSet d X ↔ v.val∈X := by
  classical simp [downSet]

theorem up_down {U : Type} [DecidableEq U] (a z s : Finset U) (lo : a ⊆ s) (hi : s ⊆ z) :
    upSet a (z\a) (downSet (z\a) s) = s := by
  ext i
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact lo h
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact (mem_down _).mp hv
  · intro h
    by_cases f : i ∈ a
    · exact mem_up_fixed f
    · let u : ↥(z\a) := ⟨i,Finset.mem_sdiff.mpr ⟨hi h,f⟩⟩
      exact (mem_up_local (Z:=downSet _ s) (v:=u) f).mpr ((mem_down u).mpr h)

theorem up_sum {U : Type} [DecidableEq U] (a z : Finset U) (Z : Finset ↥(z\a)) (u : U→Nat) :
    (upSet a (z\a) Z).sum u = a.sum u + Z.sum (fun v=>u v.val) := by
  classical
  unfold upSet
  rw [Finset.sum_union,Finset.sum_image]
  · intro i _ j _ e; exact Subtype.ext e
  · apply Finset.disjoint_left.mpr
    intro i hi hZ
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hZ
    exact (Finset.mem_sdiff.mp v.property).2 hi

def sliceEdges (j : Fin b) (E : Finset (L × (Ports k ⊕ R))) (DL : Finset L) (DR : Finset R) :
    Finset (↥DL × (Fin (k j) ⊕ ↥DR)) :=
  Finset.univ.filter (fun e => (e.1.val, Sum.map (Sigma.mk j) Subtype.val e.2) ∈ E)

theorem local_splice (j : Fin b) (X : Finset (Fin (k j))) (i : Fin (k j)) :
    (⟨j,i⟩ : Ports k) ∈ splice j X ↔ i∈X := by
  classical simp [splice,pre]

theorem up_legal (j : Fin b) (E : Finset (L × (Ports k ⊕ R))) {A0 A1 : Finset L} {B0 B1 : Finset R}
    (h0 : Legal E (pre k j.val) A0 B0) (h1 : Legal E (pre k (j.val+1)) A1 B1)
    (X : Finset (Fin (k j))) (S : Finset (layerL A0 A1)) (U : Finset (layerR B0 B1))
    (hl : Legal (sliceEdges j E (layerL A0 A1) (layerR B0 B1)) X S U) :
    Legal E (splice j X) (upSet A1 (layerL A0 A1) S) (upSet B0 (layerR B0 B1) U) := by
  classical
  rintro ⟨l,t⟩ he
  by_cases i1 : l ∈ A1
  · exact Or.inl (mem_up_fixed i1)
  have t1 := (h1 _ he).resolve_left i1
  by_cases i0 : l ∈ A0
  · let a : ↥(layerL A0 A1) := ⟨l,Finset.mem_sdiff.mpr ⟨i0,i1⟩⟩
    cases t with
    | inl p =>
      rcases p with ⟨j',i⟩
      change (⟨j',i⟩ : Ports k) ∈ pre k (j.val+1) at t1
      have v : j'.val < j.val+1 := (Finset.mem_filter.mp t1).2
      by_cases e : j'=j
      · subst j'
        have h := hl (a,.inl i) (by simpa [sliceEdges,a] using he)
        rcases h with hh|hh
        · exact Or.inl ((mem_up_local (v:=a) i1).mpr hh)
        · exact Or.inr ((local_splice j X i).mpr hh)
      · have neq : j'.val ≠ j.val := fun z => e (Fin.ext z)
        exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change j'.val < j.val; omega⟩))
    | inr z =>
      change z∈B1 at t1
      by_cases z0 : z∈B0
      · exact Or.inr (mem_up_fixed z0)
      let d : ↥(layerR B0 B1) := ⟨z,Finset.mem_sdiff.mpr ⟨t1,z0⟩⟩
      have h := hl (a,.inr d) (by simpa [sliceEdges,a,d] using he)
      exact h.imp (fun hh=>(mem_up_local (v:=a) i1).mpr hh) (fun hh=>(mem_up_local (v:=d) z0).mpr hh)
  · have t0 := (h0 _ he).resolve_left i0
    cases t with
    | inl p => exact Or.inr (Finset.mem_union_left _ t0)
    | inr z => exact Or.inr (mem_up_fixed t0)

theorem down_legal (j : Fin b) (E : Finset (L × (Ports k ⊕ R))) {A0 A1 : Finset L} {B0 B1 : Finset R}
    (X : Finset (Fin (k j))) (S : Finset L) (U : Finset R) (hl : Legal E (splice j X) S U) :
    Legal (sliceEdges j E (layerL A0 A1) (layerR B0 B1)) X (downSet _ S) (downSet _ U) := by
  classical
  rintro ⟨l,t⟩ h
  have he := (Finset.mem_filter.mp h).2
  have he' := hl _ he
  rcases he' with hleft|hright
  · exact Or.inl ((mem_down l).mpr hleft)
  · right
    cases t with
    | inl i => exact (local_splice j X i).mp hright
    | inr z => exact (mem_down z).mpr hright
end
end K2624

namespace K2624
noncomputable section
variable {b : Nat} {k : Fin b → Nat} {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

theorem layer_host
    (x : (j : Fin b)→Fin (k j)→Nat) (f : (j : Fin b)→Finset (Fin (k j))→Int) (hf : ∀j, f j ∅=0)
    (E : Finset (L × (Ports k ⊕ R))) (u : L→Nat) (z : R→Nat) (c : Nat)
    (j : Fin b) (A0 A1 : Finset L) (B0 B1 : Finset R)
    (_ : A1⊆A0) (_ : B0⊆B1) (h0 : Legal E (pre k j.val) A0 B0)
    (h1 : Legal E (pre k (j.val+1)) A1 B1)
    (hopt : ∀ X, ∃ A B, A1⊆A ∧ A⊆A0 ∧ B0⊆B ∧ B⊆B1 ∧
       Legal E (splice j X) A B ∧ Cost u (Value x) z (splice j X) A B = (c:Int)+Price f (splice j X))
    (hmin : ∀ X A B, Legal E X A B → (c:Int)+Price f X ≤ Cost u (Value x) z X A B) :
    Host (Fin (k j)) (layerL A0 A1) (layerR B0 B1) (x j) (f j) := by
  classical
  let F : Nat := A1.sum u + (pre k j.val).sum (Value x) + B0.sum z
  let W : Int := (c:Int) + Price f (pre k j.val) - (F:Int)
  let uj (a : ↥(layerL A0 A1)) := u a.val
  let zj (d : ↥(layerR B0 B1)) := z d.val
  let edges := sliceEdges j E (layerL A0 A1) (layerR B0 B1)
  have hext (X : Finset (Fin (k j))) (S : Finset (layerL A0 A1)) (T : Finset (layerR B0 B1)) :
      Cost u (Value x) z (splice j X) (upSet A1 _ S) (upSet B0 _ T) =
        (F:Int) + Cost uj (x j) zj X S T := by
    unfold Cost
    rw [(show (upSet A1 (layerL A0 A1) S).sum u = _ from up_sum A1 A0 S u),(show (upSet B0 (layerR B0 B1) T).sum z = _ from up_sum B0 B1 T z),splice_sum x j X]
    dsimp [uj,zj,F]
    simp only [layerL, layerR, Nat.cast_add] at *
    ring
  have opt (X : Finset (Fin (k j))) : ∃ S T, Legal edges X S T ∧ Cost uj (x j) zj X S T = W+f j X := by
    obtain ⟨A,B,ha1,ha0,hb0,hb1,hh,hc⟩ := hopt X
    refine ⟨downSet _ A,downSet _ B,down_legal j E X A B hh,?_⟩
    have he := hext X (downSet _ A) (downSet _ B)
    rw [(show upSet A1 (layerL A0 A1) (downSet _ A)=A from up_down A1 A0 A ha1 ha0),
      (show upSet B0 (layerR B0 B1) (downSet _ B)=B from up_down B0 B1 B hb0 hb1)] at he
    rw [splice_price f hf j X] at hc
    dsimp [W]
    omega
  have nonneg : 0 ≤ W := by
    obtain ⟨S,T,_,hh⟩ := opt ∅
    rw [hf j,add_zero] at hh
    rw [← hh]
    unfold Cost
    positivity
  refine ⟨edges,uj,zj,W.toNat,?_⟩
  intro X
  rw [Int.toNat_of_nonneg nonneg]
  refine ⟨opt X,?_⟩
  intro S T hh
  have h := hmin _ _ _ (up_legal j E h0 h1 X S T hh)
  rw [hext,splice_price f hf j X] at h
  dsimp [W]
  omega
end
end K2624

namespace K2624
noncomputable section
variable {b l r : Nat} {k : Fin b→Nat}

theorem forward_core
    (x : (j : Fin b)→Fin (k j)→Nat) (f : (j : Fin b)→Finset (Fin (k j))→Int)
    (hslice : ∀ (E : Finset (Fin l × (Ports k ⊕ Fin r))) (u : Fin l→Nat) (z : Fin r→Nat) (c : Nat)
      (j : Fin b) (A0 A1 : Finset (Fin l)) (B0 B1 : Finset (Fin r)),
      A1⊆A0 → B0⊆B1 → Legal E (pre k j.val) A0 B0 → Legal E (pre k (j.val+1)) A1 B1 →
      (∀ X, ∃ A B, A1⊆A ∧ A⊆A0 ∧ B0⊆B ∧ B⊆B1 ∧
        Legal E (splice j X) A B ∧ Cost u (Value x) z (splice j X) A B = (c:Int)+Price f (splice j X)) →
      (∀ X A B, Legal E X A B → (c:Int)+Price f X ≤ Cost u (Value x) z X A B) →
      Host (Fin (k j)) (layerL A0 A1) (layerR B0 B1) (x j) (f j))
    (hg : Host (Ports k) (Fin l) (Fin r) (Value x) (Price f)) :
    ∃ a h : Fin b→Nat, (∑ j,a j) ≤ l ∧ (∑ j,h j) ≤ r ∧
      ∀ j,Host (Fin (k j)) (Fin (a j)) (Fin (h j)) (x j) (f j) := by
  classical
  obtain ⟨E,u,z,c,hw⟩ := hg
  let W (X : Finset (Ports k)) := (c:Int)+Price f X
  obtain ⟨A,B,hA,hB,hopt⟩ := chain_best E u (Value x) z W hw (pre k) pre_mono
  let SL (j : Fin b) := layerL (A j.val) (A (j.val+1))
  let SR (j : Fin b) := layerR (B j.val) (B (j.val+1))
  refine ⟨fun j=>(SL j).card,fun j=>(SR j).card,?_,?_,?_⟩
  · simpa only [SL,Fintype.card_fin] using budget_down A hA b
  · simpa only [SR,Fintype.card_fin] using budget_up B hB b
  intro j
  have ha := hA (Nat.le_succ j.val)
  have hb := hB (Nat.le_succ j.val)
  have hh := hslice E u z c j _ _ _ _ ha hb (hopt j.val).1 (hopt (j.val+1)).1
    (fun X=>sandwich_best E u (Value x) z W hw (splice_lower j X) (splice_upper j X)
      (hopt j.val) (hopt (j.val+1)) ha hb) (fun X=>(hw X).2)
  let el : (SL j) ≃ Fin (SL j).card :=
    (Fintype.equivFin (SL j)).trans (finCongr (Fintype.card_coe _))
  let er : (SR j) ≃ Fin (SR j).card :=
    (Fintype.equivFin (SR j)).trans (finCongr (Fintype.card_coe _))
  exact host_transport (Equiv.refl _) el er (fun _=>rfl) (fun _=>by simp) hh
end
end K2624

namespace K2624
noncomputable section
theorem forward {b l r : Nat} {k : Fin b→Nat}
    (x : (j : Fin b)→Fin (k j)→Nat) (f : (j : Fin b)→Finset (Fin (k j))→Int)
    (hf : ∀ j,f j ∅=0) (hg : Host (Ports k) (Fin l) (Fin r) (Value x) (Price f)) :
    ∃ a h : Fin b→Nat, (∑ j,a j) ≤ l ∧ (∑ j,h j) ≤ r ∧
      ∀ j,Host (Fin (k j)) (Fin (a j)) (Fin (h j)) (x j) (f j) :=
  forward_core x f (layer_host x f hf) hg
end
end K2624

namespace K2624
noncomputable section
theorem host_port_equiv {b : Nat} {k : Fin b → Nat}
    (x : (j : Fin b) → Fin (k j) → Nat) (f : (j : Fin b) → Finset (Fin (k j)) → Int)
    (l r : Nat) :
   let K := Fintype.card (Ports k)
   let idx := Fintype.equivFin (Ports k)
   Host (Fin K) (Fin l) (Fin r) (fun i => x (idx.symm i).1 (idx.symm i).2)
     (fun X => ∑ j, f j (@Finset.filter _ (fun i => idx ⟨j,i⟩ ∈ X) (fun i => Classical.propDecidable _) Finset.univ)) ↔
   Host (Ports k) (Fin l) (Fin r) (Value x) (Price f) := by
  classical
  let e := Fintype.equivFin (Ports k)
  have hp : ∀ X : Finset (Ports k), (∑ j, f j (@Finset.filter _
    (fun i => e ⟨j,i⟩ ∈ X.map e.toEmbedding) (fun i => Classical.propDecidable _) Finset.univ)) = Price f X := by
    intro X
    unfold Price
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext i
    simp [row]
  constructor
  · apply host_transport e.symm (Equiv.refl _) (Equiv.refl _)
    · intro a
      rfl
    · intro X
      have h := hp (X.map e.symm.toEmbedding)
      rw [map_back] at h
      exact h.symm
  · apply host_transport e (Equiv.refl _) (Equiv.refl _)
    · intro a
      change Value x (e.symm (e a)) = Value x a
      rw [e.symm_apply_apply]
    · exact hp
end
end K2624

end PEqualNP.Outside.L_lib_2624_aux

open PEqualNP.Outside.L_lib_2624_aux

theorem PEqualNP.Outside.L_lib_2624 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (b : ℕ) (k : Fin b → ℕ) (x : (j : Fin b) → Fin (k j) → ℕ),
  ∀ (f : (j : Fin b) → Finset (Fin (k j)) → ℤ), (∀ j, f j ∅ = 0) →
  let host := fun (n l r : ℕ) (v : Fin n → ℕ) (price : Finset (Fin n) → ℤ) =>
    ∃ (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → ℕ) (z : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin n),
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ((A.sum u + X.sum v + B.sum z : ℕ) : ℤ)
        (∃ A B, legal A B ∧ cost A B = (c : ℤ) + price X) ∧
          ∀ A B, legal A B → (c : ℤ) + price X ≤ cost A B
  let P := Sigma (fun j : Fin b => Fin (k j))
  let K := Fintype.card P
  let idx := Fintype.equivFin P
  let v := fun i : Fin K => x (idx.symm i).1 (idx.symm i).2
  let block := fun (X : Finset (Fin K)) (j : Fin b) =>
    Finset.univ.filter (fun i : Fin (k j) => idx ⟨j,i⟩ ∈ X)
  ∀ l r : ℕ, host K l r v (fun X => ∑ j, f j (block X j)) ↔
    ∃ a h : Fin b → ℕ, (∑ j, a j) ≤ l ∧ (∑ j, h j) ≤ r ∧
      ∀ j, host (k j) (a j) (h j) (x j) (f j)) := by
  classical
  intro b k x f hf
  dsimp only
  intro l r
  constructor
  · intro hg
    exact K2624.forward x f hf ((K2624.host_port_equiv x f l r).mp hg)
  · rintro ⟨a,h,ha,hh,hr⟩
    exact (K2624.host_port_equiv x f l r).mpr (K2624.reverse x f a h ha hh hr)
