import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
namespace PEqualNP.Outside.L_lib_3137
open Finset SimpleGraph
abbrev V (n : Nat) := Fin n
abbrev W (n t : Nat) := Fin n ⊕ Fin t
abbrev Z (n : Nat) := Fin (n-2)
abbrev Pairs (n : Nat) := {P : Finset (V n) // P.card=2}

theorem pairs_card (n : Nat) : Fintype.card (Pairs n)=n.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  have e : univ.filter (fun P : Finset (V n)=>P.card=2)=univ.powersetCard 2 := by ext P;simp
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

private theorem ends_exist {n} (P : Pairs n) : ∃ a b : V n,a≠b ∧ P.val={a,b} := card_eq_two.mp P.property
noncomputable def left {n} (P : Pairs n) : V n := Classical.choose (ends_exist P)
noncomputable def right {n} (P : Pairs n) : V n := Classical.choose (Classical.choose_spec (ends_exist P))
theorem ends_spec {n} (P : Pairs n) : left P≠right P ∧ P.val={left P,right P} :=
  Classical.choose_spec (Classical.choose_spec (ends_exist P))

noncomputable def others {n} (P : Pairs n) : Z n ≃ {v : V n // v∉P.val} := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl]
  simp [Z,V,P.property]

noncomputable def other {n} (P : Pairs n) : Z n ↪ V n := (others P).toEmbedding.trans (Function.Embedding.subtype _)
theorem other_out {n} (P : Pairs n) (z : Z n) : other P z∉P.val := (others P z).property
theorem other_all {n} (P : Pairs n) {v : V n} (h : v∉P.val) : ∃ z,other P z=v := by
  obtain ⟨z,hz⟩ := (others P).surjective ⟨v,h⟩
  exact ⟨z,congrArg Subtype.val hz⟩

def Covers (n q t : Nat) (F : Finset (Finset (Z n))) :=
  (∀ A∈F,A.card=q-1-t) ∧ ∀ S : Finset (Z n),S.card=q-1 → ∃ A∈F,A⊆S
noncomputable def price (n q t : Nat) := sInf {d : Nat | ∃ F : Finset (Finset (Z n)),F.card=d ∧ Covers n q t F}

theorem optimal {n q t} : ∃ F : Finset (Finset (Z n)),F.card=price n q t ∧ Covers n q t F := by
  classical
  apply Nat.sInf_mem (s:={d : Nat | ∃ F : Finset (Finset (Z n)),F.card=d ∧ Covers n q t F})
  let all := (univ : Finset (Z n)).powersetCard (q-1-t)
  refine ⟨all.card,all,rfl,fun A ha=>(mem_powersetCard.mp ha).2,?_⟩
  intro S hs
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq (s:=S) (by omega : q-1-t≤S.card)
  exact ⟨A,mem_powersetCard.mpr ⟨subset_univ _,card⟩,sub⟩

theorem price_le {n q t F} (h : Covers n q t F) : price n q t≤F.card :=
  Nat.sInf_le ⟨F,rfl,h⟩

def Proper {α : Type} (G : SimpleGraph α) {q : Nat} (f : α→Fin q) := ∀ u v,G.Adj u v→f u≠f v
def accepts {n t : Nat} (q : Nat) (G : SimpleGraph (V n)) (J : SimpleGraph (W n t)) :=
  ∃ f : W n t→Fin q, Proper J f ∧ Proper G (fun v=>f (.inl v))
def Universal {n t} (q : Nat) (B : Finset (SimpleGraph (W n t))) :=
  ∀ G H : SimpleGraph (V n), (∃ J : SimpleGraph (W n t), accepts q G J ∧ ¬accepts q H J) →
    ∃ K∈B,accepts q G K ∧ ¬accepts q H K

def full {α : Type} (C : Finset α) : SimpleGraph α := (⊤ : SimpleGraph C).map (Function.Embedding.subtype _)
theorem full_adj {α : Type} (C : Finset α) (u v : α) : (full C).Adj u v ↔ u∈C ∧ v∈C ∧ u≠v := by
  rw [full,SimpleGraph.map_adj]
  constructor
  · rintro ⟨a,b,ne,rfl,rfl⟩
    exact ⟨a.property,b.property,fun h=>ne (Subtype.ext h)⟩
  · rintro ⟨a,b,ne⟩
    exact ⟨⟨u,a⟩,⟨v,b⟩,fun he=>ne (congrArg Subtype.val he),rfl,rfl⟩

noncomputable def ec {α : Type} (G : SimpleGraph α) := Nat.card G.edgeSet
theorem edge_count {α : Type} (G : SimpleGraph α) [Fintype G.edgeSet] : G.edgeFinset.card=ec G :=
  G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm

theorem full_card {α : Type} [Fintype α] (C : Finset α) [Fintype (full C).edgeSet] :
    (full C).edgeFinset.card=C.card.choose 2 := by
  classical
  have h := SimpleGraph.card_edgeFinset_map (Function.Embedding.subtype (fun x=>x∈C)) (⊤ : SimpleGraph C)
  rw [edge_count,SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_coe] at h
  exact (edge_count _).trans h

def gadget {α : Type} (C : Finset α) (a b : α) : SimpleGraph α := full C \ SimpleGraph.edge a b

theorem gadget_adj {α : Type} (C : Finset α) (a b u v : α) : (gadget C a b).Adj u v ↔
    u∈C ∧ v∈C ∧ u≠v ∧ ¬(u=a ∧ v=b ∨ u=b ∧ v=a) := by
  change (full C).Adj u v ∧ ¬(SimpleGraph.edge a b).Adj u v ↔ _
  rw [full_adj,SimpleGraph.edge_adj]
  tauto

theorem gadget_card {α : Type} [Fintype α] (C : Finset α) {a b : α} (ha : a∈C) (hb : b∈C)
    (ne : a≠b) [Fintype (gadget C a b).edgeSet] : (gadget C a b).edgeFinset.card=C.card.choose 2-1 := by
  classical
  have notedge : ¬(gadget C a b).Adj a b := by simp [gadget_adj]
  have eq : gadget C a b ⊔ SimpleGraph.edge a b=full C := by
    ext u v
    change ((gadget C a b).Adj u v ∨ (SimpleGraph.edge a b).Adj u v) ↔ _
    rw [gadget_adj,SimpleGraph.edge_adj,full_adj]
    constructor
    · rintro (⟨h1,h2,h3,_⟩|⟨h,n⟩)
      · exact ⟨h1,h2,h3⟩
      · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    · tauto
  have card := SimpleGraph.card_edgeFinset_sup_edge (G:=gadget C a b) notedge ne
  simp only [edge_count] at card
  rw [eq,←edge_count (full C),full_card] at card
  rw [edge_count]
  omega

theorem gadget_forces {α : Type} [Fintype α] {C : Finset α} {a b : α} {q : Nat}
    (size : C.card=q+1) (f : α→Fin q) (p : Proper (gadget C a b) f) : f a=f b := by
  classical
  by_contra ne
  have inj : Function.Injective (fun z : C=>f z.val) := by
    intro u v eq
    apply Subtype.ext
    by_contra uv
    apply p u v ((gadget_adj ..).mpr ⟨u.property,v.property,uv,?_⟩) eq
    rintro (⟨hu,hv⟩|⟨hu,hv⟩)
    · exact ne (by simpa [hu,hv] using eq)
    · exact ne (by simpa [hu,hv] using eq.symm)
  have bound := Fintype.card_le_of_injective _ inj
  simp [size] at bound

end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137.Sparse
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
private def Paint (G : SimpleGraph V) (q : Nat) (s : Finset V) :=
  ∃ f : V → Fin q, ∀ x∈s,∀ y∈s,G.Adj x y → f x≠f y

private theorem paint_map {G : SimpleGraph V} {q : Nat} (hq : 0<q) (s a : Finset V) (g : V→V)
    (size : a.card≤q) (into : ∀ x∈s,g x∈a) (ok : ∀ x∈s,∀ y∈s,G.Adj x y → g x≠g y) : Paint G q s := by
  classical
  let e : a ↪ Fin q := (Fintype.equivFin a).toEmbedding.trans (Fin.castLEEmb (by simpa using size))
  let f (v : V) : Fin q := if h : g v∈a then e ⟨g v,h⟩ else ⟨0,hq⟩
  refine ⟨f,?_⟩
  intro x hx y hy adj eq
  have ex : g x=g y := by simpa [f,into x hx,into y hy] using eq
  exact ok x hx y hy adj ex

private theorem paint_extend {G : SimpleGraph V} {q : Nat} {s : Finset V} {v : V} [DecidableRel G.Adj]
    (p : Paint G q (s.erase v)) (low : (s.filter (G.Adj v)).card<q) : Paint G q s := by
  classical
  obtain ⟨f,hf⟩ := p
  let used := (s.filter (G.Adj v)).image f
  have small : used.card < Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le low
  obtain ⟨c,hc⟩ : ∃ c : Fin q,c∉used := by
    by_contra! h
    have eq : used=univ := eq_univ_of_forall h
    rw [eq,card_univ] at small
    omega
  have diff {y : V} (hy : y∈s) (a : G.Adj v y) : f y≠c := by
    intro e
    exact hc (e ▸ mem_image_of_mem _ (mem_filter.mpr ⟨hy,a⟩))
  refine ⟨fun z => if z=v then c else f z,?_⟩
  intro x hx y hy adj
  by_cases a : x=v
  · subst x; simpa [adj.ne.symm] using (diff hy adj).symm
  · by_cases b : y=v
    · subst y; simpa [a] using diff hx adj.symm
    · simpa [a,b] using hf x (mem_erase.mpr ⟨a,hx⟩) y (mem_erase.mpr ⟨b,hy⟩) adj

private theorem core {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat}
    (bad : ¬ Paint G q univ) :
    ∃ s : Finset V, ¬Paint G q s ∧ ∀ v∈s,q≤(s.filter (G.Adj v)).card := by
  classical
  let P (n : Nat) := ∃ s : Finset V,s.card=n ∧ ¬Paint G q s
  have ex : ∃ n,P n := ⟨_,univ,rfl,bad⟩
  obtain ⟨s,size,hs⟩ := Nat.find_spec ex
  refine ⟨s,hs,?_⟩
  intro v hv
  by_contra! low
  apply hs (paint_extend _ low)
  by_contra fail
  have less : (s.erase v).card<Nat.find ex := size ▸ card_erase_lt_of_mem hv
  exact Nat.find_min ex less ⟨_,rfl,fail⟩

private theorem core_size {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat} (hq : 2≤q)
    (s : Finset V) (deg : ∀ v∈s,q≤(s.filter (G.Adj v)).card)
    (edges : G.edgeFinset.card ≤ (q+1).choose 2 + (q-1)) : s.card≤q+2 := by
  classical
  have le : s.card*q≤∑ v : V,G.degree v := by
    calc
      _ = ∑ _∈s,q := by simp
      _ ≤ ∑ v∈s,G.degree v := sum_le_sum (fun v hv => le_trans (deg v hv) (by
        rw [←G.card_neighborFinset_eq_degree v]
        apply card_le_card
        intro x hx
        exact (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2))
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun v => Nat.zero_le _)
  rw [G.sum_degrees_eq_twice_card_edges] at le
  have bin : 2*(q+1).choose 2=(q+1)*q := by
    rw [Nat.mul_comm 2]
    simpa using Nat.choose_succ_right_eq (q+1) 1
  by_contra! size
  have prod := Nat.mul_le_mul_right q (show q+3≤s.card by omega)
  have sub := Nat.sub_add_cancel (show 1≤q by omega)
  nlinarith
private def collapse (x y v : V) := if v=x then y else v
private lemma collision {x y u v : V} (neq : u≠v) (eq : collapse x y u=collapse x y v) :
    (u=x ∧ v=y) ∨ (v=x ∧ u=y) := by
  by_cases a : u=x <;> by_cases b : v=x <;> simp_all [collapse]

private lemma collapse_in {s : Finset V} {x y v : V} (hy : y∈s) (ne : y≠x) (hv : v∈s) :
    collapse x y v∈s.erase x := by
  by_cases e : v=x <;> simp [collapse,e,hy,ne,hv]

private theorem one_missing {G : SimpleGraph V} {q : Nat} (hq : 0<q) {s : Finset V} (bad : ¬Paint G q s)
    {x y : V} (hx : x∈s) (hy : y∈s) (ne : x≠y) (miss : ¬G.Adj x y) : q+2≤s.card := by
  by_contra! small
  apply bad (paint_map hq s (s.erase x) (collapse x y) (by rw [card_erase_of_mem hx]; omega)
    (fun v hv => collapse_in hy ne.symm hv) ?_)
  intro u _ v _ adj eq
  rcases collision adj.ne eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact miss adj
  · exact miss adj.symm

private theorem two_missing {G : SimpleGraph V} {q : Nat} (hq : 0<q) {s : Finset V} (size : s.card≤q+2)
    {x y z w : V} (hx : x∈s) (hy : y∈s) (hz : z∈s) (hw : w∈s)
    (xy : x≠y) (zw : z≠w) (xz : x≠z) (xw : x≠w) (yz : y≠z) (yw : y≠w)
    (miss : ¬G.Adj x y) (miss' : ¬G.Adj z w) : Paint G q s := by
  let g := fun v => collapse z w (collapse x y v)
  have hz' := mem_erase.mpr ⟨xz.symm,hz⟩
  apply paint_map hq s ((s.erase x).erase z) g (by rw [card_erase_of_mem hz',card_erase_of_mem hx]; omega)
  · intro v hv
    exact collapse_in (mem_erase.mpr ⟨xw.symm,hw⟩) zw.symm (collapse_in hy xy.symm hv)
  · intro u _ v _ adj eq
    have before : collapse x y u≠collapse x y v := by
      intro same
      rcases collision adj.ne same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact miss adj
      · exact miss adj.symm
    have to_z {a : V} (h : collapse x y a=z) : a=z := by by_cases b : a=x <;> simp_all [collapse]
    have to_w {a : V} (h : collapse x y a=w) : a=w := by by_cases b : a=x <;> simp_all [collapse]
    rcases collision before eq with ⟨h,k⟩|⟨h,k⟩
    · exact miss' ((to_z h) ▸ (to_w k) ▸ adj)
    · exact miss' ((to_z h) ▸ (to_w k) ▸ adj.symm)

private theorem last_neighbors {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} {q : Nat}
    (deg : ∀ v∈s,q≤(s.filter (G.Adj v)).card) (size : s.card≤q+2)
    {y x z : V} (hy : y∈s) (hx : x∈s) (hz : z∈s) (xy : x≠y) (zy : z≠y) (zx : z≠x)
    (hq : 0<q) (miss : ¬G.Adj y x) : G.Adj y z := by
  by_contra bad
  have sub : s.filter (G.Adj y) ⊆ ((s.erase y).erase x).erase z := by
    intro u hu
    obtain ⟨us,adj⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨fun e => bad (e ▸ adj),mem_erase.mpr ⟨fun e => miss (e ▸ adj),mem_erase.mpr ⟨adj.ne.symm,us⟩⟩⟩
  have le := le_trans (deg y hy) (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨zx,mem_erase.mpr ⟨zy,hz⟩⟩),card_erase_of_mem (mem_erase.mpr ⟨xy,hx⟩),card_erase_of_mem hy] at le
  omega

theorem sparse_obstruction {q : Nat} (hq : 2≤q) (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬∃ f : V→Fin q,∀ u v,G.Adj u v→f u≠f v)
    (edges : G.edgeFinset.card ≤ (q+1).choose 2+(q-1)) :
    ∃ A : Finset V, A.card=q+1 ∧ ∀ u∈A,∀ v∈A,u≠v → G.Adj u v := by
  classical
  have bu : ¬Paint G q univ := by
    rintro ⟨f,h⟩
    exact bad ⟨f,fun u v => h u (mem_univ _) v (mem_univ _)⟩
  obtain ⟨s,bc,deg⟩ := core bu
  have sm := core_size hq s deg edges
  have lg : q+1≤s.card := by
    by_contra! small
    exact bc (paint_map (by omega) s s id (by omega) (fun _ h => h) (fun _ _ _ _ a => a.ne))
  by_cases clique : ∀ u∈s,∀ v∈s,u≠v → G.Adj u v
  · obtain ⟨A,sub,hA⟩ := exists_subset_card_eq lg
    exact ⟨A,hA,fun u hu v hv => clique u (sub hu) v (sub hv)⟩
  push_neg at clique
  obtain ⟨x,hx,y,hy,xy,miss⟩ := clique
  have sz := one_missing (by omega) bc hx hy xy miss
  refine ⟨s.erase x,by rw [card_erase_of_mem hx]; omega,?_⟩
  intro z hz w hw zw
  obtain ⟨zx,zs⟩ := mem_erase.mp hz
  obtain ⟨wx,ws⟩ := mem_erase.mp hw
  have nxy : ¬G.Adj y x := fun h => miss h.symm
  by_cases yz : y=z
  · subst z; exact last_neighbors deg sm hy hx ws xy zw.symm wx (by omega) nxy
  by_cases yw : y=w
  · subst w; exact (last_neighbors deg sm hy hx zs xy zw zx (by omega) nxy).symm
  by_contra fail
  exact bc (two_missing (by omega) sm hx hy zs ws xy zw zx.symm wx.symm yz yw miss fail)

end PEqualNP.Outside.L_lib_3137.Sparse
namespace PEqualNP.Outside.L_lib_3137
open Finset

theorem refine_colors {n q} (qn : q<n) (G : SimpleGraph (V n)) (c : V n→Fin q) (hc : Proper G c)
    {a b : V n} (ne : a≠b) (same : c a=c b) :
    ∃ f : V n→Fin q,Proper G f ∧ f a=f b ∧ Function.Surjective f := by
  classical
  let rep (k : Fin q) : V n := if k=c a then a else if h : ∃ v,c v=k then h.choose else a
  have rep_col (v : V n) : c (rep (c v))=c v := by
    by_cases h : c v=c a
    · simp [rep,h]
    · have yes : ∃ w,c w=c v := ⟨v,rfl⟩
      simpa [rep,h,yes] using yes.choose_spec
  have rb (k : Fin q) : rep k≠b := by
    by_cases h : k=c a
    · simpa [rep,h] using ne
    by_cases yes : ∃ v,c v=k
    · have e := yes.choose_spec
      intro eq
      simp [rep,h,yes] at eq
      rw [eq] at e
      exact h (e.symm.trans same.symm)
    · simpa [rep,h,yes] using ne
  let T := univ.image rep
  let U := (univ : Finset (V n)).erase b
  have tu : T⊆U := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact mem_erase.mpr ⟨rb _,mem_univ _⟩
  have tq : T.card≤q := card_image_le.trans (by simp)
  have qu : q≤U.card := by simp [U,card_erase_of_mem];omega
  obtain ⟨S,ts,su,sz⟩ := exists_subsuperset_card_eq tu tq qu
  have sa : a∈S := ts (mem_image.mpr ⟨c a,mem_univ _,by simp [rep]⟩)
  have sb : b∉S := fun h=>(mem_erase.mp (su h)).1 rfl
  let sel (v : V n) : S := if h : v∈S then ⟨v,h⟩ else ⟨rep (c v),ts (mem_image_of_mem rep (mem_univ _))⟩
  have agree (v : V n) : c (sel v).val=c v := by
    by_cases h : v∈S <;> simp [sel,h,rep_col]
  let perm : S ≃ Fin q := Fintype.equivOfCardEq (by simp [sz])
  refine ⟨fun v=>perm (sel v),?_,?_,?_⟩
  · intro u v edge eq
    have h := congrArg (fun x : S=>c x.val) (perm.injective eq)
    exact hc u v edge ((agree u).symm.trans (h.trans (agree v)))
  · apply congrArg perm
    apply Subtype.ext
    simp [sel,sa,sb,rep,same]
  · intro k
    let v := perm.symm k
    refine ⟨v.val,?_⟩
    exact (congrArg perm (show sel v.val=v by apply Subtype.ext;simp [sel,v.property])).trans (perm.apply_symm_apply k)

theorem collision {n t q} (G H : SimpleGraph (V n)) (J : SimpleGraph (W n t)) (yes : accepts q G J)
    (no : ¬accepts q H J) :
    ∃ a b : V n, H.Adj a b ∧ ∃ c : V n→Fin q,Proper G c ∧ c a=c b := by
  classical
  obtain ⟨f,p,pc⟩ := yes
  have bad : ¬Proper H (fun v=>f (.inl v)) := fun h=>no ⟨f,p,h⟩
  unfold Proper at bad
  push_neg at bad
  obtain ⟨a,b,h,e⟩ := bad
  exact ⟨a,b,h,_,pc,e⟩
end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137
open Finset SimpleGraph

noncomputable def carrier {n} (t : Nat) (P : Pairs n) (A : Finset (Z n)) : Finset (W n t) :=
  (P.val ∪ A.map (other P)).disjSum univ
noncomputable def test {n} (t : Nat) (P : Pairs n) (A : Finset (Z n)) : SimpleGraph (W n t) :=
  gadget (carrier t P A) (.inl (left P)) (.inl (right P))
theorem carrier_size {n t q} (hq : 2≤q) (ht : t≤q-1) (P : Pairs n) {A : Finset (Z n)} (sz : A.card=q-1-t) :
    (carrier t P A).card=q+1 := by
  have dis : Disjoint P.val (A.map (other P)) := disjoint_left.mpr (by
    intro v h m;obtain ⟨z,_,rfl⟩ := mem_map.mp m;exact other_out P z h)
  simp [carrier,card_union_of_disjoint dis,P.property,sz]
  omega
theorem carrier_left {n t} (P : Pairs n) (A : Finset (Z n)) : Sum.inl (left P)∈carrier t P A := by
  simp [carrier,(ends_spec P).2]
theorem carrier_right {n t} (P : Pairs n) (A : Finset (Z n)) : Sum.inl (right P)∈carrier t P A := by
  simp [carrier,(ends_spec P).2]
theorem test_size {n t q} (hq : 2≤q) (ht : t≤q-1) (P : Pairs n) {A : Finset (Z n)} (sz : A.card=q-1-t)
    [Fintype (test t P A).edgeSet] : (test t P A).edgeFinset.card=(q+1).choose 2-1 := by
  classical
  have h := gadget_card (carrier t P A) (carrier_left P A) (carrier_right P A)
    (show Sum.inl (left P)≠(Sum.inl (right P) : W n t) by simpa using (ends_spec P).1)
  simp only [edge_count] at h ⊢
  simpa only [test,carrier_size hq ht P sz] using h

theorem representatives {n q} (P : Pairs n) (f : V n→Fin q) (fs : Function.Surjective f)
    (same : f (left P)=f (right P)) :
    ∃ S : Finset (Z n), S.card=q-1 ∧ Set.InjOn (fun z=>f (other P z)) S ∧
      ∀ z∈S,f (other P z)≠f (left P) := by
  classical
  let R := univ.erase (f (left P))
  have pick (a : R) : ∃ z,f (other P z)=a.val := by
    obtain ⟨v,ev⟩ := fs a.val
    have az := (mem_erase.mp a.property).1
    have out : v∉P.val := by
      rw [(ends_spec P).2]
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> apply az <;> first | exact ev.symm | exact ev.symm.trans same.symm
    obtain ⟨z,rfl⟩ := other_all P out
    exact ⟨z,ev⟩
  choose v hv using pick
  have inj : Function.Injective v := fun a b e=>Subtype.ext ((hv a).symm.trans ((congrArg (fun z=>f (other P z)) e).trans (hv b)))
  refine ⟨univ.image v,?_,?_,?_⟩
  · simp [card_image_of_injective _ inj,R,card_erase_of_mem]
  · intro u hu w hw eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact congrArg v (Subtype.ext ((hv i).symm.trans (eq.trans (hv j))))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [hv]
    exact (mem_erase.mp i.property).1

theorem extend_test {n t q} (hq : 2≤q) (ht : t≤q-1) (P : Pairs n) (A : Finset (Z n))
    (sz : A.card=q-1-t) (f : V n→Fin q) (same : f (left P)=f (right P))
    (inj : Set.InjOn (fun z=>f (other P z)) A) (off : ∀ z∈A,f (other P z)≠f (left P)) :
    ∃ c : W n t→Fin q,Proper (test t P A) c ∧ ∀ v,c (.inl v)=f v := by
  classical
  let vals := A.image (fun z=>f (other P z))
  let ban := insert (f (left P)) vals
  let avail := univ \ ban
  have szV : vals.card=A.card := card_image_of_injOn inj
  have nlo : f (left P)∉vals := by
    rintro h;obtain ⟨z,hz,e⟩ := mem_image.mp h;exact off z hz e
  have av : avail.card=t := by
    rw [show avail=univ \ ban from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      show ban=insert (f (left P)) vals from rfl,card_insert_of_notMem nlo,szV,sz]
    omega
  let e : Fin t ≃ avail := Fintype.equivOfCardEq (by simp [av])
  let fresh (j : Fin t) : Fin q := (e j).val
  have unused (v : V n) (member : v∈P.val ∪ A.map (other P)) (j : Fin t) : f v≠fresh j := by
    have banned : f v∈ban := by
      rcases mem_union.mp member with pin|a
      · rw [(ends_spec P).2] at pin
        rcases mem_insert.mp pin with rfl|b
        · exact mem_insert_self _ _
        · obtain rfl := mem_singleton.mp b
          simp [ban,same]
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp a
        exact mem_insert_of_mem (mem_image_of_mem _ hz)
    intro eq
    apply (mem_sdiff.mp (e j).property).2
    change fresh j∈ban
    rwa [←eq]
  have named {u v : V n} (hu : u∈P.val ∪ A.map (other P)) (hv : v∈P.val ∪ A.map (other P))
      (ne : u≠v) (eq : f u=f v) : u=left P ∧ v=right P ∨ u=right P ∧ v=left P := by
    rcases mem_union.mp hu with pin|a <;> rcases mem_union.mp hv with pin'|b
    · rw [(ends_spec P).2] at pin pin'
      simp only [mem_insert,mem_singleton] at pin pin'
      grind
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp b
      rw [(ends_spec P).2] at pin
      simp only [mem_insert,mem_singleton] at pin
      rcases pin with rfl|rfl <;> exact False.elim (off z hz (by simpa [same] using eq.symm))
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp a
      rw [(ends_spec P).2] at pin'
      simp only [mem_insert,mem_singleton] at pin'
      rcases pin' with rfl|rfl <;> exact False.elim (off z hz (by simpa [same] using eq))
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp a
      obtain ⟨j,hj,rfl⟩ := mem_map.mp b
      exact False.elim (ne (congrArg (other P) (inj hi hj eq)))
  refine ⟨Sum.elim f fresh,?_,fun _=>rfl⟩
  intro u v edge
  obtain ⟨hu,hv,ne,forbid⟩ := (gadget_adj ..).mp edge
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      intro eq
      have firm := named (inl_mem_disjSum.mp hu) (inl_mem_disjSum.mp hv) (fun h=>ne (congrArg Sum.inl h)) eq
      exact forbid (by simpa using firm)
    | inr v => exact unused u (inl_mem_disjSum.mp hu) v
  | inr u =>
    cases v with
    | inl v => exact Ne.symm (unused v (inl_mem_disjSum.mp hv) u)
    | inr v => exact fun h=>ne (congrArg Sum.inr (e.injective (Subtype.ext h)))

end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137
open Finset SimpleGraph

theorem upper {n q t b m} (hq : 2≤q) (qn : q<n) (ht : t≤q-1) (hb : (q+1).choose 2-1≤b)
    (room : n.choose 2*price n q t≤m) :
    ∃ B : Finset (SimpleGraph (W n t)), B.card≤m ∧ (∀ J∈B,ec J≤b) ∧ Universal q B := by
  classical
  obtain ⟨F,szF,kinds,cover⟩ := optimal (n:=n) (q:=q) (t:=t)
  let U := (univ : Finset (Pairs n)) ×ˢ F
  let B := U.image (fun z=>test t z.1 z.2)
  refine ⟨B,?_,?_,?_⟩
  · exact (card_image_le.trans (le_of_eq (by simp [U,pairs_card,szF]))).trans room
  · intro J hj
    obtain ⟨⟨P,A⟩,z,rfl⟩ := mem_image.mp hj
    rw [←edge_count,test_size hq ht P (kinds _ (mem_product.mp z).2)]
    exact hb
  · rintro G H ⟨J,hy,hn⟩
    obtain ⟨a,b,adj,c,hc,same⟩ := collision G H J hy hn
    have ne := adj.ne
    obtain ⟨f,p,fab,onto⟩ := refine_colors qn G c hc ne same
    let P : Pairs n := ⟨{a,b},by simp [ne]⟩
    have L : left P=a ∨ left P=b := by
      have : left P∈P.val := by simp [(ends_spec P).2]
      simpa [P] using this
    have R : right P=a ∨ right P=b := by
      have : right P∈P.val := by simp [(ends_spec P).2]
      simpa [P] using this
    have alt : left P=a ∧ right P=b ∨ left P=b ∧ right P=a := by
      have := (ends_spec P).1
      grind
    have pin : f (left P)=f (right P) := by rcases alt with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r,fab]
    obtain ⟨S,szS,inject,off⟩ := representatives P f onto pin
    obtain ⟨A,member,sub⟩ := cover S szS
    obtain ⟨paint,ok,old⟩ := extend_test hq ht P A (kinds _ member) f pin
      (fun _ ha _ hb eq=>inject (sub ha) (sub hb) eq) (fun z h=>off z (sub h))
    refine ⟨test t P A,mem_image.mpr ⟨(P,A),mem_product.mpr ⟨mem_univ _,member⟩,rfl⟩,
      ⟨paint,ok,fun u v edge=>by simpa only [old] using p u v edge⟩,?_⟩
    rintro ⟨bad,h1,h2⟩
    have eq := gadget_forces (carrier_size hq ht P (kinds _ member)) bad h1
    have edge : H.Adj (left P) (right P) := by
      rcases alt with ⟨l,r⟩|⟨l,r⟩
      · simpa [l,r] using adj
      · simpa [l,r] using adj.symm
    exact h2 _ _ edge eq
end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137
open Finset SimpleGraph
theorem unique_support {α : Type} [Fintype α] [DecidableEq α] {q : Nat} (J : SimpleGraph α)
    (small : ec J < ((q+1).choose 2-1)+(q-1))
    (C D : Finset α) (hC : C.card=q+1) (hD : D.card=q+1) {a b u v : α}
    (ha : a∈C) (hb : b∈C) (ab : a≠b) (hu : u∈D) (hv : v∈D) (uv : u≠v)
    (miss : ¬J.Adj a b) (_miss' : ¬J.Adj u v)
    (gc : gadget C a b≤J) (gd : gadget D u v≤J) : C=D ∧ ({a,b}:Finset α)={u,v} := by
  classical
  have incl : D⊆C := by
    intro z hz
    by_contra outside
    let other := if z=u then v else u
    let T := (D.erase z).erase other
    have enough : q-1≤T.card := by
      unfold T
      have h := Finset.card_erase_of_mem hz
      by_cases mem : other∈D.erase z <;> simp [mem,card_erase_of_mem,erase_eq_of_notMem,h,hD] <;> omega
    let extra := T.image (fun w => s(z,w))
    have cardE : extra.card=T.card := card_image_of_injective _ (by
      intro x y eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact h.2
      · exact h.2.trans h.1)
    have sub : extra ⊆ J.edgeFinset := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨no,we⟩ := mem_erase.mp hw
      obtain ⟨wz,wd⟩ := mem_erase.mp we
      apply SimpleGraph.mem_edgeFinset.mpr
      apply gd
      apply (gadget_adj ..).mpr
      refine ⟨hz,wd,wz.symm,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all [other]
    have dis : Disjoint (gadget C a b).edgeFinset extra := by
      apply Finset.disjoint_left.mpr
      intro e he hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      exact outside ((gadget_adj ..).mp (SimpleGraph.mem_edgeFinset.mp he)).1
    have subC : (gadget C a b).edgeFinset ⊆ J.edgeFinset := by
      rintro ⟨i,j⟩ he
      exact SimpleGraph.mem_edgeFinset.mpr (gc (SimpleGraph.mem_edgeFinset.mp he))
    have inclE : (gadget C a b).edgeFinset ∪ extra ⊆ J.edgeFinset :=
      union_subset subC sub
    have big := card_le_card inclE
    rw [card_union_of_disjoint dis,gadget_card C ha hb ab,hC,cardE,edge_count] at big
    omega
  have eq := Finset.eq_of_subset_of_card_le incl (by omega)
  subst D
  refine ⟨rfl,?_⟩
  have same : (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
    by_contra different
    exact miss (gd ((gadget_adj ..).mpr ⟨ha,hb,ab,different⟩))
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Finset.pair_comm _ _
end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137
open SimpleGraph Finset

def Forcing {n t} (q : Nat) (P : Pairs n) (J : SimpleGraph (W n t)) :=
  (∃ f : W n t→Fin q,Proper J f) ∧ ∀ f : W n t→Fin q,Proper J f→f (.inl (left P))=f (.inl (right P))
def Supports {n t} (q : Nat) (P : Pairs n) (J : SimpleGraph (W n t)) (C : Finset (W n t)) :=
  C.card=q+1 ∧ Sum.inl (left P)∈C ∧ Sum.inl (right P)∈C ∧
  ¬J.Adj (.inl (left P)) (.inl (right P)) ∧ gadget C (.inl (left P)) (.inl (right P))≤J

theorem extract_support {n t q} (hq : 2≤q) (P : Pairs n) (J : SimpleGraph (W n t))
    (bound : ec J<(q+1).choose 2-1+(q-1)) (h : Forcing q P J) : ∃ C,Supports q P J C := by
  classical
  let a : W n t := .inl (left P)
  let b : W n t := .inl (right P)
  have ne : a≠b := by simpa [a,b] using (ends_spec P).1
  obtain ⟨f,p⟩ := h.1
  have same : f a=f b := h.2 f p
  have missing : ¬J.Adj a b := fun edge=>p a b edge same
  let J' := J ⊔ SimpleGraph.edge a b
  have bad : ¬∃ g : W n t→Fin q,Proper J' g := by
    rintro ⟨g,ok⟩
    have gj : Proper J g := fun _ _ e=>ok _ _ (Or.inl e)
    exact ok a b (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)) (h.2 g gj)
  have total := SimpleGraph.card_edgeFinset_sup_edge (G:=J) missing ne
  simp only [edge_count] at total
  have small : J'.edgeFinset.card≤(q+1).choose 2+(q-1) := by
    rw [edge_count];change ec (J ⊔ SimpleGraph.edge a b)≤_;omega
  obtain ⟨C,count,cl⟩ := Sparse.sparse_obstruction hq J' bad (by simpa only [edge_count] using small)
  have flaw : ∃ u∈C,∃ v∈C,u≠v ∧ ¬J.Adj u v := by
    by_contra! all
    have inj : Function.Injective (fun z : C=>f z.val) := by
      intro u v eq
      apply Subtype.ext
      by_contra neq
      exact p _ _ (all u u.property v v.property neq) eq
    have bnd := Fintype.card_le_of_injective _ inj
    simp [count] at bnd
  obtain ⟨u,uc,v,vc,uv,none⟩ := flaw
  have e : (SimpleGraph.edge a b).Adj u v := (cl _ uc _ vc uv).resolve_left none
  have pins : a∈C ∧ b∈C := by
    rcases ((SimpleGraph.edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  refine ⟨C,count,pins.1,pins.2,missing,?_⟩
  intro x y adj
  obtain ⟨xc,yc,xy,no⟩ := (gadget_adj ..).mp adj
  exact (cl _ xc _ yc xy).resolve_right (fun g=>no ((SimpleGraph.edge_adj ..).mp g).1)

def host {n} (R : Finset (V n)) : SimpleGraph (V n) where
  Adj u v := u≠v ∧ (u∈R ∨ v∈R)
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem host_proper {n q} (hq : 2≤q) (R : Finset (V n)) (sz : R.card=q-1) :
    ∃ f : V n→Fin q,Proper (host R) f := by
  classical
  let e : R ≃ Fin (q-1) := Fintype.equivOfCardEq (by simp [sz])
  let f (v : V n) : Fin q := if h : v∈R then ⟨(e ⟨v,h⟩).val+1,by have := (e ⟨v,h⟩).isLt;omega⟩ else ⟨0,by omega⟩
  refine ⟨f,?_⟩
  rintro u v ⟨ne,inside⟩ eq
  by_cases hu : u∈R <;> by_cases hv : v∈R
  · apply ne
    have h := congrArg Fin.val eq
    simp [f,hu,hv] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  · have h := congrArg Fin.val eq;simp [f,hu,hv] at h
  · have h := congrArg Fin.val eq;simp [f,hu,hv] at h
  · tauto

theorem host_out {n q} (hq : 2≤q) {R : Finset (V n)} (sz : R.card=q-1) (f : V n→Fin q)
    (p : Proper (host R) f) {a b : V n} (ha : a∉R) (hb : b∉R) : f a=f b := by
  classical
  by_cases eq : a=b
  · rw [eq]
  let C := insert a (insert b R)
  have count : C.card=q+1 := by
    simp [C,eq,ha,hb,sz];omega
  apply gadget_forces count f
  intro u v edge
  obtain ⟨hu,hv,ne,off⟩ := (gadget_adj ..).mp edge
  apply p _ _ ⟨ne,?_⟩
  simp only [C,mem_insert] at hu hv
  grind

theorem proper_edge {n q} {a b : V n} (ne : a≠b) (f : V n→Fin q) :
    Proper (SimpleGraph.edge a b) f ↔ f a≠f b := by
  constructor
  · intro h;exact h a b ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)
  · intro h u v uv
    rcases ((SimpleGraph.edge_adj ..).mp uv).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm

theorem hard_test {n t q} {B : Finset (SimpleGraph (W n t))} (hq : 2≤q) (univTest : Universal q B)
    (P : Pairs n) {S : Finset (Z n)} (sz : S.card=q-1) :
    ∃ J∈B,Forcing q P J ∧ accepts q (host (S.map (other P))) J := by
  classical
  let R := S.map (other P)
  have size : R.card=q-1 := by simpa [R] using sz
  have out (v : V n) (hv : v∈P.val) : v∉R := by
    intro mem;obtain ⟨z,_,rfl⟩ := mem_map.mp mem;exact other_out P z hv
  have oa : left P∉R := out _ (by simp [(ends_spec P).2])
  have ob : right P∉R := out _ (by simp [(ends_spec P).2])
  let G := host R
  let H := SimpleGraph.edge (left P) (right P)
  let I : V n ↪ W n t := Function.Embedding.inl
  let J0 := G.map I
  have mapP (f : W n t→Fin q) : Proper J0 f ↔ Proper G (fun v=>f (.inl v)) := by
    constructor
    · intro h u v adj;exact h _ _ ((SimpleGraph.map_adj I G ..).mpr ⟨u,v,adj,rfl,rfl⟩)
    · intro h u v adj
      obtain ⟨x,y,g,rfl,rfl⟩ := (SimpleGraph.map_adj I G ..).mp adj
      exact h _ _ g
  obtain ⟨c,p⟩ := host_proper hq R size
  let f := Sum.elim c (fun _ : Fin t=>⟨0,by omega⟩)
  have yes : accepts q G J0 := ⟨f,(mapP f).mpr p,p⟩
  have no : ¬accepts q H J0 := by
    rintro ⟨g,ok,hh⟩
    exact (proper_edge (ends_spec P).1 _).mp hh (host_out hq size _ ((mapP g).mp ok) oa ob)
  obtain ⟨J,jb,jg,jh⟩ := univTest G H ⟨J0,yes,no⟩
  obtain ⟨w,ok,_⟩ := show accepts q G J from jg
  refine ⟨J,jb,⟨⟨w,ok⟩,?_⟩,jg⟩
  intro v good
  by_contra ne
  exact jh ⟨v,good,(proper_edge (ends_spec P).1 _).mpr ne⟩

end PEqualNP.Outside.L_lib_3137
namespace PEqualNP.Outside.L_lib_3137
open SimpleGraph Finset

noncomputable def anchor {n t} (P : Pairs n) (C : Finset (W n t)) : Finset (Z n) :=
  univ.filter (fun z=>Sum.inl (other P z)∈C)

theorem anchor_size {n t q} (P : Pairs n) {C : Finset (W n t)} (size : C.card=q+1) :
    q-1-t≤(anchor P C).card := by
  classical
  let A := anchor P C
  have sub : C⊆carrier t P A := by
    intro z hz
    cases z with
    | inr v => simp [carrier]
    | inl v =>
      apply inl_mem_disjSum.mpr
      by_cases h : v∈P.val
      · exact mem_union_left _ h
      · obtain ⟨z,rfl⟩ := other_all P h
        exact mem_union_right _ (mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩)
  have bound := card_le_card sub
  simp only [carrier,card_disjSum,card_univ,Fintype.card_fin,size] at bound
  have up := card_union_le P.val (A.map (other P))
  rw [P.property,card_map] at up
  change q-1-t≤A.card
  omega

theorem anchor_subset {n t q} (hq : 2≤q) (P : Pairs n) {C : Finset (W n t)} {J : SimpleGraph (W n t)}
    (supports : Supports q P J C) {S : Finset (Z n)} (size : S.card=q-1) (yes : accepts q (host (S.map (other P))) J) :
    anchor P C⊆S := by
  classical
  intro z hz
  have zc := (mem_filter.mp hz).2
  obtain ⟨_,hc,_,_,sub⟩ := supports
  obtain ⟨f,p,g⟩ := yes
  have outside := other_out P z
  have left_ne : other P z≠left P := fun e=>outside (by rw [e,(ends_spec P).2];simp)
  have right_ne : other P z≠right P := fun e=>outside (by rw [e,(ends_spec P).2];simp)
  have diff : f (.inl (other P z))≠f (.inl (left P)) := by
    apply p _ _ (sub ?_)
    apply (gadget_adj ..).mpr
    exact ⟨zc,hc,by simpa using left_ne,by simp [left_ne,right_ne]⟩
  by_contra ns
  apply diff
  apply host_out hq (by simpa using size) (fun v=>f (.inl v)) g
  · simpa using ns
  · intro pin
    obtain ⟨u,_,eq⟩ := mem_map.mp pin
    exact other_out P u (by rw [eq,(ends_spec P).2];simp)

theorem forced_unique {n t q} (hq : 2≤q) (P Q : Pairs n) (J : SimpleGraph (W n t))
    (small : ec J<(q+1).choose 2-1+(q-1)) (p : Forcing q P J) (r : Forcing q Q J) : P=Q := by
  classical
  obtain ⟨C,c,a,b,miss,h⟩ := extract_support hq P J small p
  obtain ⟨D,d,u,v,miss',h'⟩ := extract_support hq Q J small r
  have eq := (unique_support J small C D c d a b (by simpa using (ends_spec P).1)
    u v (by simpa using (ends_spec Q).1) miss miss' h h').2
  apply Subtype.ext
  ext k
  rw [(ends_spec P).2,(ends_spec Q).2]
  exact (by simpa using congrArg (fun s : Finset (W n t)=>(Sum.inl k∈s)) eq : (k∈{left P,right P})=(k∈{left Q,right Q})).to_iff

theorem per_pair {n t q} (hq : 2≤q) (P : Pairs n) (B : Finset (SimpleGraph (W n t)))
    (small : ∀ J∈B,ec J<(q+1).choose 2-1+(q-1)) (u : Universal q B) :
    price n q t≤(B.filter (fun J=>@decide (Forcing q P J) (Classical.propDecidable _))).card := by
  classical
  let good := B.filter (fun J=>@decide (Forcing q P J) (Classical.propDecidable _))
  have data (j : good) : ∃ C : Finset (W n t), Supports q P j.val C := by
    have e := mem_filter.mp j.property
    apply extract_support hq P j.val (small _ e.1)
    simpa using e.2
  choose C hC using data
  have smallset (j : good) : ∃ A⊆anchor P (C j),A.card=q-1-t :=
    exists_subset_card_eq (anchor_size P (hC j).1)
  choose A ha size using smallset
  let F := univ.image A
  apply (price_le (F:=F) ?_).trans
  · exact card_image_le.trans (le_of_eq (by simp [good]))
  constructor
  · intro a yes
    obtain ⟨j,_,rfl⟩ := mem_image.mp yes
    exact size j
  · intro S szS
    obtain ⟨J,jb,forcing,accepted⟩ := hard_test hq u P szS
    let j : good := ⟨J,mem_filter.mpr ⟨jb,by simpa using forcing⟩⟩
    exact ⟨A j,mem_image_of_mem _ (mem_univ _),(ha j).trans (anchor_subset hq P (hC j) szS accepted)⟩

theorem lower {n t q b m} (hq : 2≤q) (cap : b<(q+1).choose 2-1+(q-1))
    (B : Finset (SimpleGraph (W n t))) (bm : B.card≤m) (sz : ∀ J∈B,ec J≤b) (u : Universal q B) :
    n.choose 2*price n q t≤m := by
  classical
  let block (P : Pairs n) := B.filter (fun J=>@decide (Forcing q P J) (Classical.propDecidable _))
  have small J (h : J∈B) := lt_of_le_of_lt (sz J h) cap
  let project (v : (P : Pairs n) × ↥(block P)) : B := ⟨v.2.val,(mem_filter.mp v.2.property).1⟩
  have inj : Function.Injective project := by
    rintro ⟨P,j⟩ ⟨Q,k⟩ eq
    have e : j.val=k.val := congrArg Subtype.val eq
    obtain ⟨jb,jp⟩ := mem_filter.mp j.property
    obtain ⟨_,kq⟩ := mem_filter.mp k.property
    have fp : Forcing q P j.val := by simpa using jp
    have fq : Forcing q Q j.val := by rw [e];simpa using kq
    obtain rfl := forced_unique hq P Q j.val (small _ jb) fp fq
    obtain rfl : j=k := Subtype.ext e
    rfl
  have budget := Fintype.card_le_of_injective project inj
  simp only [Fintype.card_sigma,Fintype.card_coe] at budget
  calc
    n.choose 2*price n q t = ∑ _ : Pairs n,price n q t := by simp [pairs_card]
    _ ≤ ∑ p : Pairs n,(block p).card := Finset.sum_le_sum (fun p _=>per_pair hq p B small u)
    _ ≤ _ := budget.trans bm

end PEqualNP.Outside.L_lib_3137
open PEqualNP.Outside.L_lib_3137 in
theorem PEqualNP.Outside.L_lib_3137 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n q t b : Nat, 2 ≤ q → q < n → t ≤ q-1 →
  let c := (q+1).choose 2 - 1
  c ≤ b → b < c + (q-1) →
  let V := Fin n
  let W := V ⊕ Fin t
  let Z := Fin (n-2)
  let T := sInf {d : Nat | ∃ F : Finset (Finset Z), F.card = d ∧
    (∀ A ∈ F, A.card = q-1-t) ∧
    ∀ S : Finset Z, S.card = q-1 → ∃ A ∈ F, A ⊆ S}
  let accepts := fun (G : SimpleGraph V) (J : SimpleGraph W) =>
    ∃ f : W → Fin q, (∀ u v, J.Adj u v → f u ≠ f v) ∧
      ∀ u v, G.Adj u v → f (Sum.inl u) ≠ f (Sum.inl v)
  ∀ m : Nat,
    (∃ B : Finset (SimpleGraph W), B.card ≤ m ∧ (∀ J ∈ B, J.edgeFinset.card ≤ b) ∧
      ∀ G H : SimpleGraph V, (∃ J, accepts G J ∧ ¬ accepts H J) →
        ∃ K ∈ B, accepts G K ∧ ¬ accepts H K) ↔
    n.choose 2 * T ≤ m := by
  classical
  dsimp only
  intro n q t b hq qn ht hb cap m
  constructor
  · rintro ⟨B,bm,edges,u⟩
    exact lower hq cap B bm (fun J h=>by simpa only [edge_count] using edges J h) u
  · intro budget
    obtain ⟨B,bm,edges,u⟩ := upper hq qn ht hb budget
    exact ⟨B,bm,fun J h=>by simpa only [edge_count] using edges J h,u⟩
