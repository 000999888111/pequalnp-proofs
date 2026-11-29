import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_3136.Sparse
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

end PEqualNP.Outside.L_lib_3136.Sparse
namespace PEqualNP.Outside.L_lib_3136
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]


private def edgeBag (A : Finset V) : Finset (Sym2 V) := A.sym2.filter (fun e => ¬ e.IsDiag)
private def star (x : V) (A : Finset V) : Finset (Sym2 V) := A.image (fun v => s(x,v))
private lemma edge_mem {A : Finset V} {u v : V} : s(u,v) ∈ edgeBag A ↔ u ∈ A ∧ v ∈ A ∧ u ≠ v := by
  simp [edgeBag, Finset.mk_mem_sym2_iff, and_assoc]
private lemma star_mem {A : Finset V} {u v x : V} : s(u,v) ∈ star x A ↔ (u=x ∧ v∈A) ∨ (v=x ∧ u∈A) := by
  simp only [star,mem_image,Sym2.eq_iff]
  grind
private lemma star_card (x : V) (A : Finset V) : (star x A).card = A.card := by
  apply Finset.card_image_of_injective
  intro u v eq
  exact (Sym2.eq_iff.mp eq).elim And.right (by rintro ⟨e,f⟩;exact f.trans e)
private lemma disjoint_star {A B : Finset V} {x : V} (hx : x ∉ A) :
    Disjoint (edgeBag A) (star x B) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨u,v⟩ h j
  have := edge_mem.mp h
  rcases star_mem.mp j with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> grind
private lemma card_edges (A : Finset V) : (edgeBag A).card = A.card.choose 2 := by
  induction A using Finset.induction_on with
  | empty => simp [edgeBag]
  | @insert x A hx ih =>
    have h : edgeBag (insert x A) = edgeBag A ∪ star x A := by
      ext ⟨u,v⟩
      simp only [edge_mem,star_mem,mem_union,mem_insert]
      grind
    rw [h, card_union_of_disjoint (disjoint_star hx), star_card, ih,card_insert_of_notMem hx,
      Nat.choose_succ_succ]
    simp [Nat.add_comm]
private def Proper (G : SimpleGraph V) (f : V → Fin q) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v
private def Forced (G : SimpleGraph V) (q : Nat) (x y : V) := x ≠ y ∧ ∀ f : V → Fin q, Proper G f → f x = f y
private def Support (G : SimpleGraph V) (q : Nat) (x y : V) (S : Finset V) :=
  S.card = q-1 ∧ x ∉ S ∧ y ∉ S ∧ (∀ u∈S, G.Adj u x ∧ G.Adj u y) ∧
    ∀ u∈S, ∀ v∈S, u≠v → G.Adj u v
private def diamond (S : Finset V) (x y : V) := edgeBag (insert x S) ∪ star y S
private lemma diamond_card {G : SimpleGraph V} {q : Nat} {x y : V} {S : Finset V}
    (hq : 2 ≤ q) (hxy : x ≠ y) (h : Support G q x y S) :
    (diamond S x y).card = (q+1).choose 2 - 1 := by
  rcases h with ⟨size,hx,hy,_⟩
  have f : (insert x S).card = q := by rw [card_insert_of_notMem hx,size];omega
  have hne : y ∉ insert x S := by simp [hy,hxy.symm]
  rw [diamond,card_union_of_disjoint (disjoint_star hne),card_edges,f,star_card,size,Nat.choose_succ_succ]
  simp
  omega
private lemma diamond_sub {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {q : Nat} {S : Finset V}
    (h : Support G q x y S) : diamond S x y ⊆ G.edgeFinset := by
  obtain ⟨_,_,_,joined,cl⟩ := h
  rintro ⟨u,v⟩ hv
  apply G.mem_edgeFinset.mpr
  change G.Adj u v
  rcases mem_union.mp hv with e | e
  · obtain ⟨hu,hv,ne⟩ := edge_mem.mp e
    rcases mem_insert.mp hu with h1|h1 <;> rcases mem_insert.mp hv with h2|h2
    · grind
    · simpa [h1] using (joined v h2).1.symm
    · simpa [h2] using (joined u h1).1
    · exact cl _ h1 _ h2 ne
  · rcases star_mem.mp e with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact (joined v h).2.symm
    · exact (joined u h).2
private lemma diamond_end {S : Finset V} {x y u v : V} (h : s(u,v) ∈ diamond S x y) :
    u ∈ insert x (insert y S) ∧ v ∈ insert x (insert y S) := by
  simp only [diamond,mem_union,edge_mem,star_mem,mem_insert] at *
  grind



private lemma forced_not_adj {G : SimpleGraph V} {q : Nat} {x y : V}
    (color : ∃ f : V → Fin q, Proper G f) (h : Forced G q x y) : ¬ G.Adj x y := by
  obtain ⟨f,hf⟩ := color
  exact fun edge => hf x y edge (h.2 f hf)
private lemma support_swap {G : SimpleGraph V} {q : Nat} {x y : V} {S : Finset V}
    (h : Support G q x y S) : Support G q y x S :=
  ⟨h.1,h.2.2.1,h.2.1,fun v hv => (h.2.2.2.1 v hv).symm,h.2.2.2.2⟩
private lemma support_clique {G : SimpleGraph V} {q : Nat} {x y : V} {S : Finset V}
    (h : Support G q x y S) : ∀ a∈insert x S, ∀ b∈insert x S, a≠b → G.Adj a b := by
  have conn := h.2.2.2.1
  have cl := h.2.2.2.2
  intro a ha b hb ne
  rcases mem_insert.mp ha with h1|h1 <;> rcases mem_insert.mp hb with h2|h2
  · grind
  · simpa [h1] using (conn _ h2).1.symm
  · simpa [h2] using (conn _ h1).1
  · exact cl _ h1 _ h2 ne
private lemma force_of_support {G : SimpleGraph V} {q : Nat} {x y : V} {S : Finset V}
    (hq : 2 ≤ q) (ne : x ≠ y) (h : Support G q x y S) : Forced G q x y := by
  refine ⟨ne, fun f hf => ?_⟩
  by_contra diff
  let A := insert x (insert y S)
  have large : A.card = q+1 := by
    simp [A, card_insert_of_notMem,ne,h.2.1,h.2.2.1,h.1];omega
  have inject : Set.InjOn f A := by
    intro a ha b hb eq
    by_contra ab
    have cc := h.2.2.2.1
    have cl := h.2.2.2.2
    simp only [A,Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at ha hb
    have avoid (u) (hu : u ∈ S) : f u ≠ f x ∧ f u ≠ f y :=
      ⟨hf _ _ (cc _ hu).1, hf _ _ (cc _ hu).2⟩
    have unique (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne' : u ≠ v) : f u ≠ f v :=
      hf _ _ (cl _ hu _ hv ne')
    grind
  have small := card_le_univ (A.image f)
  rw [card_image_of_injOn inject,large,Fintype.card_fin] at small
  omega
private lemma reserve_bound {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat} {x y : V} {S : Finset V}
    (hq : 2 ≤ q) (hxy : x ≠ y) (h : Support G q x y S)
    (cap : G.edgeFinset.card ≤ (q+1).choose 2 - 1 + (q-1)) :
    (G.edgeFinset \ diamond S x y).card ≤ q-1 := by
  rw [card_sdiff_of_subset (diamond_sub h),diamond_card hq hxy h];omega
private lemma outside_star {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} {x y z : V}
    (hz : z ∉ insert x (insert y S)) (links : ∀ u∈T, G.Adj z u) :
    star z T ⊆ G.edgeFinset \ diamond S x y := by
  rintro e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (links u hu), fun h => hz (diamond_end h).1⟩
private lemma support_unique {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat} {x y : V} {S T : Finset V}
    (hq : 2 ≤ q) (ne : x ≠ y)
    (cap : G.edgeFinset.card ≤ (q+1).choose 2 - 1 + (q-1))
    (hs : Support G q x y S) (ht : Support G q x y T) : T = S := by
  apply eq_of_subset_of_card_le _ (by rw [hs.1,ht.1])
  intro z hz
  by_contra out
  have nzx : z ≠ x := by rintro rfl;exact ht.2.1 hz
  have nzy : z ≠ y := by rintro rfl;exact ht.2.2.1 hz
  have fresh : z ∉ insert x (insert y S) := by simp [nzx,nzy,out]
  let B := insert x (insert y (T.erase z))
  have links : ∀ u ∈ B, G.Adj z u := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact (ht.2.2.2.1 _ hz).1
    rcases mem_insert.mp hu with rfl|hu
    · exact (ht.2.2.2.1 _ hz).2
    exact ht.2.2.2.2 z hz u (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm
  have large : B.card = q := by
    have xn : x ∉ T.erase z := fun t => ht.2.1 (mem_of_mem_erase t)
    have yn : y ∉ T.erase z := fun t => ht.2.2.1 (mem_of_mem_erase t)
    simp [B,card_insert_of_notMem,ne,xn,yn,card_erase_of_mem hz,ht.1];omega
  have r := (card_le_card (outside_star fresh links)).trans (reserve_bound hq ne hs cap)
  rw [star_card,large] at r
  omega



private def Shape (G : SimpleGraph V) [DecidableRel G.Adj] (q : Nat) := ∃ (A : Finset V) (x y a b : V),
    A.card = q ∧ x ∉ A ∧ y ∉ A ∧ x ≠ y ∧ a ∈ A ∧ b ∈ A ∧
    G.edgeFinset.card = (q+1).choose 2 - 1 + (q-1) ∧ ∀ u v, G.Adj u v ↔
      (u ∈ A ∧ v ∈ A ∧ u ≠ v) ∨ (u = x ∧ v ∈ A ∧ v ≠ a) ∨ (v = x ∧ u ∈ A ∧ u ≠ a) ∨
      (u = y ∧ v ∈ A ∧ v ≠ b) ∨ (v = y ∧ u ∈ A ∧ u ≠ b)
private lemma diamond_symm {x y : V} {S : Finset V} (hx : x ∉ S) (hy : y ∉ S) :
    diamond S x y = diamond S y x := by
  ext ⟨u,v⟩
  simp only [diamond,mem_union,edge_mem,star_mem,mem_insert]
  grind
private lemma inside_adj {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat} {x y z w : V} {S : Finset V}
    (hs : Support G q x y S) (hz : z ∈ insert x (insert y S)) (hw : w ∈ insert x (insert y S))
    (ne : z ≠ w) (no1 : ¬ (x=z ∧ y=w)) (no2 : ¬ (x=w ∧ y=z)) : G.Adj z w := by
  change s(z,w) ∈ G.edgeSet
  apply G.mem_edgeFinset.mp
  apply diamond_sub hs
  simp only [diamond,edge_mem,star_mem,mem_union,mem_insert] at *
  grind
private lemma present_shape {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat}
    {S T A : Finset V} {x y z w : V} (hq : 2 ≤ q) (hs : Support G q x y S)
    (ht : Support G q z w T) (xy : x≠y) (fresh : w ∉ insert x (insert y S))
    (As : A = insert x S) (At : A = insert z T)
    (card : G.edgeFinset.card = (q+1).choose 2 - 1 + (q-1))
    (edges : G.edgeFinset = diamond S x y ∪ star w T) : Shape G q := by
  have xA : x ∈ A := by simp [As]
  have zA : z ∈ A := by simp [At]
  have yA : y ∉ A := by simp [As,xy.symm,hs.2.2.1]
  have wA : w ∉ A := by
    intro hh
    rw [As,mem_insert] at hh
    exact fresh (hh.elim (fun e => mem_insert.mpr (Or.inl e)) (fun h => mem_insert_of_mem (mem_insert_of_mem h)))
  have yw : y ≠ w := by rintro rfl;exact fresh (by simp)
  have cA : A.card=q := by rw [As,card_insert_of_notMem hs.2.1,hs.1];omega
  have s (i : V) : i∈S ↔ i∈A ∧ i≠x := by rw [As,mem_insert];have := hs.2.1;grind
  have t (i : V) : i∈T ↔ i∈A ∧ i≠z := by rw [At,mem_insert];have := ht.2.1;grind
  refine ⟨A,y,w,x,z,cA,yA,wA,yw,xA,zA,card,fun u v => ?_⟩
  change s(u,v) ∈ G.edgeSet ↔ _
  rw [← G.mem_edgeFinset,edges]
  simp only [diamond,← As,mem_union,edge_mem,star_mem,s,t,or_assoc]
private lemma outside_shape {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat}
    {x y z w : V} {S T : Finset V} (hq : 2 ≤ q) (xy : x≠y) (zw : z≠w) (noedge : ¬G.Adj x y)
    (hs : Support G q x y S) (ht : Support G q z w T)
    (fresh : w ∉ insert x (insert y S))
    (cap : G.edgeFinset.card ≤ (q+1).choose 2 - 1 + (q-1)) : Shape G q := by
  have sub := outside_star fresh (fun v (hv : v∈T) => (ht.2.2.2.1 v hv).2.symm)
  have rem := reserve_bound hq xy hs cap
  have same := eq_of_subset_of_card_le sub (by rw [star_card,ht.1];exact rem)
  have edgeEq : G.edgeFinset = diamond S x y ∪ star w T := by
    rw [same]
    exact (union_sdiff_of_subset (diamond_sub hs)).symm
  have disj : Disjoint (diamond S x y) (star w T) := by rw [same];exact disjoint_sdiff_self_right
  have size : G.edgeFinset.card = (q+1).choose 2 - 1 + (q-1) := by
    rw [edgeEq,card_union_of_disjoint disj,diamond_card hq xy hs,star_card,ht.1]
  have oldedge (a : V) (ha : a∈T) : s(z,a) ∈ diamond S x y := by
    have full : s(z,a) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (ht.2.2.2.1 a ha).1.symm
    rw [edgeEq,mem_union,star_mem] at full
    have ne : a≠w := by rintro rfl;exact ht.2.2.1 ha
    tauto
  obtain ⟨t,htm⟩ := card_pos.mp (show 0<T.card by rw [ht.1];omega)
  let A := insert z T
  have inc : A ⊆ insert x (insert y S) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|hm
    · exact (diamond_end (oldedge t htm)).1
    · exact (diamond_end (oldedge a hm)).2
  have ac : A.card = q := by simp [A,card_insert_of_notMem ht.2.1,ht.1];omega
  have clique := support_clique ht
  by_cases xA : x ∈ A
  · have yA : y ∉ A := fun ha => noedge (clique x xA y ha xy)
    have eq : A=insert x S := by
      apply eq_of_subset_of_card_le
      · intro a ha
        have ha' := inc ha
        simp only [mem_insert] at ha' ⊢
        grind
      · rw [card_insert_of_notMem hs.2.1,hs.1,ac];omega
    exact present_shape hq hs ht xy fresh eq rfl size edgeEq
  · have eq : A=insert y S := by
      apply eq_of_subset_of_card_le
      · intro a ha
        have ha' := inc ha
        simp only [mem_insert] at ha' ⊢
        grind
      · rw [card_insert_of_notMem hs.2.2.1,hs.1,ac];omega
    have alt : w ∉ insert y (insert x S) := by simpa [Finset.insert_comm] using fresh
    rw [diamond_symm hs.2.1 hs.2.2.1] at edgeEq
    exact present_shape hq (support_swap hs) ht xy.symm alt eq rfl size edgeEq


private lemma extract {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat} {x y : V}
    (hq : 2≤q) (color : ∃ f : V → Fin q, Proper G f)
    (cap : G.edgeFinset.card ≤ (q+1).choose 2 - 1 + (q-1))
    (h : Forced G q x y) : ∃ S, Support G q x y S := by
  let H := G ⊔ SimpleGraph.edge x y
  have hn := forced_not_adj color h
  have adj (u v : V) : H.Adj u v ↔ G.Adj u v ∨ ((u=x ∧ v=y ∨ u=y ∧ v=x) ∧ u≠v) := by
    change G.Adj u v ∨ (SimpleGraph.edge x y).Adj u v ↔ _
    rw [SimpleGraph.edge_adj]
  have bad : ¬∃ f : V→Fin q, ∀ u v, H.Adj u v → f u ≠ f v := by
    rintro ⟨f,hf⟩
    exact hf x y ((adj x y).2 (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,h.1⟩)) (h.2 f (fun u v hv => hf u v ((adj _ _).2 (Or.inl hv))))
  have pos : 0 < (q+1).choose 2 := Nat.choose_pos (by omega)
  have bound : H.edgeFinset.card ≤ (q+1).choose 2+(q-1) := by
    rw [show H.edgeFinset.card = G.edgeFinset.card+1 from G.card_edgeFinset_sup_edge hn h.1];omega
  have adjust (i j : Fintype H.edgeSet) : (@SimpleGraph.edgeFinset V H i).card ≤ (q+1).choose 2+(q-1) →
      (@SimpleGraph.edgeFinset V H j).card ≤ (q+1).choose 2+(q-1) := by
    rw [Subsingleton.elim i j]
    exact id
  obtain ⟨A,As,cl⟩ := Sparse.sparse_obstruction hq H bad (adjust _ _ bound)
  obtain ⟨f,hf⟩ := color
  have missing : ∃ u∈A, ∃ v∈A, u≠v ∧ ¬G.Adj u v := by
    by_contra! clean
    have inj : Set.InjOn f A := by
      intro u hu v hv eq
      by_contra ne
      exact hf _ _ (clean u hu v hv ne) eq
    have small := card_le_univ (A.image f)
    rw [card_image_of_injOn inj,As,Fintype.card_fin] at small
    omega
  obtain ⟨u,hu,v,hv,uv,m⟩ := missing
  have inside := ((adj u v).1 (cl u hu v hv uv)).resolve_left m
  have hx : x∈A := by rcases inside.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hy : y∈A := by rcases inside.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  let S := (A.erase x).erase y
  have ymem := mem_erase.mpr ⟨h.1.symm,hy⟩
  have size : S.card=q-1 := by rw [show S.card = (A.erase x).card - 1 from card_erase_of_mem ymem,card_erase_of_mem hx,As];omega
  have memS (i : V) : i∈S ↔ i≠y ∧ i≠x ∧ i∈A := by simp [S]
  have safe (a : V) (ha : a∈S) (b : V) (hb : b∈A) (ne : a≠b) : G.Adj a b := by
    obtain ⟨ny,nx,am⟩ := (memS a).1 ha
    rcases (adj a b).1 (cl a am b hb ne) with good|fail
    · exact good
    · grind
  refine ⟨S,size,by simp [S],by simp [S],fun a ha => ?_,fun a ha b hb ne => ?_⟩
  · exact ⟨safe a ha x hx ((memS a).1 ha).2.1, safe a ha y hy ((memS a).1 ha).1⟩
  · exact safe a ha b ((memS b).1 hb).2.2 ne


private lemma distinct_shape {G : SimpleGraph V} [DecidableRel G.Adj] {q : Nat}
    (hq : 2 ≤ q) (color : ∃ f : V→Fin q, Proper G f)
    (cap : G.edgeFinset.card ≤ (q+1).choose 2 - 1 + (q-1)) :
    (∃ x y z w, Forced G q x y ∧ Forced G q z w ∧ ¬ (x=z ∧ y=w) ∧ ¬ (x=w ∧ y=z))
       ↔ Shape G q := by
  constructor
  · rintro ⟨x,y,z,w,hxy,hzw,n1,n2⟩
    obtain ⟨S,hs⟩ := extract hq color cap hxy
    obtain ⟨T,ht⟩ := extract hq color cap hzw
    by_cases wh : w ∈ insert x (insert y S)
    · by_cases zh : z ∈ insert x (insert y S)
      · exact (forced_not_adj color hzw (inside_adj hs zh wh hzw.1 n1 n2)).elim
      · exact outside_shape hq hxy.1 hzw.1.symm (forced_not_adj color hxy) hs (support_swap ht) zh cap
    · exact outside_shape hq hxy.1 hzw.1 (forced_not_adj color hxy) hs ht wh cap
  · rintro ⟨A,x,y,a,b,As,hx,hy,xy,ha,hb,_,edges⟩
    have xa : x≠a := by rintro rfl;exact hx ha
    have yb : y≠b := by rintro rfl;exact hy hb
    have cl (u) (hu : u∈A) (v) (hv : v∈A) (ne : u≠v) := (edges u v).2 (Or.inl ⟨hu,hv,ne⟩)
    have base (z k : V) (hz : z∉A) (hk : k∈A) (conn : ∀ i∈A, i≠k → G.Adj i z) :
        Support G q z k (A.erase k) := by
      refine ⟨by rw [card_erase_of_mem hk,As],fun h => hz (mem_of_mem_erase h),notMem_erase _ _,?_,?_⟩
      · intro i hi
        obtain ⟨ne,im⟩ := mem_erase.mp hi
        exact ⟨conn i im ne,cl _ im _ hk ne⟩
      · intro i hi j hj ne
        exact cl _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj) ne
    have sx := base x a hx ha (fun i hi hn => (edges i x).2 (Or.inr (Or.inr (Or.inl ⟨rfl,hi,hn⟩))))
    have sy := base y b hy hb (fun i hi hn => (edges i y).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hi,hn⟩)))))
    exact ⟨x,a,y,b,force_of_support hq xa sx,force_of_support hq yb sy,fun e => xy e.1,
      fun e => hx (e.1.symm ▸ hb)⟩


end PEqualNP.Outside.L_lib_3136

open PEqualNP.Outside.L_lib_3136 in
theorem PEqualNP.Outside.L_lib_3136 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ N q : Nat, 2 ≤ q →
  let V := Fin N
  let c := (q+1).choose 2 - 1
  ∀ G : SimpleGraph V,
    let proper := fun (f : V → Fin q) => ∀ u v, G.Adj u v → f u ≠ f v
    let forced := fun x y : V => x ≠ y ∧ ∀ f, proper f → f x = f y
    let support := fun (x y : V) (S : Finset V) =>
      S.card = q-1 ∧ x ∉ S ∧ y ∉ S ∧
      (∀ u ∈ S, G.Adj u x ∧ G.Adj u y) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (∃ f, proper f) → G.edgeFinset.card ≤ c + (q-1) →
    (∀ x y, forced x y ↔ x ≠ y ∧ ∃! S, support x y S) ∧
    ((∃ x y z w, forced x y ∧ forced z w ∧ ¬ (x = z ∧ y = w) ∧ ¬ (x = w ∧ y = z)) ↔
     ∃ (A : Finset V) (x y a b : V),
       A.card = q ∧ x ∉ A ∧ y ∉ A ∧ x ≠ y ∧ a ∈ A ∧ b ∈ A ∧
       G.edgeFinset.card = c + (q-1) ∧
       ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ A ∧ u ≠ v) ∨
         (u = x ∧ v ∈ A ∧ v ≠ a) ∨ (v = x ∧ u ∈ A ∧ u ≠ a) ∨
         (u = y ∧ v ∈ A ∧ v ≠ b) ∨ (v = y ∧ u ∈ A ∧ u ≠ b))) := by
  classical
  dsimp only
  intro N q hq G color cap
  refine ⟨fun x y => ⟨?_, ?_⟩, distinct_shape hq color cap⟩
  · intro forced
    obtain ⟨S,hs⟩ := extract hq color cap forced
    exact ⟨forced.1,S,hs,fun T ht => support_unique hq forced.1 cap hs ht⟩
  · rintro ⟨ne,S,hs,_⟩
    exact force_of_support hq ne hs
