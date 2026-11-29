import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3313_aux

namespace Threshold3313

open Finset

abbrev P (m : Nat) := Fin (3*m)
abbrev V (m h : Nat) := P m ⊕ Fin h
abbrev Graph (m h : Nat) := SimpleGraph (V m h)
abbrev Colouring (m h : Nat) := V m h → Fin 3

def Proper {m h} (G : Graph m h) (col : Colouring m h) : Prop :=
  ∀ u v, G.Adj u v → col u ≠ col v

def Correct {m h} (G : Graph m h) : Prop := ∀ S : Finset (P m),
  S.card ≤ 2*m ↔ ∃ (col : Colouring m h) (a : Fin 3), Proper G col ∧
    ∀ i ∈ S, col (.inl i) ≠ a

def fiber {m h} (col : Colouring m h) (a : Fin 3) : Finset (P m) :=
  univ.filter fun i => col (.inl i) = a

noncomputable def ports {m h} (G : Graph m h) (x : Fin h) : Finset (P m) := by
  classical
  exact univ.filter fun i => G.Adj (.inr x) (.inl i)

@[simp] theorem mem_ports {m h} {G : Graph m h} {x i} :
    i ∈ ports G x ↔ G.Adj (.inr x) (.inl i) := by classical simp [ports]

theorem balanced {m h} {G : Graph m h} (correct : Correct G)
    {col : Colouring m h} (hc : Proper G col) (a : Fin 3) : (fiber col a).card = m := by
  classical
  have lower (b : Fin 3) : m ≤ (fiber col b).card := by
    have bound := (correct (fiber col b)ᶜ).2 ⟨col,b,hc,by simp [fiber]⟩
    rw [Finset.card_compl] at bound
    simp only [P, Fintype.card_fin] at bound
    omega
  have total := Finset.sum_card_fiberwise_eq_card_filter
    (univ : Finset (P m)) (univ : Finset (Fin 3)) (fun i => col (.inl i))
  change (∑ b, (fiber col b).card) = _ at total
  simp [P] at total
  rw [Fin.sum_univ_three] at total
  have l0 := lower 0
  have l1 := lower 1
  have l2 := lower 2
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> omega

theorem realize {m h} {G : Graph m h} (correct : Correct G)
    (A : Finset (P m)) (hA : A.card = m) :
    ∃ (col : Colouring m h) (a : Fin 3), Proper G col ∧ fiber col a = A := by
  classical
  have hsize : Aᶜ.card ≤ 2*m := by simp [Finset.card_compl, P, hA]; omega
  obtain ⟨col,a,hc,avoid⟩ := (correct Aᶜ).1 hsize
  refine ⟨col,a,hc,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    by_contra hn
    exact avoid i (Finset.mem_compl.mpr hn) (by simpa [fiber] using hi)
  · rw [balanced correct hc, hA]

theorem indepPorts {m h} {G : Graph m h} (hm : 2 ≤ m) (correct : Correct G)
    (i j : P m) : ¬ G.Adj (.inl i) (.inl j) := by
  classical
  have small : ({i,j} : Finset (P m)).card ≤ m :=
    (Finset.card_insert_le i {j}).trans (by simp; omega)
  obtain ⟨A,hij,-,hA⟩ := Finset.exists_subsuperset_card_eq
    (subset_univ ({i,j} : Finset (P m))) small (by simp [P]; omega)
  obtain ⟨col,a,hc,ha⟩ := realize correct A hA
  have hi : i ∈ fiber col a := ha ▸ hij (by simp)
  have hj : j ∈ fiber col a := ha ▸ hij (by simp)
  simp only [fiber,mem_filter,mem_univ,true_and] at hi hj
  exact fun e => hc _ _ e (hi.trans hj.symm)

end Threshold3313

namespace Threshold3313
open Finset

noncomputable def neighbors {m h} (G : Graph m h) (v : V m h) : Finset (V m h) := by
  classical exact univ.filter (G.Adj v)

noncomputable def helpers {m h} (G : Graph m h) (i : P m) : Finset (Fin h) := by
  classical exact univ.filter fun x => i ∈ ports G x

noncomputable def Bounded {m h} (G : Graph m h) : Prop := by
  classical exact ∀ v, (neighbors G v).card + (if ∃ i : P m, v = Sum.inl i then 1 else 0) ≤ 4

theorem helpers_le {m h} {G : Graph m h} (bound : Bounded G) (i : P m) :
    (helpers G i).card ≤ 3 := by
  classical
  have le : (helpers G i).card ≤ (neighbors G (.inl i)).card := by
    apply card_le_card_of_injOn (Sum.inr : Fin h → V m h)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_ports.mp (mem_filter.mp hx).2).symm⟩
    · exact Sum.inr_injective.injOn
  have hi := bound (.inl i)
  simp at hi
  omega

theorem needs_color {m h} {G : Graph m h} (hm : 2 ≤ m) (correct : Correct G)
    {col : Colouring m h} (hc : Proper G col) {i : P m} {a : Fin 3} (hi : col (.inl i) ≠ a) :
    ∃ x : Fin h, i ∈ ports G x ∧ col (.inr x) = a := by
  classical
  by_contra! bad
  let v : V m h := .inl i
  let c' : Colouring m h := Function.update col v a
  have va : ∀ w, G.Adj v w → col w ≠ a := by
    intro w e
    cases w with
    | inl j => exact (indepPorts hm correct i j e).elim
    | inr x => exact bad x (mem_ports.mpr e.symm)
  have proper' : Proper G c' := by
    intro u w e
    by_cases hu : u = v
    · subst u
      have hw : w ≠ v := e.ne.symm
      simpa [c',Function.update_of_ne hw] using (va w e).symm
    by_cases hw : w = v
    · subst w
      simpa [c',Function.update_of_ne hu] using va u e.symm
    simpa [c',Function.update_of_ne hu,Function.update_of_ne hw] using hc _ _ e
  have hf : fiber c' a = insert i (fiber col a) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [fiber,c',v]
    · simp [fiber,c',v,hj, Function.update_of_ne]
  have hi' : i ∉ fiber col a := by simpa [fiber] using hi
  have contra := balanced correct proper' a
  rw [hf, card_insert_of_notMem hi', balanced correct hc] at contra
  omega

/-- If one or two ports are specified, a single color class of hidden vertices
covers them using only neighborhoods contained in the specified set. -/
theorem cover_small {m h} {G : Graph m h} (hm : 6 ≤ m) (correct : Correct G)
    (bound : Bounded G) (U : Finset (P m)) (small : U.card ≤ 2) :
    ∃ (col : Colouring m h) (a : Fin 3), Proper G col ∧
      ∀ i ∈ U, ∃ x : Fin h, i ∈ ports G x ∧ ports G x ⊆ U ∧ col (.inr x) = a := by
  classical
  let X := U.biUnion (helpers G)
  have hx : X.card ≤ 6 := calc
    X.card ≤ ∑ i ∈ U, (helpers G i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ U, 3 := sum_le_sum fun i _ => helpers_le bound i
    _ ≤ 6 := by simp; omega
  let mixed := X.filter fun x => ¬ ports G x ⊆ U
  have pick (x : {x // x ∈ mixed}) : ∃ j, j ∈ ports G x.val ∧ j ∉ U :=
    Finset.not_subset.mp (mem_filter.mp x.property).2
  let T := mixed.attach.image (fun x => (pick x).choose)
  have outside : T ⊆ Uᶜ := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact mem_compl.mpr (pick x).choose_spec.2
  have ht : T.card ≤ m := calc
    T.card ≤ mixed.attach.card := card_image_le
    _ = mixed.card := card_attach
    _ ≤ X.card := card_le_card (filter_subset _ _)
    _ ≤ m := hx.trans hm
  have enough : m ≤ Uᶜ.card := by rw [card_compl]; simp [P]; omega
  obtain ⟨A,hT,hU,hA⟩ := exists_subsuperset_card_eq outside ht enough
  obtain ⟨col,a,hc,hf⟩ := realize correct A hA
  refine ⟨col,a,hc,?_⟩
  intro i hi
  have avoid : col (.inl i) ≠ a := by
    intro e
    have hia : i ∈ A := hf ▸ (by simpa [fiber] using e : i ∈ fiber col a)
    exact (mem_compl.mp (hU hia)) hi
  obtain ⟨x,hix,hcolor⟩ := needs_color (by omega) correct hc avoid
  refine ⟨x,hix,?_,hcolor⟩
  by_contra hn
  have hxm : x ∈ mixed := mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hix⟩⟩,hn⟩
  let z : {x // x ∈ mixed} := ⟨x,hxm⟩
  have jT : (pick z).choose ∈ T := mem_image.mpr ⟨z,mem_attach _ _,rfl⟩
  have hj : (pick z).choose ∈ fiber col a := hf ▸ hT jT
  have equal : col (.inl (pick z).choose) = a := (mem_filter.mp hj).2
  exact hc _ _ (mem_ports.mp (pick z).choose_spec.1) (hcolor.trans equal.symm)

end Threshold3313

namespace Threshold3313
open Finset

theorem private_exists {m h} {G : Graph m h} (hm : 6 ≤ m) (correct : Correct G)
    (bound : Bounded G) (i : P m) : ∃ x, ports G x = {i} := by
  obtain ⟨_,_,_,cov⟩ := cover_small hm correct bound {i} (by simp)
  obtain ⟨x,hx,sub,_⟩ := cov i (mem_singleton_self _)
  exact ⟨x,Subset.antisymm sub (singleton_subset_iff.mpr hx)⟩

theorem pair_exists {m h} {G : Graph m h} (hm : 6 ≤ m) (correct : Correct G)
    (bound : Bounded G) {i j : P m} {x y : Fin h}
    (hi : ∀ z, ports G z = {i} → z = x) (hj : ∀ z, ports G z = {j} → z = y)
    (edge : G.Adj (.inr x) (.inr y)) : ∃ z, ports G z = {i,j} := by
  classical
  obtain ⟨col,a,proper,cov⟩ := cover_small hm correct bound {i,j}
    ((card_insert_le _ _).trans (by simp))
  obtain ⟨u,iu,subu,cu⟩ := cov i (by simp)
  obtain ⟨v,jv,subv,cv⟩ := cov j (by simp)
  by_cases ju : j ∈ ports G u
  · exact ⟨u,Subset.antisymm subu (insert_subset iu (singleton_subset_iff.mpr ju))⟩
  by_cases iv : i ∈ ports G v
  · exact ⟨v,Subset.antisymm subv (insert_subset iv (singleton_subset_iff.mpr jv))⟩
  have eu : u = x := hi u (by
    ext k
    constructor
    · intro hk
      have hh := subu hk
      simp only [mem_insert,mem_singleton] at hh ⊢
      exact hh.resolve_right (fun eq => ju (eq ▸ hk))
    · exact fun hk => singleton_subset_iff.mpr iu hk)
  have ev : v = y := hj v (by
    ext k
    constructor
    · intro hk
      have hh := subv hk
      simp only [mem_insert,mem_singleton] at hh ⊢
      exact hh.resolve_left (fun eq => iv (eq ▸ hk))
    · exact fun hk => singleton_subset_iff.mpr jv hk)
  subst x
  subst y
  exact (proper _ _ edge (cu.trans cv.symm)).elim

section Counts
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem swap (s : Finset A) (t : Finset B) (r : A → B → Prop) [DecidableRel r] :
    (∑ i ∈ s, (t.filter (r i)).card) = ∑ j ∈ t, (s.filter fun i => r i j).card := by
  simp only [card_filter]
  exact sum_comm

def arity (p : B → Finset A) (n : Nat) : Finset B := univ.filter fun x => (p x).card = n
def priv (p : B → Finset A) (i : A) : Finset B := univ.filter fun x => p x = {i}
def solePorts (p : B → Finset A) : Finset A := univ.filter fun i => (priv p i).card = 1

omit [DecidableEq B] in
theorem sole_unique {p : B → Finset A} {f : A → B} (hf : ∀ i, p (f i) = {i})
    {i : A} (hi : i ∈ solePorts p) {x : B} (hx : p x = {i}) : x = f i := by
  classical
  have one : (priv p i).card = 1 := (mem_filter.mp hi).2
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have e (u : B) (hu : p u = {i}) : u = z := by
    have mem : u ∈ priv p i := mem_filter.mpr ⟨mem_univ _,hu⟩
    simpa [hz] using mem
  exact (e x hx).trans (e (f i) (hf i)).symm

omit [DecidableEq B] in
theorem count_private (p : B → Finset A) (f : A → B) (hf : ∀ i, p (f i) = {i}) :
    2*Fintype.card A ≤ (solePorts p).card + (arity p 1).card := by
  classical
  have sum_priv : (∑ i, (priv p i).card) = (arity p 1).card := calc
    _ = ∑ x : B, (univ.filter fun i : A => p x = {i}).card := swap _ _ (fun i x => p x = {i})
    _ = ∑ x : B, (if (p x).card = 1 then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases e : (p x).card = 1
      · obtain ⟨i,hi⟩ := card_eq_one.mp e
        have only : (univ.filter fun k : A => i = k) = {i} := by ext k; simp [eq_comm]
        simpa [hi] using congrArg Finset.card only
      · have none (i : A) : p x ≠ {i} := fun hi => e (by simp [hi])
        simp [e,none]
    _ = _ := (card_filter _ _).symm
  have single : ∑ i : A, (if (priv p i).card = 1 then 1 else 0) = (solePorts p).card :=
    (card_filter _ _).symm
  have each (i : A) : 2 ≤ (if (priv p i).card = 1 then 1 else 0) + (priv p i).card := by
    have pos : 0 < (priv p i).card := card_pos.mpr ⟨f i,mem_filter.mpr ⟨mem_univ _,hf i⟩⟩
    split_ifs <;> omega
  have le := sum_le_sum (s := (univ : Finset A)) (fun i _ => each i)
  rwa [sum_add_distrib, single, sum_priv, sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm] at le

omit [DecidableEq B] in
theorem count_second (p : B → Finset A)
    (hs : ∀ i ∈ solePorts p, ∃ x, i ∈ p x ∧ ((p x).card = 2 ∨ (p x).card = 3)) :
    (solePorts p).card ≤ 2*(arity p 2).card + 3*(arity p 3).card := by
  classical
  let group := fun n => (arity p n).biUnion p
  have sub : solePorts p ⊆ group 2 ∪ group 3 := by
    intro i hi
    obtain ⟨x,hx,e|e⟩ := hs i hi
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩,hx⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩,hx⟩)
  have each (n : Nat) : (group n).card ≤ n*(arity p n).card := calc
    _ ≤ ∑ x ∈ arity p n, (p x).card := card_biUnion_le
    _ = _ := by rw [sum_const_nat (fun x (hx : x ∈ arity p n) => (mem_filter.mp hx).2), mul_comm]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (each 2) (each 3)))

end Counts
end Threshold3313

namespace Threshold3313
open Finset
open scoped Classical
noncomputable section

def FullCap {m h} (G : Graph m h) := ∀ v : V m h,
  (univ.filter (fun u => G.Adj v u)).card + (if ∃ i : P m, v = Sum.inl i then 1 else 0) ≤ 4

theorem adj_sides {m h} (G : Graph m h) (v : V m h) :
    (univ.filter (fun u => G.Adj v u)).card =
    (univ.filter (fun i : P m => G.Adj v (.inl i))).card +
    (univ.filter (fun x : Fin h => G.Adj v (.inr x))).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext u
  cases u <;> simp

/-- A balanced colouring cannot change the colour of just one port. -/
theorem port_rigidity {m h} {G : Graph m h} (correct : Correct G)
    {c c' : Colouring m h} (hc : Proper G c) (hc' : Proper G c') (i : P m)
    (same : ∀ j, j ≠ i → c' (.inl j) = c (.inl j)) : c' (.inl i) = c (.inl i) := by
  by_contra ne
  let d := c' (.inl i)
  have miss : i ∉ fiber c d := fun hi => ne (by simpa [fiber,d] using (show c (.inl i) = d from (mem_filter.mp hi).2).symm)
  have eq : fiber c' d = insert i (fiber c d) := by
    ext j
    by_cases ji : j = i
    · subst j; simp [fiber,d]
    · simp [fiber,same j ji,ji]
  have both := balanced correct hc' d
  rw [eq,card_insert_of_notMem miss,balanced correct hc d] at both
  omega

theorem second_of_private {m h : ℕ} {G : Graph m h} (hm : 6 ≤ m) (deg : FullCap G)
    (correct : Correct G) (i : P m) (p : Fin h) (hp : ports G p = {i}) :
    ∃ y, y ≠ p ∧ i ∈ ports G y ∧ (ports G y).card < 4 := by
  classical
  by_contra non
  let N := univ.filter (fun x : Fin h => G.Adj (.inl i) (.inr x))
  let T := N.erase p
  have member (x : Fin h) : x ∈ N ↔ i ∈ ports G x := by simp [N,G.adj_comm]
  have priv : p ∈ N := (member p).2 (by rw [hp]; simp)
  have maxN : N.card ≤ 3 := by
    have d := deg (.inl i)
    rw [adj_sides] at d
    simp only [Sum.inl.injEq,exists_eq',ite_true] at d
    change _ + N.card + 1 ≤ 4 at d
    omega
  have maxT : T.card ≤ 2 := by
    have e := Finset.card_erase_add_one priv
    change (N.erase p).card ≤ 2
    omega
  have sizes (x : Fin h) (xt : x ∈ T) :
      (ports G x).card = 4 ∧ ∀ y : Fin h, ¬G.Adj (.inr x) (.inr y) := by
    have nx := mem_erase.mp xt
    have four : 4 ≤ (ports G x).card := Nat.le_of_not_gt (fun lt => non ⟨x,nx.1,(member x).mp nx.2,lt⟩)
    have d := deg (.inr x)
    rw [adj_sides] at d
    change (ports G x).card + (univ.filter (fun y : Fin h => G.Adj (.inr x) (.inr y))).card + _ ≤ 4 at d
    refine ⟨by omega,?_⟩
    intro y adj
    have pos : 0 < (univ.filter (fun y : Fin h => G.Adj (.inr x) (.inr y))).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,adj⟩⟩
    omega
  let U := T.biUnion (fun x => (ports G x).erase i)
  have sub : U ⊆ univ.erase i := by
    intro j hj
    obtain ⟨x,_,e⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp e).1,mem_univ _⟩
  have maxU : U.card ≤ m := by
    have e : U.card ≤ ∑ x ∈ T, ((ports G x).erase i).card := card_biUnion_le
    have small (x : Fin h) (xt : x ∈ T) : ((ports G x).erase i).card ≤ 3 := by
      rw [card_erase_of_mem ((member _).mp (mem_erase.mp xt).2),(sizes x xt).1]
    have total := sum_le_sum (s:=T) (fun x hx => small x hx)
    have b : (∑ x ∈ T, ((ports G x).erase i).card) ≤ T.card * 3 := by simpa using total
    exact (e.trans b).trans ((Nat.mul_le_mul_right 3 maxT).trans hm)
  have enough : m ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,UA,AI,cardA⟩ := exists_subsuperset_card_eq sub maxU enough
  obtain ⟨col,a,hc,fib⟩ := realize correct A cardA
  let b := col (.inl i)
  have ba : b ≠ a := by
    intro eq
    have ia : i ∈ fiber col a := by simp [fiber,← eq,b]
    exact (mem_erase.mp (AI (fib ▸ ia))).1 rfl
  have others {j : P m} {x : Fin h} (xt : x ∈ T) (jx : j ∈ ports G x) (ji : j ≠ i) :
      col (.inl j) = a := by
    have hA : j ∈ A := UA (mem_biUnion.mpr ⟨x,xt,mem_erase.mpr ⟨ji,jx⟩⟩)
    rw [←fib] at hA
    simpa [fiber] using hA
  have third : ∀ b c : Fin 3, ∃ d : Fin 3, d ≠ b ∧ d ≠ c := by decide
  obtain ⟨d,db,dp⟩ := third b (col (.inr p))
  let marked (x : Fin h) := x ∈ T ∧ col (.inr x) = d
  let next : Colouring m h := Sum.elim (fun j => if j = i then d else col (.inl j))
    (fun x => if marked x then b else col (.inr x))
  have ph {j : P m} {x : Fin h} (jx : G.Adj (.inl j) (.inr x)) :
      next (.inl j) ≠ next (.inr x) := by
    have owner : j ∈ ports G x := mem_ports.mpr jx.symm
    by_cases mk : marked x
    · by_cases ji : j = i
      · simpa [next,ji,mk] using db
      · simpa [next,ji,mk,others mk.1 owner ji] using ba.symm
    · by_cases ji : j = i
      · subst j
        have xd : d ≠ col (.inr x) := by
          by_cases xp : x = p
          · simpa [xp] using dp
          · exact fun e => mk ⟨mem_erase.mpr ⟨xp,(member _).2 owner⟩,e.symm⟩
        simpa [next,mk] using xd
      · simpa [next,ji,mk] using hc _ _ jx
  have hn : Proper G next := by
    intro v w adj
    cases v with
    | inl j =>
      cases w with
      | inl l => exact ((indepPorts (by omega) correct j l) adj).elim
      | inr x => exact ph adj
    | inr x =>
      cases w with
      | inl j => exact (ph adj.symm).symm
      | inr y =>
        have nx : ¬marked x := fun mk => (sizes x mk.1).2 y adj
        have ny : ¬marked y := fun mk => (sizes y mk.1).2 x adj.symm
        simpa [next,nx,ny] using hc _ _ adj
  have eq := port_rigidity correct hc hn i (fun j ji => by simp [next,ji])
  exact db (by simpa [next,b] using eq)

end
end Threshold3313

namespace Prune3313

open scoped Classical

abbrev Ports (m : ℕ) := Fin (3*m)
abbrev Vert (m h : ℕ) := Ports m ⊕ Fin h
abbrev Graph (m h : ℕ) := SimpleGraph (Vert m h)

noncomputable abbrev Neighbors {m h : ℕ} (G : Graph m h) (v : Vert m h) :=
  Finset.univ.filter (fun u => G.Adj v u)

abbrev Bounded {m h : ℕ} (G : Graph m h) : Prop :=
  ∀ v : Vert m h, (Neighbors G v).card +
    (if ∃ i : Ports m, v = Sum.inl i then 1 else 0) ≤ 4

abbrev Accepts {m h : ℕ} (G : Graph m h) (S : Finset (Ports m)) : Prop :=
  ∃ (col : Vert m h → Fin 3) (a : Fin 3),
    (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a

abbrev Threshold {m h : ℕ} (G : Graph m h) : Prop :=
  ∀ S : Finset (Ports m), S.card ≤ 2*m ↔ Accepts G S

abbrev MinHidden {m h : ℕ} (G : Graph m h) : Prop :=
  ∀ x : Fin h, 3 ≤ (Neighbors G (.inr x)).card

private def skip {m h : ℕ} (p : Fin (h+1)) : Vert m h → Vert m (h+1) :=
  Sum.map id p.succAbove

private theorem skip_cases {m h : ℕ} (p : Fin (h+1)) (v : Vert m (h+1)) :
    v = .inr p ∨ ∃ u : Vert m h, skip p u = v := by
  cases v with
  | inl i => exact Or.inr ⟨.inl i, rfl⟩
  | inr j =>
    by_cases hj : j = p
    · exact Or.inl (congrArg Sum.inr hj)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact Or.inr ⟨.inr i, rfl⟩

private theorem bounded_remove {m h : ℕ} (G : Graph m (h+1)) (p : Fin (h+1))
    (bound : Bounded G) : Bounded (G.comap (skip p)) := by
  intro v
  have degree : (Neighbors (G.comap (skip p)) v).card ≤ (Neighbors G (skip p v)).card := by
    apply Finset.card_le_card_of_injOn (skip p)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · exact (Sum.map_injective.mpr ⟨Function.injective_id, Fin.succAbove_right_injective⟩).injOn
  have original := bound (skip p v)
  have tag : (if ∃ i : Ports m, v = Sum.inl i then 1 else 0 : ℕ) =
      (if ∃ i : Ports m, skip p v = Sum.inl i then 1 else 0) := by
    cases v <;> simp [skip]
  rw [tag]
  exact (Nat.add_le_add_right degree _).trans original

private theorem accepts_remove {m h : ℕ} (G : Graph m (h+1)) (p : Fin (h+1))
    (low : (Neighbors G (.inr p)).card ≤ 2) (S : Finset (Ports m)) :
    Accepts (G.comap (skip p)) S ↔ Accepts G S := by
  classical
  constructor
  · rintro ⟨col, a, proper, avoid⟩
    let add (c : Fin 3) : Vert m (h+1) → Fin 3 :=
      Sum.elim (fun i => col (.inl i)) (p.insertNth c (fun i => col (.inr i)))
    have old (c : Fin 3) (u : Vert m h) : add c (skip p u) = col u := by
      cases u with
      | inl => rfl
      | inr => exact Fin.insertNth_apply_succAbove _ _ _ _
    have at_p (c : Fin 3) : add c (.inr p) = c := Fin.insertNth_apply_same _ _ _
    let used := (Neighbors G (.inr p)).image (add 0)
    have count : used.card ≤ 2 := Finset.card_image_le.trans low
    obtain ⟨fresh, hf⟩ : ∃ c : Fin 3, c ∉ used := by
      by_contra! all
      have eq : used = Finset.univ := Finset.eq_univ_of_forall all
      simp [eq] at count
    have sep (u : Vert m h) (hu : G.Adj (.inr p) (skip p u)) : fresh ≠ col u := by
      intro he
      apply hf
      exact Finset.mem_image.mpr ⟨skip p u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        (old 0 u).trans he.symm⟩
    refine ⟨add fresh, a, ?_, avoid⟩
    intro u v huv
    rcases skip_cases p u with rfl | ⟨u',rfl⟩ <;> rcases skip_cases p v with rfl | ⟨v',rfl⟩
    · exact False.elim (G.irrefl huv)
    · simpa only [at_p, old] using sep v' huv
    · simpa only [at_p, old] using (sep u' huv.symm).symm
    · simpa only [old] using proper u' v' huv
  · rintro ⟨col, a, proper, avoid⟩
    exact ⟨col ∘ skip p, a, fun u v huv => proper _ _ huv, avoid⟩

theorem prune {m : ℕ}
    (core : ∀ d (G : Graph m d), Bounded G → Threshold G → MinHidden G → 102*m < 23*d)
    (h : ℕ) (G : Graph m h) (bound : Bounded G) (thresh : Threshold G) :
    102*m < 23*h := by
  induction h with
  | zero => exact core 0 G bound thresh (fun i => Fin.elim0 i)
  | succ h ih =>
    by_cases all : MinHidden G
    · exact core _ G bound thresh all
    · obtain ⟨p, hp⟩ : ∃ p : Fin (h+1), (Neighbors G (.inr p)).card ≤ 2 := by
        by_contra! missing
        exact all (fun p => by have := missing p; omega)
      have threshold' : Threshold (G.comap (skip p)) :=
        fun S => (thresh S).trans (accepts_remove G p hp S).symm
      have smaller := ih _ (bounded_remove G p bound) threshold'
      omega

end Prune3313

namespace SoleEdges3313

open scoped Classical
open Finset

theorem bound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : B → Finset A) (f : A → B) (hf : ∀ i, p (f i) = {i})
    (K : Finset A) (J : SimpleGraph B)
    (witness : ∀ i ∈ K, ∀ j ∈ K, J.Adj (f i) (f j) → ∃ z, p z = {i,j}) :
    let S := K.image f
    ∑ x ∈ S, (S.filter (J.Adj x)).card ≤ 2 * (univ.filter (fun z => (p z).card = 2)).card := by
  classical
  let two := univ.filter (fun z => (p z).card = 2)
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg p h
    simpa only [hf, singleton_inj] using eq
  have localBound (i : A) (hi : i ∈ K) :
      ((K.image f).filter (J.Adj (f i))).card ≤ (two.filter (fun z => i ∈ p z)).card := by
    let adj := K.filter (fun j => J.Adj (f i) (f j))
    have image_eq : (K.image f).filter (J.Adj (f i)) = adj.image f := by
      ext x
      constructor
      · intro hx
        obtain ⟨hmem, ha⟩ := mem_filter.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, ha⟩, rfl⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
    rw [image_eq]
    refine card_image_le.trans ?_
    have w (j : adj) : ∃ z, p z = {i,j.val} :=
      witness i hi j.val (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
    let z (j : adj) := (w j).choose
    have hz (j : adj) : p (z j) = {i,j.val} := (w j).choose_spec
    have ne (j : adj) : i ≠ j.val := by
      intro h
      have ha := (mem_filter.mp j.property).2
      rw [h] at ha
      exact J.irrefl ha
    let mapHelper (j : adj) : two.filter (fun v => i ∈ p v) :=
      ⟨z j, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hz, ne]⟩, by simp [hz]⟩⟩
    have one : Function.Injective mapHelper := by
      intro j j' eq
      have e : z j = z j' := congrArg Subtype.val eq
      have hj : j.val ∈ p (z j') := by rw [← e, hz]; simp
      rw [hz] at hj
      exact Subtype.ext (by simpa [Ne.symm (ne j)] using hj)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mapHelper one
  dsimp only
  rw [sum_image (fun _ _ _ _ h => inj h)]
  calc
    _ ≤ ∑ i ∈ K, (two.filter (fun z => i ∈ p z)).card := sum_le_sum localBound
    _ = ∑ z ∈ two, (K.filter (fun i => i ∈ p z)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _z ∈ two, 2 := by
      apply sum_le_sum
      intro z hz
      have sub : K.filter (fun i => i ∈ p z) ⊆ p z := fun _ hi => (mem_filter.mp hi).2
      exact (card_le_card sub).trans (mem_filter.mp hz).2.le
    _ = _ := by simp [two, Nat.mul_comm]

end SoleEdges3313

namespace SpokeCount3313

open Finset
open scoped Classical
noncomputable section

variable {P H : Type*} [Fintype P] [Fintype H]

def count (ports : H → Finset P) (j : ℕ) : ℕ :=
  (univ.filter (fun x => (ports x).card = j)).card

def adjIn (G : SimpleGraph H) (S : Finset H) (x : H) : Finset H :=
  S.filter (G.Adj x)

omit [Fintype P] in
private theorem sum_by_count (ports : H → Finset P) (bounded : ∀ x, (ports x).card ≤ 4)
    (w : ℕ → ℕ) :
    ∑ x, w (ports x).card =
      w 0*count ports 0 + w 1*count ports 1 + w 2*count ports 2 +
      w 3*count ports 3 + w 4*count ports 4 := by
  classical
  simp only [count,card_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hx := bounded x
  generalize (ports x).card = c at hx ⊢
  interval_cases c <;> simp

omit [Fintype H] in
private theorem cross (G : SimpleGraph H) (S T : Finset H) :
    ∑ x ∈ S, (adjIn G T x).card = ∑ y ∈ T, (adjIn G S y).card := by
  classical
  simp only [adjIn,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [G.adj_comm x y]

private theorem degrees_split (G : SimpleGraph H) (S T : Finset H) :
    (∑ x ∈ T, (adjIn G univ x).card) =
      (∑ x ∈ T, (adjIn G S x).card) + (∑ x ∈ T, (adjIn G Sᶜ x).card) := by
  classical
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [adjIn,card_filter]
  exact (Finset.sum_add_sum_compl S _).symm

omit [Fintype H] in
private theorem no_internal_edge (G : SimpleGraph H) (S : Finset H)
    (empty : (∑ x ∈ S, (adjIn G S x).card) = 0) {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) : ¬G.Adj x y := by
  intro edge
  have pos : 0 < (adjIn G S x).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩
  have le := single_le_sum (f := fun z => (adjIn G S z).card) (fun _ _ => Nat.zero_le _) hx
  omega

/-- Double count hidden edges incident to sole private helpers. At equality
every hidden edge joins such a helper to its complement. -/
theorem bounds (ports : H → Finset P) (G : SimpleGraph H) (S : Finset H)
    (privateS : ∀ x ∈ S, (ports x).card = 1)
    (privateCount : 2*Fintype.card P ≤ S.card + count ports 1)
    (secondCount : S.card ≤ 2*count ports 2 + 3*count ports 3)
    (soleEdges : (∑ x ∈ S, (adjIn G S x).card) ≤ 2*count ports 2)
    (minimum : ∀ x, 3 ≤ (ports x).card + (adjIn G univ x).card)
    (maximum : ∀ x, (ports x).card + (adjIn G univ x).card ≤ 4) :
    34*Fintype.card P + count ports 2 + 23*count ports 4 + 15*count ports 0 ≤ 23*Fintype.card H ∧
      (34*Fintype.card P = 23*Fintype.card H →
        ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) := by
  classical
  have bounded (x : H) : (ports x).card ≤ 4 := by have := maximum x; omega
  have sumCard : Fintype.card H = count ports 0 + count ports 1 + count ports 2 +
      count ports 3 + count ports 4 := by
    simpa using sum_by_count ports bounded (fun _ => 1)
  let cap := fun x : H => 4-(ports x).card
  have totalCap : (∑ x, cap x) =
      4*count ports 0 + 3*count ports 1 + 2*count ports 2 + count ports 3 := by
    simpa only [Nat.reduceSub,cap,one_mul,zero_mul,add_zero] using
      sum_by_count ports bounded (4-·)
  have soleCap : (∑ x ∈ S, cap x) = 3*S.card := by
    calc
      _ = ∑ _x ∈ S, 3 := sum_congr rfl (fun x hx => by simp [cap,privateS x hx])
      _ = _ := by simp [Nat.mul_comm]
  have capacity := Finset.sum_add_sum_compl (s := S) (f := cap)
  rw [soleCap,totalCap] at capacity
  have soleDeg : 2*S.card ≤ ∑ x ∈ S,(adjIn G univ x).card := by
    calc
      _ = ∑ _x ∈ S, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun x hx => by have := minimum x; rw [privateS x hx] at this; omega)
  have otherDeg : (∑ x ∈ Sᶜ,(adjIn G univ x).card) ≤ ∑ x ∈ Sᶜ, cap x :=
    sum_le_sum (fun x _ => by dsimp [cap]; have := maximum x; omega)
  have fromS := degrees_split G S S
  rw [cross G S Sᶜ] at fromS
  have fromOther := degrees_split G S Sᶜ
  constructor
  · omega
  · intro tight x y edge
    have inside : (∑ x ∈ S, (adjIn G S x).card) = 0 := by omega
    have outside : (∑ x ∈ Sᶜ, (adjIn G Sᶜ x).card) = 0 := by omega
    constructor
    · exact fun hx hy => no_internal_edge G S inside hx hy edge
    · intro hy
      by_contra hx
      exact no_internal_edge G Sᶜ outside (mem_compl.mpr hx) (mem_compl.mpr hy) edge

omit [Fintype H] in
theorem strict_of_not_bipartite (G : SimpleGraph H) (S : Finset H) {n t : ℕ}
    (le : n ≤ t) (tight : n = t → ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S))
    (nonbip : ¬ ∃ b : H → Bool, ∀ x y, G.Adj x y → b x ≠ b y) : n < t := by
  classical
  apply lt_of_le_of_ne le
  intro eq
  apply nonbip
  refine ⟨fun x => decide (x∈S),fun x y e => ?_⟩
  have split := tight eq x y e
  by_cases hx : x ∈ S
  · simp [hx,split.mp hx]
  · have hy : y ∈ S := Classical.byContradiction fun h => hx (split.mpr h)
    simp [hx,hy]

end
end SpokeCount3313

namespace Threshold3313
open Finset
open scoped Classical
noncomputable section

def inside {m h} (G : Graph m h) : SimpleGraph (Fin h) :=
  G.comap (Sum.inr : Fin h → V m h)

theorem hidden_not_bipartite {m h} {G : Graph m h} (hm : 2 ≤ m) (correct : Correct G) :
    ¬ ∃ b : Fin h → Bool, ∀ x y, (inside G).Adj x y → b x ≠ b y := by
  classical
  rintro ⟨b,hb⟩
  let col : Colouring m h := Sum.elim (fun _ => 2) (fun x => if b x then 1 else 0)
  have hc : Proper G col := by
    intro u v e
    cases u with
    | inl i =>
      cases v with
      | inl j => exact (indepPorts hm correct i j e).elim
      | inr y => cases hy : b y <;> simp [col,hy]
    | inr x =>
      cases v with
      | inl j => cases hx : b x <;> simp [col,hx]
      | inr y =>
        have ne := hb x y e
        cases hx : b x <;> cases hy : b y <;> simp_all [col]
  have lim := (correct univ).2 ⟨col,0,hc,by simp [col]⟩
  simp [P] at lim
  omega

theorem core {m h} (hm : 6 ≤ m) (G : Graph m h) (bound : FullCap G)
    (correct : Correct G) (minimum : Prune3313.MinHidden G) :
    102*m < 23*h ∧ 102*m + SpokeCount3313.count (ports G) 2 +
      23*SpokeCount3313.count (ports G) 4 + 15*SpokeCount3313.count (ports G) 0 ≤ 23*h := by
  classical
  have cb : Bounded G := bound
  choose f hf using private_exists hm correct cb
  let p := ports G
  let K := solePorts p
  let S := K.image f
  let J := inside G
  have inj : Function.Injective f := by
    intro i j e
    have eq : ({i} : Finset (P m)) = {j} := (hf i).symm.trans ((congrArg p e).trans (hf j))
    simpa using eq
  have sc : S.card = K.card := card_image_of_injective _ inj
  have s1 (x) (hx : x ∈ S) : (p x).card = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [p,hf i]
  have c1 : 2*Fintype.card (P m) ≤ S.card + SpokeCount3313.count p 1 := by
    rw [sc]
    exact count_private p f hf
  have c2 : S.card ≤ 2*SpokeCount3313.count p 2 + 3*SpokeCount3313.count p 3 := by
    rw [sc]
    apply count_second
    intro i hi
    obtain ⟨y,ne,mem,lt⟩ := second_of_private hm bound correct i (f i) (hf i)
    have pos := card_pos.mpr ⟨i,mem⟩
    have notone : (ports G y).card ≠ 1 := by
      intro one
      obtain ⟨j,ej⟩ := card_eq_one.mp one
      have e : i = j := by simpa [ej] using mem
      exact ne (sole_unique (p := p) hf hi (e ▸ ej))
    exact ⟨y,mem,by dsimp [p]; omega⟩
  have edgeCover : ∀ i ∈ K, ∀ j ∈ K, J.Adj (f i) (f j) → ∃ z, p z = {i,j} := by
    intro i hi j hj edge
    exact pair_exists hm correct cb (fun _ hx => sole_unique (p := p) hf hi hx)
      (fun _ hy => sole_unique (p := p) hf hj hy) edge
  have se := SoleEdges3313.bound p f hf K J edgeCover
  have split (x : Fin h) : (Prune3313.Neighbors G (.inr x)).card =
      (p x).card + (SpokeCount3313.adjIn J univ x).card := adj_sides G (.inr x)
  have lo (x) := (minimum x).trans_eq (split x)
  have hi (x : Fin h) : (p x).card + (SpokeCount3313.adjIn J univ x).card ≤ 4 := by
    rw [← split]
    have cap := bound (.inr x)
    simpa [Prune3313.Neighbors] using cap
  obtain ⟨strong,tight⟩ := SpokeCount3313.bounds p J S s1 c1 c2 se lo hi
  have le : 34 * Fintype.card (P m) ≤ 23 * Fintype.card (Fin h) := by omega
  have strict := SpokeCount3313.strict_of_not_bipartite J S le tight
    (hidden_not_bipartite (by omega) correct)
  simp only [p,P,Fintype.card_fin] at strict strong
  constructor <;> omega

end
end Threshold3313

end PEqualNP.Outside.L_lib_3313_aux

open PEqualNP.Outside.L_lib_3313_aux in
theorem PEqualNP.Outside.L_lib_3313 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h : Nat), 6 ≤ m →
  let P := Fin (3*m)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
       (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ 4) →
    (∀ S : Finset P, S.card ≤ 2*m ↔ ∃ (col : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) →
    let ports := fun (x : Fin h) => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    let count := fun (k : Nat) => (Finset.univ.filter (fun x : Fin h => (ports x).card = k)).card
    102*m < 23*h ∧
      ((∀ x : Fin h, 3 ≤ (Finset.univ.filter (fun v : V => G.Adj (Sum.inr x) v)).card) →
        102*m + count 2 + 23*count 4 + 15*count 0 ≤ 23*h) := by
  classical
  intro m h hm
  dsimp only
  intro G deg correct
  have cap : Threshold3313.FullCap G := by
    intro v
    convert deg v using 1 <;> congr!
  constructor
  · apply Prune3313.prune (m := m) _ h G cap correct
    intro d H hdeg hcorrect hmin
    exact (Threshold3313.core hm H hdeg hcorrect hmin).1
  · intro minimum
    have lo : Prune3313.MinHidden G := by
      intro x
      convert minimum x using 1 <;> congr!
    have strong := (Threshold3313.core hm G cap correct lo).2
    unfold SpokeCount3313.count Threshold3313.ports at strong
    convert strong using 1 <;> congr!
