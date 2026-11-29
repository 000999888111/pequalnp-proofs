import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1887

-- Bank lemmas adapted from lean/PEqualNP/Outside/L_lib_1864.lean at bff40b787c5bd9b8ad217d956920ee5421daeef5.
abbrev Col (n : Nat) := Finset (Fin n)
def independent (A : Col n) := ∀ x ∈ A, finRotate n x ∉ A
def pool (q : Nat) (G : Col n) := ∃ A : Col n, independent A ∧ A.card=q+1 ∧ q≤(A ∩ G).card
theorem rotateVal (x : Fin n) : (finRotate n x).val=(x.val+1)%n := by
  have := x.neZero
  rw [finRotate_apply,Fin.val_add]
  simp [Nat.add_mod_mod]


def move (A : Col n) := A.map (finRotate n).toEmbedding
def diff (X Y : Finset α) [DecidableEq α] := (X\Y)∪(Y\X)
def pattern {J : Type} [Fintype J] (P : J → Col n) (x : Fin n) := Finset.univ.filter (fun j => x ∈ P j)
def load {J : Type} [Fintype J] (P : J → Col n) (x : Fin n) := (pattern P x).card
def score {J : Type} [Fintype J] (P : J → Col n) (U : Col n) :=
  (Finset.univ.filter (fun j=> (U ∩ P j).card % 2 ≠ (move U ∩ P j).card % 2)).card

theorem memMove (A : Col n) (x : Fin n) :
    x ∈ move A  ↔  (finRotate n).symm x  ∈  A := by
  change x ∈ A.map _  ↔  _
  rw [←Finset.mem_map_equiv]
theorem memMoveRot (A : Col n) (x : Fin n) : finRotate n x ∈ move A  ↔  x ∈ A := by rw [memMove,Equiv.symm_apply_apply]
theorem moveSpec (A : Col n) : move A=Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ A, x.val=(y.val+1)%n) := by
  ext x
  simp only [move,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y,hy,rotateVal y⟩
  · rintro ⟨y,hy,h⟩;exact ⟨y,hy,Fin.ext ((rotateVal y).trans h.symm)⟩

theorem dpar (X Y P : Col n) :
    ((diff X Y ∩ P).card)%2=((X ∩ P).card+(Y ∩ P).card)%2 := by
  let A:=X ∩ P;let B:=Y ∩ P
  have eq : diff X Y ∩ P=(A \ B)∪(B \ A) := by ext;simp [diff,A,B];tauto
  have dis : Disjoint (A \ B) (B \ A) := by rw [Finset.disjoint_left];simp;tauto
  have l:=Finset.card_sdiff_add_card_inter A B;have r:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at r;rw [eq,Finset.card_union_of_disjoint dis]
  change _=(A.card+B.card)%2;omega

theorem pairTest {x y : Fin n} (ne : x ≠ y) (U P : Col n) (ends : diff U (move U)={x,y}) :
    ((U ∩ P).card % 2 ≠ (move U ∩ P).card % 2)  ↔  ¬(x ∈ P  ↔  y ∈ P) := by
  have h:=dpar U (move U) P;rw [ends] at h
  by_cases a:x ∈ P <;> by_cases b:y ∈ P <;> simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
    Finset.singleton_inter_of_mem,Finset.singleton_inter_of_notMem,a,b,ne] at h ⊢ <;> omega

theorem cutPair {x y : Fin n} (lt : x<y) :
    ∃ U : Col n, U.Nonempty ∧ U ≠ Finset.univ ∧ diff U (move U)={x,y} := by
  let U:=Finset.Ico x y
  have eq : move U=Finset.Ioc x y := by
    ext t
    simp only [move,U,Finset.mem_map,Finset.mem_Ico,Finset.mem_Ioc]
    constructor
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      have val : (finRotate n i).val=i.val+1 := (rotateVal i).trans (Nat.mod_eq_of_lt (by omega))
      change x.val < (finRotate n i).val ∧ (finRotate n i).val ≤ y.val
      omega
    · rintro ⟨lo,hi⟩
      let i : Fin n := ⟨t.val-1,by omega⟩
      refine ⟨i,⟨show x.val ≤ t.val-1 by omega,show t.val-1<y.val by omega⟩,Fin.ext ?_⟩
      rw [show ((finRotate n).toEmbedding i).val=(i.val+1)%n from rotateVal i]
      have h : i.val+1=t.val := by dsimp [i];omega
      rw [h,Nat.mod_eq_of_lt t.isLt]
  refine ⟨U,⟨x,Finset.mem_Ico.mpr ⟨le_rfl,lt⟩⟩,?_,?_⟩
  · intro full;have h : y ∈ U := full ▸ Finset.mem_univ _
    exact lt_irrefl y (Finset.mem_Ico.mp h).2
  · rw [eq]
    ext z
    simp only [diff,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · left;exact le_antisymm (by by_contra! h;exact h2 ⟨h,h1.2.le⟩) h1.1
      · right;exact le_antisymm h1.2 (by by_contra! h;exact h2 ⟨h1.1.le,h⟩)
    · rintro (rfl|rfl) <;> simp [lt,ne_of_lt lt]

theorem pairSeparation {J : Type} [Fintype J] [DecidableEq J] (P : J → Col n) (r : Nat)
    (works : ∀ U : Col n, U.Nonempty  →  U ≠ Finset.univ  →  r ≤ score P U)
    (x y : Fin n) (ne : x ≠ y) : r ≤ (diff (pattern P x) (pattern P y)).card := by
  suffices step : ∀ a b : Fin n, a<b  →  r ≤ (diff (pattern P a) (pattern P b)).card by
    rcases lt_or_gt_of_ne ne with l|l
    · exact step x y l
    · simpa [diff,Finset.union_comm] using step y x l
  intro a b lt
  obtain ⟨U,non,prop,ends⟩:=cutPair lt
  have eq : Finset.univ.filter (fun j=> (U ∩ P j).card % 2 ≠ (move U ∩ P j).card % 2)=diff (pattern P a) (pattern P b) := by
    ext j
    simp only [diff,pattern,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff,pairTest lt.ne U _ ends]
    tauto
  exact (works U non prop).trans_eq (congrArg Finset.card eq)

open scoped BigOperators

theorem diffCount {α : Type*} [DecidableEq α] (A B : Finset α) :
    (diff A B).card + 2*(A∩B).card=A.card+B.card := by
  have dis : Disjoint (A\B) (B\A) := by rw [Finset.disjoint_left];simp;tauto
  have l:=Finset.card_sdiff_add_card_inter A B
  have r:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at r
  rw [diff,Finset.card_union_of_disjoint dis];omega

theorem rotateDiff (A : Col n) : (diff A (move A)).card=2*(A\move A).card := by
  have a:=diffCount A (move A)
  have b:=Finset.card_sdiff_add_card_inter A (move A)
  have c : (move A).card=A.card := Finset.card_map _
  omega

theorem cardByIndicators {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    A.card = ∑ x : α, if x∈A then 1 else 0 := by simp

theorem sumJumps {P : Fin h → Col n} :
    (∑ x : Fin n, (diff (pattern P x) (pattern P ((finRotate n).symm x))).card) =
      ∑ j, 2*((P j)\move (P j)).card := by
  simp_rw [←rotateDiff,cardByIndicators]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  simp [diff,pattern,memMove]

theorem rotateNe (hn : 2≤n) (x : Fin n) : (finRotate n).symm x≠x := by
  intro eq
  have rot : finRotate n x=x := (congrArg (finRotate n) eq).symm.trans ((finRotate n).apply_symm_apply x)
  have t := (rotateVal x).symm.trans (congrArg Fin.val rot)
  by_cases last : x.val+1<n
  · rw [Nat.mod_eq_of_lt last] at t;omega
  · have e : x.val+1=n := by omega
    rw [e,Nat.mod_self] at t;omega

theorem firstOfRuns (B : Col n) : independent (B\move B) := by
  intro x hx hy
  exact (Finset.mem_sdiff.mp hy).2 ((memMoveRot B x).mpr (Finset.mem_sdiff.mp hx).1)

theorem necessary {n k h : Nat} (hn : 2≤n) (G : Col n) (P : Fin h → Col n)
    (arcs : ∀ j, ((P j)\move (P j)).card ≤ 1)
    (cap : ∀ x, load P x ≤ k+1+(if x∈G then 1 else 0))
    (works : ∀ U : Col n, U.Nonempty → U≠Finset.univ → 2*k+1 ≤ score P U) :
    (2*k+1)*n ≤ 2*h ∧ pool ((k+1)*n-1-h) G := by
  let B := Finset.univ.filter (fun x : Fin n => load P x % 2=k % 2)
  let T := diff B (move B)
  let d := fun x : Fin n => (diff (pattern P x) (pattern P ((finRotate n).symm x))).card
  have budget : (∑ x, d x) ≤ 2*h := by
    change (∑ x, (diff ..).card) ≤ _
    rw [sumJumps]
    calc
      _ ≤ ∑ _j : Fin h, 2 := Finset.sum_le_sum (fun j _ => by have := arcs j;omega)
      _ = 2*h := by simp [Nat.mul_comm]
  have base (x : Fin n) : 2*k+1 ≤ d x :=
    pairSeparation P _ works _ _ (Ne.symm (rotateNe hn x))
  have first : (2*k+1)*n ≤ 2*h := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => base x)
    simpa [Nat.mul_comm] using t.trans budget
  refine ⟨first,?_⟩
  by_cases trivial : (k+1)*n-1-h=0
  · rw [trivial]
    let x : Fin n := ⟨0, by omega⟩
    refine ⟨{x}, ?_, by simp, by omega⟩
    intro y hy hz
    have ey : y = x := Finset.mem_singleton.mp hy
    have ez : finRotate n y = x := Finset.mem_singleton.mp hz
    apply rotateNe hn x
    calc
      (finRotate n).symm x = y := by rw [← ez, Equiv.symm_apply_apply]
      _ = x := ey
  have strengthened (x : Fin n) : 2*k+2 ≤ d x + (if x∈T then 1 else 0) := by
    have lower := base x
    by_cases mem : x∈T
    · simp [mem];omega
    · simp [mem]
      have par : load P x % 2 = load P ((finRotate n).symm x)%2 := by
        simp only [T,diff,B,Finset.mem_union,Finset.mem_sdiff,memMove,Finset.mem_filter,
          Finset.mem_univ,true_and] at mem
        omega
      have cnt := diffCount (pattern P x) (pattern P ((finRotate n).symm x))
      change d x + _ = load P x + load P ((finRotate n).symm x) at cnt
      omega
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => strengthened x)
  rw [Finset.sum_add_distrib (f:=d),←cardByIndicators] at tot
  have big : (2*k+2)*n ≤ 2*h+2*(B\move B).card := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
    change n*(2*k+2) ≤ (∑ x, d x)+(diff B (move B)).card at tot
    rw [Nat.mul_comm n,rotateDiff] at tot
    omega
  have room : (k+1)*n-1-h+1 ≤ (B\move B).card := by
    rw [show 2*k+2=2*(k+1) by omega, Nat.mul_assoc] at big
    omega
  obtain ⟨A,sub,sz⟩:=Finset.exists_subset_card_eq room
  refine ⟨A,fun x hx hy => firstOfRuns B x (sub hx) (sub hy),sz,?_⟩
  have small (x) (hx : x∈A\G) : load P x≤k := by
    rcases Finset.mem_sdiff.mp hx with ⟨a,b⟩
    have p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (sub a)).1).2
    have v := cap x;rw [if_neg b] at v;omega
  have unique : (A\G).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have lb:=pairSeparation P _ works x y ne
    have cnt:=diffCount (pattern P x) (pattern P y)
    have sx:=small x hx;have sy:=small y hy
    unfold load at sx sy;omega
  have total:= Finset.card_sdiff_add_card_inter A G
  omega



def symbol (A : Col n) (e x : Fin n) : Col n :=
  if x=e then ∅ else if x∈A then {(finRotate n).symm x,finRotate n x} else {x}

theorem rotStep (x : Fin n) : (finRotate n x).val=x.val+1 ∨
    (x.val+1=n ∧ (finRotate n x).val=0) := by
  rw [rotateVal]
  by_cases small : x.val+1<n
  · exact Or.inl (Nat.mod_eq_of_lt small)
  · have t : x.val+1=n := by omega
    simp [t]

theorem fourCycle {x : Fin n} (cycle : finRotate n (finRotate n (finRotate n (finRotate n x)))=x) : n≤4 := by
  have a:=rotStep x;have b:=rotStep (finRotate n x)
  have c:=rotStep (finRotate n (finRotate n x))
  have d:=rotStep (finRotate n (finRotate n (finRotate n x)))
  rw [cycle] at d;omega

theorem neighboursNe (hn : 3≤n) (x : Fin n) : (finRotate n).symm x ≠ finRotate n x := by
  intro eq
  have two := (congrArg (finRotate n) eq).symm.trans ((finRotate n).apply_symm_apply x)
  have a:=rotStep x;have b:=rotStep (finRotate n x)
  rw [two] at b;omega

theorem symbolCore {A : Col n} {e : Fin n} (free : independent A)
    (x c : Fin n) (hc : c∈symbol A e x) : c∉A := by
  unfold symbol at hc
  split at hc
  · simpa using hc
  split at hc
  next hx =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · intro h; exact free _ h (((finRotate n).apply_symm_apply x).symm ▸ hx)
    · exact free _ hx
  next hx => simpa using (show c=x from Finset.mem_singleton.mp hc) ▸ hx

theorem symbolInjective {A : Col n} {e : Fin n} (he : e∈A) (room : 2*A.card ≤ n) :
    Function.Injective (symbol A e) := by
  have pair {x : Fin n} (hx : x∈A) (xe : x≠e) : (symbol A e x).card=2 := by
    have sz : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x,hx,e,he,xe⟩
    rw [symbol,if_neg xe,if_pos hx,Finset.card_pair (neighboursNe (by omega) x)]
  have zero (x : Fin n) : (symbol A e x).card=0 ↔ x=e := by
    by_cases xe : x=e
    · simp [symbol,xe]
    by_cases hx : x∈A
    · simp [pair hx xe,xe]
    · simp [symbol,hx,xe]
  intro x y eq
  by_contra ne
  have ce := congrArg Finset.card eq
  have xe : x≠e := by intro t;exact ne (t.trans ((zero y).mp (ce ▸ (zero x).mpr t)).symm)
  have ye : y≠e := by intro t;exact ne (((zero x).mp (ce.symm ▸ (zero y).mpr t)).trans t.symm)
  by_cases hx : x∈A <;> by_cases hy : y∈A
  · have three : 3≤A.card := by
      have sub : {x,y,e} ⊆ A := by simpa [Finset.insert_subset_iff] using And.intro hx (And.intro hy he)
      simpa [ne,xe,ye] using Finset.card_le_card sub
    simp only [symbol,if_neg xe,if_neg ye,if_pos hx,if_pos hy] at eq
    have p : (finRotate n).symm x = finRotate n y := by
      have h : (finRotate n).symm x ∈ ({(finRotate n).symm y,finRotate n y} : Col n) :=
        eq ▸ Finset.mem_insert_self ..
      exact (Finset.mem_insert.mp h).resolve_left (fun q => ne ((finRotate n).symm.injective q))
        |> Finset.mem_singleton.mp
    have s : (finRotate n).symm y = finRotate n x := by
      have h : (finRotate n).symm y ∈ ({(finRotate n).symm x,finRotate n x} : Col n) :=
        eq.symm ▸ Finset.mem_insert_self ..
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp h).resolve_left (fun q => ne (((finRotate n).symm.injective q).symm)))
    have p' := (congrArg (finRotate n) p).symm.trans ((finRotate n).apply_symm_apply x)
    have s' := (congrArg (finRotate n) s).symm.trans ((finRotate n).apply_symm_apply y)
    have t := fourCycle (x:=x) (by rw [s',p'])
    omega
  · rw [pair hx xe] at ce; simp [symbol,ye,hy] at ce
  · rw [pair hy ye] at ce; simp [symbol,xe,hx] at ce
  · simpa [symbol,xe,ye,hx,hy,ne] using eq



def row (A : Col n) (e c : Fin n) := Finset.univ.filter (fun x => c∈symbol A e x)
@[simp] theorem inRow {A : Col n} {e x c : Fin n} : x∈row A e c ↔ c∈symbol A e x := by simp [row]

theorem rowArc {A : Col n} {e c : Fin n} (he : e∈A) (hc : c∉A) :
    ((row A e c)\move (row A e c)).card≤1 := by
  let R := row A e c
  have core : c∈R := by simp [R,symbol,ne_of_mem_of_not_mem he hc |>.symm,hc]
  have shape (x) (hx : x∈R) : x=(finRotate n).symm c ∨ x=c ∨ x=finRotate n c := by
    change x∈row A e c at hx;rw [inRow] at hx
    unfold symbol at hx
    split at hx
    · simpa using hx
    split at hx
    · rcases Finset.mem_insert.mp hx with eq|eq
      · exact Or.inr (Or.inr (by rw [eq,Equiv.apply_symm_apply]))
      · exact Or.inl (by rw [Finset.mem_singleton.mp eq,Equiv.symm_apply_apply])
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx).symm)
  let p := (finRotate n).symm c
  have one (x) (hx : x∈R\move R) : x=if p∈R then p else c := by
    rcases Finset.mem_sdiff.mp hx with ⟨inR,out⟩
    rcases shape x inR with eq|eq|eq
    · change x=p at eq;subst x;simp [inR]
    · subst x;have hp : p∉R := fun h => out ((memMove R c).mpr h)
      simp [hp]
    · subst x;exact (out ((memMoveRot R c).mpr core)).elim
  exact Finset.card_le_one.mpr (fun x hx y hy => (one x hx).trans (one y hy).symm)

theorem chooseSeam {A G : Col n} {q : Nat} (sz : A.card=q+1) (good : q≤(A∩G).card) :
    ∃ e∈A, ∀ x∈A, x≠e → x∈G := by
  have only : (A\G).card≤1 := by have := Finset.card_sdiff_add_card_inter A G;omega
  by_cases sub : A⊆G
  · obtain ⟨e,he⟩:= Finset.card_pos.mp (show 0<A.card by omega)
    exact ⟨e,he,fun x hx _ => sub hx⟩
  · obtain ⟨e,he,bad⟩:=Finset.not_subset.mp sub
    refine ⟨e,he,fun x hx ne => ?_⟩
    by_contra lose
    exact ne (Finset.card_le_one.mp only x (Finset.mem_sdiff.mpr ⟨hx,lose⟩) e (Finset.mem_sdiff.mpr ⟨he,bad⟩))


open scoped BigOperators

abbrev Keys (k : Nat) (A : Col n) := (Fin k × Fin n) ⊕ ↥(Aᶜ : Col n)
def bank (k : Nat) (A : Col n) (e : Fin n) : Keys k A → Col n :=
  Sum.elim (fun z => {z.2}) (fun c => row A e c.val)

theorem bankCounts (k : Nat) (A : Col n) (e : Fin n) (B : Col n → Prop) [DecidablePred B] :
    (Finset.univ.filter (fun j => B (bank k A e j))).card =
    k*(Finset.univ.filter (fun x : Fin n => B {x})).card +
    (Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => B (row A e c.val))).card := by
  simp_rw [cardByIndicators]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ _ : Fin k, ∑ x : Fin n, if B {x} then 1 else 0) + _ =
    k*(∑ x : Fin n, if B {x} then 1 else 0) + _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rfl

theorem nontrivDiff (U : Col n) (non : U.Nonempty) (proper : U≠Finset.univ) :
    2≤(diff U (move U)).card := by
  rw [rotateDiff]
  suffices (U\move U).Nonempty by have := Finset.card_pos.mpr this;omega
  by_contra nh
  have sub : U⊆move U := by
    intro x hx;by_contra hm;exact nh ⟨x,Finset.mem_sdiff.mpr ⟨hx,hm⟩⟩
  have eq : U=move U := Finset.eq_of_subset_of_card_le sub (by simp [move])
  have step {x : Fin n} (h : x∈U) : finRotate n x∈U := eq.symm ▸ (memMoveRot U x).mpr h
  obtain ⟨x,hx⟩:=non
  haveI := x.neZero
  have all (i : Nat) : (finRotate n)^[i] x∈U := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply'];exact step ih
  apply proper
  apply Finset.eq_univ_of_forall
  intro y
  have h:=all (y-x).val
  rw [←finCycle_eq_finRotate_iterate,finCycle_apply] at h
  simpa [add_comm x,sub_add_cancel] using h

def flips (U C : Col n) := (U∩C).card % 2≠(move U∩C).card % 2
instance (U C : Col n) : Decidable (flips U C) := inferInstanceAs (Decidable (_≠_))

theorem flipsSingle (U : Col n) (x : Fin n) : flips U {x} ↔ x∈diff U (move U) := by
  unfold flips
  by_cases a : x∈U <;> by_cases b : x∈move U <;>
    simp [Finset.inter_singleton_of_mem,Finset.inter_singleton_of_notMem,diff,a,b]

theorem bankWorks {k : Nat} {A : Col n} {e : Fin n} (hk : 0<k) (free : independent A)
    (he : e∈A) (room : 2*A.card≤n) (U : Col n) (non : U.Nonempty) (proper : U≠Finset.univ) :
    2*k+1 ≤ score (bank k A e) U := by
  change _ ≤ (Finset.univ.filter (fun j => flips U (bank k A e j))).card
  rw [bankCounts]
  have sing : Finset.univ.filter (fun x : Fin n => flips U {x})=diff U (move U) := by
    ext;simp [flipsSingle]
  rw [sing]
  have two := nontrivDiff U non proper
  by_cases big : 3≤(diff U (move U)).card
  · have := Nat.mul_le_mul_left k big;omega
  have sz : (diff U (move U)).card=2 := by omega
  obtain ⟨x,y,ne,ends⟩:= Finset.card_eq_two.mp sz
  have unequal := (symbolInjective he room).ne ne
  obtain ⟨c,mismatch⟩ : ∃ c, ¬(c∈symbol A e x ↔ c∈symbol A e y) := by
    by_contra! same; exact unequal (Finset.ext same)
  have core : c∉A := by
    by_cases m : c∈symbol A e x
    · exact symbolCore free x c m
    · exact symbolCore (e:=e) free y c (by tauto)
  let i : ↥(Aᶜ : Col n) := ⟨c,Finset.mem_compl.mpr core⟩
  have contributes : flips U (row A e i.val) := by
    apply (pairTest ne _ _ ends).mpr
    simpa only [inRow,i] using mismatch
  have pos : 0 < (Finset.univ.filter (fun j : ↥(Aᶜ : Col n) => flips U (row A e j.val))).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,contributes⟩⟩
  rw [sz];omega



theorem bankLoad {k : Nat} {A G : Col n} {e : Fin n} (free : independent A)
    (extras : ∀ x∈A, x≠e → x∈G) (x : Fin n) :
    load (bank k A e) x ≤ k+1+(if x∈G then 1 else 0) := by
  unfold load pattern
  rw [bankCounts (B:=fun C => x∈C)]
  have singles : (Finset.univ.filter (fun y : Fin n => x∈({y} : Col n)))={x} := by
    ext y;simp [eq_comm]
  rw [singles,Finset.card_singleton,Nat.mul_one]
  have size : (Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => x∈row A e c.val)).card =
      (symbol A e x).card := by
    let F := Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => x∈row A e c.val)
    have eq : F.map (Function.Embedding.subtype _) = symbol A e x := by
      ext c
      constructor
      · rintro hc;obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hc
        exact inRow.mp (Finset.mem_filter.mp hv).2
      · intro hc
        let v : ↥(Aᶜ : Col n) := ⟨c,Finset.mem_compl.mpr (symbolCore free x c hc)⟩
        exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inRow.mpr hc⟩,rfl⟩
    rw [←eq,Finset.card_map]
  rw [size]
  by_cases xe : x=e
  · simp [symbol,xe] <;> omega
  by_cases hx : x∈A
  · rw [symbol,if_neg xe,if_pos hx,if_pos (extras x hx xe)]
    have := Finset.card_insert_le ((finRotate n).symm x) {finRotate n x}
    simp only [Finset.card_singleton] at this;omega
  · simp [symbol,xe,hx]

def realizes (n k h : Nat) (G : Col n) := ∃ P : Fin h → Col n,
    (∀ j, ((P j)\move (P j)).card≤1) ∧
    (∀ x, load P x ≤ k+1+(if x∈G then 1 else 0)) ∧
    ∀ U : Col n, U.Nonempty → U≠Finset.univ → 2*k+1 ≤ score P U

theorem pad {J : Type} [Fintype J] [DecidableEq J] (P : J → Col n) (lim : Fintype.card J≤h) :
    ∃ Q : Fin h → Col n, (∀ i, (∃ j, Q i=P j) ∨ Q i=∅) ∧
    ∀ (B : Col n → Prop) [DecidablePred B], ¬B ∅ →
      (Finset.univ.filter (fun i => B (Q i))).card=(Finset.univ.filter (fun j => B (P j))).card := by
  classical
  let emb := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb lim)
  let Q := fun i => if ex : ∃ j, emb j=i then P ex.choose else ∅
  have atJ (j) : Q (emb j)=P j := by
    dsimp only [Q];rw [dif_pos (show ∃ t, emb t=emb j from ⟨j,rfl⟩)]
    congr 1
    apply emb.injective
    exact (show ∃ t, emb t=emb j from ⟨j,rfl⟩).choose_spec
  refine ⟨Q,fun i => ?_,?_⟩
  · by_cases ex : ∃ j, emb j=i
    · obtain ⟨j,rfl⟩:=ex;exact Or.inl ⟨j,atJ j⟩
    · exact Or.inr (dif_neg ex)
  · intro B inst no
    have eq : Finset.univ.filter (fun i => B (Q i))=(Finset.univ.filter (fun j => B (P j))).map emb := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
      constructor
      · intro good
        by_cases ex : ∃ j, emb j=i
        · obtain ⟨j,rfl⟩:=ex;exact ⟨j,atJ j ▸ good,rfl⟩
        · exact (no ((dif_neg ex : Q i=∅) ▸ good)).elim
      · rintro ⟨j,hj,rfl⟩;rwa [atJ]
    rw [eq,Finset.card_map]

theorem roomOfLength {n k h : Nat} (hn : 2≤n) (len : (2*k+1)*n≤2*h) :
    2*(((k+1)*n-1-h)+1)≤n := by
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at len ⊢
  omega

theorem bankEquivalence {n k h : Nat} (hn : 2≤n) (hk : 0<k) (G : Col n) :
    realizes n k h G ↔ (2*k+1)*n≤2*h ∧ pool ((k+1)*n-1-h) G := by
  constructor
  · rintro ⟨P,arcs,cap,works⟩;exact necessary hn G P arcs cap works
  · rintro ⟨len,A,free,sz,good⟩
    obtain ⟨e,he,extras⟩:=chooseSeam sz good
    have room : 2*A.card≤n := sz ▸ roomOfLength hn len
    have fits : Fintype.card (Keys k A)≤h := by
      simp only [Keys,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_compl]
      simp only [Nat.add_mul,Nat.one_mul] at sz
      omega
    obtain ⟨Q,types,counts⟩:=pad (bank k A e) fits
    refine ⟨Q,fun i => ?_,fun x => ?_,fun U non proper => ?_⟩
    · rcases types i with ⟨j,hj⟩|empty
      · rw [hj];rcases j with j|c
        · exact (Finset.card_le_card (Finset.sdiff_subset : _ ⊆ ({j.2} : Col n))).trans (by simp)
        · exact rowArc he (Finset.mem_compl.mp c.property)
      · simp [empty]
    · unfold load pattern
      rw [counts (fun C => x∈C) (by simp)]
      exact bankLoad free extras x
    · change _ ≤ (Finset.univ.filter (fun j => flips U (Q j))).card
      rw [counts (flips U) (by simp [flips])]
      exact bankWorks hk free he room U non proper
noncomputable def chooseFilter {α : Type*} (p : α → Prop) (s : Finset α) :=
  @Finset.filter α p (Classical.decPred _) s
theorem normFilter {α : Type*} (p : α → Prop) (d : DecidablePred p) (s : Finset α) :
    @Finset.filter α p d s=chooseFilter p s := by ext;simp [chooseFilter]
noncomputable def standardDiff {α : Type*} (a b : Finset α) := @SDiff.sdiff _ (@Finset.instSDiff α (Classical.decEq α)) a b
theorem normDiff {α : Type*} (d : DecidableEq α) (a b : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff α d) a b = standardDiff a b := by
  rw [Subsingleton.elim d (Classical.decEq α)];rfl
noncomputable def standardMeet {α : Type*} (a b : Finset α) := @Min.min _ (@Finset.instMin α (Classical.decEq α)) a b
theorem normMeet {α : Type*} (d : DecidableEq α) (a b : Finset α) :
    @Min.min _ (@Finset.instMin α d) a b = standardMeet a b := by
  rw [Subsingleton.elim d (Classical.decEq α)];rfl
noncomputable def standardIf (p : Prop) (a b : Nat) := @ite Nat p (Classical.propDecidable p) a b
theorem normIf (p : Prop) (d : Decidable p) (a b : Nat) :
    @ite Nat p d a b=standardIf p a b := by rw [Subsingleton.elim d (Classical.propDecidable p)];rfl
def GoodH (u : Nat) (H : Col (2*u+1)) : Prop := pool (u-1) (Finset.univ \ H)

theorem goodH_iff {u : Nat} (hu : 2 ≤ u) (H : Col (2*u+1)) :
    GoodH u H ↔ ∃ A : Col (2*u+1), independent A ∧ A.card = u ∧ (A ∩ H).card ≤ 1 := by
  have eq (A : Col (2*u+1)) : A ∩ (Finset.univ \ H) = A \ H := by ext x; simp
  unfold GoodH pool
  simp only [eq, show u-1+1 = u by omega]
  constructor <;> rintro ⟨A, hA, hc, hb⟩ <;> refine ⟨A, hA, hc, ?_⟩ <;>
    have := Finset.card_sdiff_add_card_inter A H <;> omega

theorem goodH_at_bank {u k : Nat} (hu : 2 ≤ u) (hk : 0 < k) (H : Col (2*u+1)) :
    realizes (2*u+1) k (((2*k+1)*(2*u+1)+1)/2) (Finset.univ \ H) ↔ GoodH u H := by
  have eq : (2*k+1)*(2*u+1) = 2*(k*(2*u+1)+u)+1 := by ring
  have eq' : (k+1)*(2*u+1) = k*(2*u+1)+(2*u+1) := by ring
  have hen : (2*k+1)*(2*u+1) ≤ 2*(((2*k+1)*(2*u+1)+1)/2) := by omega
  have hq : (k+1)*(2*u+1)-1-(((2*k+1)*(2*u+1)+1)/2) = u-1 := by omega
  rw [bankEquivalence (show 2 ≤ 2*u+1 by omega) hk, hq]
  exact and_iff_right hen

theorem robustPool {u a f : Nat} (hu : 2 ≤ u) (ha : a ≤ 2*u+1)
    (fatal : ∀ T : Col (2*u+1), T.card = 3 → ∃ H : Col (2*u+1),
      T ⊆ H ∧ H.card = 5 ∧ ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card)
    (avg : ∀ H : Col (2*u+1), H.card ≤ 4 → GoodH u H)
    (maximum : ∃ A : Col (2*u+1), independent A ∧ A.card = u) :
    (∃ S : Col (2*u+1), S.card = a ∧ ∀ D ⊆ S, D.card ≤ f →
      GoodH u ((Finset.univ \ S) ∪ D)) ↔
    f ≤ 4 ∧ (if f ≤ 1 then u-1+f else 2*u+1-4+f) ≤ a := by
  classical
  have univCard : (Finset.univ : Col (2*u+1)).card = 2*u+1 := by simp
  have comp (S D : Col (2*u+1)) : Finset.univ \ ((Finset.univ \ S) ∪ D) = S \ D := by
    ext x; simp
  constructor
  · rintro ⟨S, hS, works⟩
    by_cases small : f ≤ 1
    · simp only [if_pos small]
      obtain ⟨D, hDS, hD⟩ := Finset.exists_subset_card_eq (s := S) (n := min f a) (by omega)
      obtain ⟨A, _, _, hA⟩ : pool (u-1) (S \ D) := by
        simpa only [GoodH, comp] using works D hDS (by omega)
      have hf := Finset.card_le_card (Finset.inter_subset_right : A ∩ (S \ D) ⊆ S \ D)
      rw [Finset.card_sdiff_of_subset hDS, hS, hD] at hf
      omega
    · simp only [if_neg small]
      let B : Col (2*u+1) := Finset.univ \ S
      have hB : B.card = 2*u+1-a := by
        change (Finset.univ \ S).card = _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), univCard, hS]
      have hsafe : B.card + f ≤ 4 := by
        by_contra! bad
        obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq (s := B) (n := min 3 B.card) (by omega)
        obtain ⟨T, hCT, _, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C)
          (show C.card ≤ 3 by omega) (show 3 ≤ (Finset.univ : Col (2*u+1)).card by omega)
        obtain ⟨H, hTH, hH, no⟩ := fatal T hT
        have common : C ⊆ H ∩ B := Finset.subset_inter (hCT.trans hTH) hCB
        have count := Finset.card_le_card common
        let D : Col (2*u+1) := H \ B
        have hD : D.card ≤ f := by
          have split := Finset.card_sdiff_add_card_inter H B
          change (H \ B).card ≤ f
          omega
        have hDS : D ⊆ S := by intro x hx; simpa [D, B] using (Finset.mem_sdiff.mp hx).2
        have cover : H ⊆ B ∪ D := by
          intro x hx
          by_cases b : x ∈ B
          · exact Finset.mem_union_left _ b
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, b⟩)
        obtain ⟨A, ind, hc, hb⟩ := (goodH_iff hu _).mp (works D hDS hD)
        have count' := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl A) cover)
        have := no A ind hc
        change (A ∩ (B ∪ D)).card ≤ 1 at hb
        omega
      omega
  · rintro ⟨hf, bound⟩
    by_cases small : f ≤ 1
    · rw [if_pos small] at bound
      obtain ⟨A, ind, hc⟩ := maximum
      obtain ⟨C, hCA, hC⟩ := Finset.exists_subset_card_eq (s := A) (n := u-1+f) (by omega)
      obtain ⟨S, hCS, _, hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C)
        (show C.card ≤ a by omega) (show a ≤ (Finset.univ : Col (2*u+1)).card by omega)
      refine ⟨S, hS, fun D _ hD => ?_⟩
      simp only [GoodH, comp]
      refine ⟨A, ind, by omega, ?_⟩
      have sub : C \ D ⊆ A ∩ (S \ D) := by
        intro x hx
        obtain ⟨hxc, hxd⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_inter.mpr ⟨hCA hxc, Finset.mem_sdiff.mpr ⟨hCS hxc,hxd⟩⟩
      have hsub := Finset.card_le_card sub
      have hi := Finset.card_le_card (Finset.inter_subset_right : C ∩ D ⊆ D)
      have eq := Finset.card_sdiff_add_card_inter C D
      omega
    · rw [if_neg small] at bound
      obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Col (2*u+1))) (n := a) (by omega)
      refine ⟨S, hS, fun D _ hD => avg _ ?_⟩
      have hcard := Finset.card_union_le (Finset.univ \ S : Col (2*u+1)) D
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), univCard, hS] at hcard
      omega
private theorem fourAverageSeed (u : Nat) :
    ∃ B : Col (2*u+1), independent B ∧ B.card = u := by
  let e : Fin u ↪ Fin (2*u+1) := ⟨fun i => ⟨2*i.val, by have := i.isLt; omega⟩, by
    intro i j h
    have hij := congrArg Fin.val h
    change 2*i.val = 2*j.val at hij
    exact Fin.ext (by omega)⟩
  refine ⟨Finset.univ.map e, ?_, by simp⟩
  intro x hx hr
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hr
  have hi := i.isLt
  have vi : (e i).val = 2*i.val := rfl
  have vj : (e j).val = 2*j.val := rfl
  have hval := congrArg Fin.val hj
  rw [rotateVal, vi, vj, Nat.mod_eq_of_lt (show 2*i.val+1 < 2*u+1 by omega)] at hval
  omega

open scoped BigOperators in
theorem fourAverage {u : Nat} (hu : 2 ≤ u) (H : Col (2*u+1)) (hH : H.card ≤ 4) :
    ∃ A : Col (2*u+1), independent A ∧ A.card = u ∧ (A ∩ H).card ≤ 1 := by
  classical
  let V := Fin (2*u+1)
  letI : NeZero (2*u+1) := ⟨by omega⟩
  obtain ⟨B, hB, hBc⟩ := fourAverageSeed u
  let e (s : V) : V ↪ V := ⟨fun x => s + x, fun _ _ h => add_left_cancel h⟩
  let A (s : V) : Col (2*u+1) := B.map (e s)
  have hA (s : V) : independent (A s) := by
    intro x hx hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hr
    change s + z = finRotate (2*u+1) (s + y) at he
    have he' : s + z = s + finRotate (2*u+1) y := by
      simpa only [finRotate_apply, add_assoc] using he
    exact hB y hy ((add_left_cancel he') ▸ hz)
  -- For a fixed vertex, the shifts containing it are in bijection with B.
  have shiftCount (x : V) : ((Finset.univ : Finset V).filter (fun s => x ∈ A s)).card = u := by
    let f : V ↪ V := ⟨fun y => x - y, fun _ _ h => sub_right_inj.mp h⟩
    have hf : (Finset.univ.filter (fun s : V => x ∈ A s)) = B.map f := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_map]
      constructor
      · rintro ⟨y, hy, he⟩
        change s + y = x at he
        exact ⟨y, hy, (eq_sub_of_add_eq he).symm⟩
      · rintro ⟨y, hy, he⟩
        change x - y = s at he
        exact ⟨y, hy, by change s + y = x; rw [← he, sub_add_cancel]⟩
    rw [hf, Finset.card_map, hBc]
  have indicator (S : Finset V) (p : V → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have interCount (s : V) : (A s ∩ H).card = ∑ x ∈ H, if x ∈ A s then 1 else 0 := by
    have he : H.filter (fun x => x ∈ A s) = A s ∩ H := by
      ext x
      simp [and_comm]
    rw [← he, indicator]
  have total : (∑ s : V, (A s ∩ H).card) = H.card * u := by
    simp_rw [interCount]
    rw [Finset.sum_comm]
    simp_rw [← indicator, shiftCount]
    simp
  by_contra! hn
  have many (s : V) : 2 ≤ (A s ∩ H).card := by
    have hs : 1 < (A s ∩ H).card :=
      hn (A s) (hA s) (by change (B.map (e s)).card = u; rw [Finset.card_map, hBc])
    omega
  have lower : 2 * (2*u+1) ≤ ∑ s : V, (A s ∩ H).card := by
    calc
      2 * (2*u+1) = ∑ _s : V, (2 : Nat) := by simp [V, Nat.mul_comm]
      _ ≤ ∑ s : V, (A s ∩ H).card := Finset.sum_le_sum (fun s _ => many s)
  have upper : H.card * u ≤ 4*u := Nat.mul_le_mul_right u hH
  rw [total] at lower
  omega

theorem oneMaximum {u : Nat} (hu : 2 ≤ u) :
    ∃ A : Col (2*u+1), independent A ∧ A.card = u := by
  obtain ⟨A, hind, hcard, _⟩ := fourAverage hu ∅ (by simp)
  exact ⟨A, hind, hcard⟩
-- An odd interval with both ends absent must contain an edge with both ends absent.
private theorem fatalFive_gap (P : Nat → Prop) (n : Nat)
    (step : ∀ i, i+1 < n → P i → ¬ P (i+1)) :
    ∀ k x : Nat, x+2*k+1 < n → ¬ P x → ¬ P (x+2*k+1) →
      ∃ i, x ≤ i ∧ i < x+2*k+1 ∧ ¬ P i ∧ ¬ P (i+1) := by
  intro k
  induction k with
  | zero =>
    intro x hlen hx hy
    exact ⟨x, le_rfl, by omega, hx, by simpa only [Nat.mul_zero, Nat.add_zero] using hy⟩
  | succ k ih =>
    intro x hlen hx hy
    by_cases hn : P (x+1)
    · have h₂ : ¬ P (x+2) := step (x+1) (by omega) hn
      have hre : x+2+2*k+1 = x+2*(k+1)+1 := by omega
      obtain ⟨i, hlo, hhi, h₀, h₁⟩ := ih (x+2) (by omega) h₂ (by rw [hre]; exact hy)
      exact ⟨i, by omega, by omega, h₀, h₁⟩
    · exact ⟨x, le_rfl, by omega, hx, hn⟩

-- Split even gaps, or split a long odd gap twice. A spare vertex outside the
-- triple can be used next to an endpoint; the odd size gives room when needed.
set_option maxHeartbeats 600000 in
private theorem fatalFive_extend {n p q r : Nat} (hn : n % 2 = 1) (hs : 5 ≤ n)
    (hpq : p < q) (hqr : q < r) (hr : r < n) :
    ∃ a b c d e : Nat, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < n ∧
      (b-a)%2 = 1 ∧ (c-b)%2 = 1 ∧ (d-c)%2 = 1 ∧ (e-d)%2 = 1 ∧
      ({p,q,r} : Finset Nat) ⊆ {a,b,c,d,e} := by
  by_cases hp : (q-p)%2 = 1
  · by_cases hq : (r-q)%2 = 1
    · by_cases hl : p+2 < q
      · refine ⟨p, p+1, p+2, q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      · by_cases hm : q+2 < r
        · refine ⟨p, q, q+1, q+2, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        · have h₀ : q = p+1 := by omega
          have h₁ : r = q+1 := by omega
          by_cases hstart : 2 ≤ p
          · refine ⟨p-2, p-1, p, q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          · by_cases hend : r+2 < n
            · refine ⟨p, q, r, r+1, r+2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            · refine ⟨p-1, p, q, r, r+1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · by_cases hstart : 0 < p
      · refine ⟨p-1, p, q, q+1, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      · refine ⟨p, q, q+1, r, r+1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  · by_cases hq : (r-q)%2 = 1
    · by_cases hstart : 0 < p
      · refine ⟨p-1, p, p+1, q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      · refine ⟨p, p+1, q, r, r+1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · refine ⟨p, p+1, q, q+1, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | omega | simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]

-- A maximum independent set leaves just one edge uncovered. Four ordered odd
-- gaps between five marks suffice: one occupied mark can hit at most two gaps.
private theorem fatalFive_alternating {u : Nat} (a b c d e : Fin (2*u+1))
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) (hde : d.val < e.val)
    (pab : (b.val-a.val)%2 = 1) (pbc : (c.val-b.val)%2 = 1)
    (pcd : (d.val-c.val)%2 = 1) (pde : (e.val-d.val)%2 = 1) :
    let H : Col (2*u+1) := {a,b,c,d,e}
    H.card = 5 ∧ ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card := by
  classical
  let H : Col (2*u+1) := {a,b,c,d,e}
  change H.card = 5 ∧ ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card
  have distinct {x y : Fin (2*u+1)} (h : x.val < y.val) : x ≠ y :=
    fun he => (ne_of_lt h) (congrArg Fin.val he)
  have nab := distinct hab
  have nac := distinct (hab.trans hbc)
  have nad := distinct (hab.trans (hbc.trans hcd))
  have nae := distinct (hab.trans (hbc.trans (hcd.trans hde)))
  have nbc := distinct hbc
  have nbd := distinct (hbc.trans hcd)
  have nbe := distinct (hbc.trans (hcd.trans hde))
  have ncd := distinct hcd
  have nce := distinct (hcd.trans hde)
  have nde := distinct hde
  constructor
  · simp [H, nab, nac, nad, nae, nbc, nbd, nbe, ncd, nce, nde]
  intro A free hA
  let R : Col (2*u+1) := A.map (finRotate (2*u+1)).symm.toEmbedding
  let B : Col (2*u+1) := A ∪ R
  have pre (x : Fin (2*u+1)) (hx : x ∈ R) : finRotate (2*u+1) x ∈ A := by
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
    change (finRotate (2*u+1)).symm y = x at he
    rw [← he, Equiv.apply_symm_apply]
    exact hy
  have disj : Disjoint A R := Finset.disjoint_left.mpr fun x hx hy => free x hx (pre x hy)
  have hbad : (Bᶜ).card ≤ 1 := by
    have hR : R.card = u := by
      change (A.map (finRotate (2*u+1)).symm.toEmbedding).card = u
      rw [Finset.card_map, hA]
    have hB : B.card = 2*u := by
      change (A ∪ R).card = 2*u
      rw [Finset.card_union_of_disjoint disj, hA, hR] <;> omega
    rw [Finset.card_compl, Fintype.card_fin, hB] <;> omega
  let P (i : Nat) : Prop := ∃ x ∈ A, x.val = i
  have memP (x : Fin (2*u+1)) : P x.val ↔ x ∈ A := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact (Fin.ext he : y = x) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have advance (i : Nat) (hi : i+1 < 2*u+1) :
      finRotate (2*u+1) (⟨i, by omega⟩ : Fin (2*u+1)) = ⟨i+1, hi⟩ := by
    apply Fin.ext
    exact (rotateVal _).trans (Nat.mod_eq_of_lt hi)
  have step (i : Nat) (hi : i+1 < 2*u+1) (h₀ : P i) : ¬ P (i+1) := by
    intro h₁
    have h₀' := (memP (⟨i, by omega⟩ : Fin (2*u+1))).mp h₀
    have h₁' := (memP (⟨i+1, hi⟩ : Fin (2*u+1))).mp h₁
    exact free _ h₀' ((advance i hi).symm ▸ h₁')
  have uncovered {i : Nat} (hi : i+1 < 2*u+1) (h₀ : ¬ P i) (h₁ : ¬ P (i+1)) :
      (⟨i, by omega⟩ : Fin (2*u+1)) ∈ Bᶜ := by
    apply Finset.mem_compl.mpr
    intro hiB
    rcases Finset.mem_union.mp hiB with hiA | hiR
    · exact h₀ ((memP (⟨i, by omega⟩ : Fin (2*u+1))).mpr hiA)
    · have hmem := pre _ hiR
      rw [advance i hi] at hmem
      exact h₁ ((memP (⟨i+1, hi⟩ : Fin (2*u+1))).mpr hmem)
  have edge (x y : Fin (2*u+1)) (hxy : x.val < y.val) (hodd : (y.val-x.val)%2 = 1)
      (hx : x ∉ A) (hy : y ∉ A) : ∃ z ∈ Bᶜ, x.val ≤ z.val ∧ z.val < y.val := by
    have hlen : x.val+2*((y.val-x.val)/2)+1 = y.val := by omega
    obtain ⟨i, hlo, hhi, h₀, h₁⟩ := fatalFive_gap P _ step ((y.val-x.val)/2) x.val
      (by rw [hlen]; exact y.isLt) ((memP x).not.mpr hx) (by rw [hlen]; exact (memP y).not.mpr hy)
    rw [hlen] at hhi
    have hi : i+1 < 2*u+1 := by have := y.isLt; omega
    exact ⟨⟨i, by omega⟩, uncovered hi h₀ h₁, hlo, hhi⟩
  have clash {x y z w : Fin (2*u+1)} (hxy : x.val < y.val) (hyz : y.val ≤ z.val)
      (hzw : z.val < w.val) (h₀ : (y.val-x.val)%2 = 1) (h₁ : (w.val-z.val)%2 = 1)
      (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hw : w ∉ A) : False := by
    obtain ⟨i, hi, _, hiy⟩ := edge x y hxy h₀ hx hy
    obtain ⟨j, hj, hzj, _⟩ := edge z w hzw h₁ hz hw
    have he := congrArg Fin.val (Finset.card_le_one.mp hbad i hi j hj)
    omega
  by_contra! small
  have one : (A ∩ H).card ≤ 1 := by omega
  have onlyOne (x y : Fin (2*u+1)) (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y)
      (hxa : x ∈ A) : y ∉ A := by
    intro hya
    exact hne (Finset.card_le_one.mp one x (Finset.mem_inter.mpr ⟨hxa, hx⟩)
      y (Finset.mem_inter.mpr ⟨hya, hy⟩))
  have ma : a ∈ H := by simp [H]
  have mb : b ∈ H := by simp [H]
  have mc : c ∈ H := by simp [H]
  have md : d ∈ H := by simp [H]
  have me : e ∈ H := by simp [H]
  by_cases hb : b ∈ A
  · have hc := onlyOne b c mb mc nbc hb
    have hd := onlyOne b d mb md nbd hb
    have he := onlyOne b e mb me nbe hb
    exact clash hcd le_rfl hde pcd pde hc hd hd he
  · by_cases hc : c ∈ A
    · have ha := onlyOne c a mc ma nac.symm hc
      have hd := onlyOne c d mc md ncd hc
      have he := onlyOne c e mc me nce hc
      exact clash hab (hbc.trans hcd).le hde pab pde ha hb hd he
    · by_cases hd : d ∈ A
      · have ha := onlyOne d a md ma nad.symm hd
        exact clash hab le_rfl hbc pab pbc ha hb hb hc
      · exact clash hbc le_rfl hcd pbc pcd hb hc hc hd

private theorem fatalFive_sorted {u : Nat} (hu : 2 ≤ u) (p q r : Fin (2*u+1))
    (hpq : p.val < q.val) (hqr : q.val < r.val) :
    ∃ H : Col (2*u+1), {p,q,r} ⊆ H ∧ H.card = 5 ∧
      ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card := by
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hen,pab,pbc,pcd,pde,hsub⟩ :=
    fatalFive_extend (n := 2*u+1) (by omega) (by omega) hpq hqr r.isLt
  let a' : Fin (2*u+1) := ⟨a, by omega⟩
  let b' : Fin (2*u+1) := ⟨b, by omega⟩
  let c' : Fin (2*u+1) := ⟨c, by omega⟩
  let d' : Fin (2*u+1) := ⟨d, by omega⟩
  let e' : Fin (2*u+1) := ⟨e, hen⟩
  have main := fatalFive_alternating a' b' c' d' e' hab hbc hcd hde pab pbc pcd pde
  refine ⟨{a',b',c',d',e'}, ?_, main.1, main.2⟩
  intro x hx
  have hx' : x.val ∈ ({p.val,q.val,r.val} : Finset Nat) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hx
  simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a', b', c', d', e'] using hsub hx'

theorem fatalFive {u : Nat} (hu : 2 ≤ u) (T : Col (2*u+1)) (hT : T.card = 3) :
    ∃ H : Col (2*u+1), T ⊆ H ∧ H.card = 5 ∧
      ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hT
  have nxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have nxz : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have nyz : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have build (p q r : Fin (2*u+1)) (hpq : p.val < q.val) (hqr : q.val < r.val)
      (cover : ({x,y,z} : Col (2*u+1)) ⊆ {p,q,r}) :
      ∃ H : Col (2*u+1), {x,y,z} ⊆ H ∧ H.card = 5 ∧
        ∀ A : Col (2*u+1), independent A → A.card = u → 2 ≤ (A ∩ H).card := by
    obtain ⟨H, hH, hsize, hall⟩ := fatalFive_sorted hu p q r hpq hqr
    exact ⟨H, fun _ hi => hH (cover hi), hsize, hall⟩
  by_cases h₀ : x.val < y.val
  · by_cases h₁ : y.val < z.val
    · exact build x y z h₀ h₁ (by simp)
    · by_cases h₂ : x.val < z.val
      · apply build x z y h₂ (by omega)
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      · apply build z x y (by omega) h₀
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  · by_cases h₂ : x.val < z.val
    · apply build y x z (by omega) h₂
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    · by_cases h₁ : y.val < z.val
      · apply build y z x h₁ (by omega)
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      · apply build z y x (by omega) (by omega)
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
noncomputable def standardJoin {α : Type*} (a b : Finset α) :=
  @Max.max _ (@Finset.instMax α (Classical.decEq α)) a b

theorem normJoin {α : Type*} (d : DecidableEq α) (a b : Finset α) :
    @Max.max _ (@Finset.instMax α d) a b = standardJoin a b := by
  rw [Subsingleton.elim d (Classical.decEq α)]; rfl

def holeCheck (n k h : Nat) (H : Col n) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let shift := fun U : Col n => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  ∃ P : Fin h → Col n,
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ H then 0 else 1)) ∧
    ∀ U : Col n, U.Nonempty → U ≠ Finset.univ →
      2*k+1 ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card

theorem holeCheck_eq (n k h : Nat) (H : Col n) :
    holeCheck n k h H ↔ realizes n k h (Finset.univ \ H) := by
  simp only [holeCheck, realizes, load, pattern, score, moveSpec, Finset.mem_sdiff,
    Finset.mem_univ, true_and, ite_not]
  simp only [normFilter, normDiff, normMeet, normIf]

theorem geometrySolution {u k a f : Nat} (hu : 2 ≤ u) (hk : 0 < k) (ha : a ≤ 2*u+1) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let n := 2*u+1
    let h := ((2*k+1)*n+1)/2
    (∀ T : Col n, T.card = 3 → ∃ H : Col n, T ⊆ H ∧ H.card = 5 ∧ ¬ holeCheck n k h H) ∧
    ((∃ S : Col n, S.card = a ∧ ∀ D ∈ S.powerset, D.card ≤ f →
      holeCheck n k h ((Finset.univ \ S) ∪ D)) ↔
      f ≤ 4 ∧ (if f ≤ 1 then u-1+f else n-4+f) ≤ a) := by
  dsimp only
  have check (H : Col (2*u+1)) := (holeCheck_eq _ _ _ H).trans (goodH_at_bank hu hk H)
  constructor
  · intro T hT
    obtain ⟨H, hsub, hc, no⟩ := fatalFive hu T hT
    refine ⟨H, hsub, hc, fun hw => ?_⟩
    obtain ⟨A, ind, nA, hA⟩ := (goodH_iff hu _).mp ((check H).mp hw)
    have := no A ind nA
    omega
  · have sol := robustPool (f := f) hu ha (fatalFive hu)
        (fun H hh => (goodH_iff hu H).mpr (fourAverage hu H hh)) (oneMaximum hu)
    simpa only [check, Finset.mem_powerset, normDiff, normJoin, normIf] using sol

end PEqualNP.Outside.L_lib_1887

theorem PEqualNP.Outside.L_lib_1887 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (u k a f : Nat), 2 ≤ u → 0 < k → a ≤ 2*u+1 →
  let n := 2*u+1
  let r := 2*k+1
  let h := (r*n+1)/2
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun H : Col => ∃ P : Fin h → Col,
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ H then 0 else 1)) ∧
    ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  (∀ T : Col, T.card = 3 → ∃ H : Col, T ⊆ H ∧ H.card = 5 ∧ ¬ works H) ∧
  ((∃ S : Col, S.card = a ∧ ∀ D ∈ S.powerset, D.card ≤ f →
      works ((Finset.univ \ S) ∪ D)) ↔
    f ≤ 4 ∧ (if f ≤ 1 then u-1+f else n-4+f) ≤ a) := by
  intro u k a f hu hk ha
  exact PEqualNP.Outside.L_lib_1887.geometrySolution hu hk ha
