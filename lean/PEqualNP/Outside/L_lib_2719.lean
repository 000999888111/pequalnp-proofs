import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2719
theorem count_le_filter_sum {X A : Type*} [DecidableEq X]
    (P Q : X → A)
    (isNone : Option A → Bool) (hNone : ∀ o, isNone o = true ↔ o = none)
    (isErr : Option A × A → Bool)
    (hErr : ∀ v, isErr v = true ↔ v.1 ≠ none ∧ v.1 ≠ some v.2)
    (x₀ : X) (hdiff : P x₀ ≠ Q x₀) :
    ∀ (bank : List X) (ans : List (Option A)), ans.length = bank.length →
      bank.count x₀ ≤
        (ans.filter isNone).length +
        ((ans.zip (bank.map P)).filter isErr).length +
        ((ans.zip (bank.map Q)).filter isErr).length
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, o :: os, h => by
    have hlen : os.length = ys.length := by simpa using h
    have ih := count_le_filter_sum P Q isNone hNone isErr hErr x₀ hdiff ys os hlen
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    by_cases hy : y = x₀
    · subst hy
      rw [List.count_cons_self]
      cases o with
      | none =>
        have h1 : isNone none = true := (hNone none).mpr rfl
        simp only [h1, ↓reduceIte, List.length_cons]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      | some b =>
        by_cases hbP : b = P y
        · have hbQ : b ≠ Q y := by rw [hbP]; exact hdiff
          have h3 : isErr (some b, Q y) = true :=
            (hErr _).mpr ⟨by simp, by simp [hbQ]⟩
          simp only [h3, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
        · have h2 : isErr (some b, P y) = true :=
            (hErr _).mpr ⟨by simp, by simp [hbP]⟩
          simp only [h2, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
    · rw [List.count_cons_of_ne hy]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem exists_ans_of_count_le {X A : Type*} [DecidableEq X]
    (P Q : X → A)
    (isNone : Option A → Bool) (hNone : ∀ o, isNone o = true ↔ o = none)
    (isErr : Option A × A → Bool)
    (hErr : ∀ v, isErr v = true ↔ v.1 ≠ none ∧ v.1 ≠ some v.2)
    (x₀ : X) (honly : ∀ y, P y ≠ Q y → y = x₀) :
    ∀ (bank : List X) (e sI sJ : Nat), bank.count x₀ ≤ e + sI + sJ →
      ∃ ans : List (Option A),
        ans.length = bank.length ∧
        (ans.filter isNone).length ≤ e ∧
        ((ans.zip (bank.map P)).filter isErr).length ≤ sI ∧
        ((ans.zip (bank.map Q)).filter isErr).length ≤ sJ
  | [], e, sI, sJ, _ => ⟨[], by simp⟩
  | y :: ys, e, sI, sJ, hcnt => by
    by_cases hy : y = x₀
    · subst hy
      rw [List.count_cons_self] at hcnt
      by_cases he : 0 < e
      · rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys (e - 1) sI sJ (by omega) with
          ⟨os, hlen, h1, h2, h3⟩
        refine ⟨none :: os, by simp [hlen], ?_, ?_, ?_⟩
        · simp only [List.filter_cons]
          have hn : isNone none = true := (hNone none).mpr rfl
          simp only [hn, ↓reduceIte, List.length_cons]; omega
        · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          have hf : isErr (none, P y) = false := by
            cases h : isErr (none, P y)
            · rfl
            · exact ((hErr _).mp h).1 rfl |> False.elim
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
        · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          have hf : isErr (none, Q y) = false := by
            cases h : isErr (none, Q y)
            · rfl
            · exact ((hErr _).mp h).1 rfl |> False.elim
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3
      · by_cases hsI : 0 < sI
        · rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys e (sI - 1) sJ (by omega) with
            ⟨os, hlen, h1, h2, h3⟩
          refine ⟨some (Q y) :: os, by simp [hlen], ?_, ?_, ?_⟩
          · simp only [List.filter_cons]
            have hf : isNone (some (Q y)) = false := by
              cases h : isNone (some (Q y))
              · rfl
              · exact absurd ((hNone _).mp h) (by simp)
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            have hf : isErr (some (Q y), Q y) = false := by
              cases h : isErr (some (Q y), Q y)
              · rfl
              · exact ((hErr _).mp h).2 rfl |> False.elim
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3
        · have hsJ : 0 < sJ := by omega
          rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys e sI (sJ - 1) (by omega) with
            ⟨os, hlen, h1, h2, h3⟩
          refine ⟨some (P y) :: os, by simp [hlen], ?_, ?_, ?_⟩
          · simp only [List.filter_cons]
            have hf : isNone (some (P y)) = false := by
              cases h : isNone (some (P y))
              · rfl
              · exact absurd ((hNone _).mp h) (by simp)
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            have hf : isErr (some (P y), P y) = false := by
              cases h : isErr (some (P y), P y)
              · rfl
              · exact ((hErr _).mp h).2 rfl |> False.elim
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
    · rw [List.count_cons_of_ne hy] at hcnt
      have hPQ : P y = Q y := by
        by_contra hne
        exact hy (honly y hne)
      rcases exists_ans_of_count_le P Q isNone hNone isErr hErr x₀ honly ys e sI sJ hcnt with
        ⟨os, hlen, h1, h2, h3⟩
      refine ⟨some (P y) :: os, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [List.filter_cons]
        have hf : isNone (some (P y)) = false := by
          cases h : isNone (some (P y))
          · rfl
          · exact absurd ((hNone _).mp h) (by simp)
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
        have hf : isErr (some (P y), P y) = false := by
          cases h : isErr (some (P y), P y)
          · rfl
          · exact ((hErr _).mp h).2 rfl |> False.elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, ← hPQ]
        have hf : isErr (some (P y), P y) = false := by
          cases h : isErr (some (P y), P y)
          · rfl
          · exact ((hErr _).mp h).2 rfl |> False.elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3


def terminalLegal {X A : Type*} [DecidableEq A] (t z spent : Nat)
    (bank : List X) (color : X → A) (ans : List (Option A)) : Prop :=
  ans.length=bank.length ∧ (ans.filter (fun o => decide (o=none))).length ≤ z ∧
    spent + ((ans.zip (bank.map color)).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t

theorem listCountBound {X : Type*} [DecidableEq X] (free : Finset X) (bank : List X) :
    ∑ u ∈ free, bank.count u ≤ bank.length := by
  classical
  induction bank with
  | nil => simp
  | cons v bank ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
    rw [Finset.sum_ite_eq]
    split <;> omega

theorem terminalLower {X A : Type*} [DecidableEq X] [DecidableEq A] (t z : Nat) (ht : 2≤t)
    (free : Finset X) (bank : List X)
    (edge : ∀ x ∈ free, ∃ (P Q : X → A) (p q : Nat), p ≤ 2 ∧ q ≤ 2 ∧
      (∀ y, P y ≠ Q y → y=x) ∧ ∀ ans, terminalLegal t z p bank P ans → ¬terminalLegal t z q bank Q ans) :
    (2*t+z-3)*free.card ≤ bank.length := by
  classical
  have each (x : X) (hx : x ∈ free) : 2*t+z-3 ≤ bank.count x := by
    obtain ⟨P,Q,p,q,hp,hq,single,separate⟩ := edge x hx
    by_contra! small
    have cap : bank.count x ≤ z+(t-p)+(t-q) := by omega
    obtain ⟨ans,len,eras,errP,errQ⟩ := exists_ans_of_count_le P Q
      (fun o => decide (o=none)) (by simp) (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))
      (by simp) x single bank z (t-p) (t-q) cap
    exact separate ans ⟨len,eras,by omega⟩ ⟨len,eras,by omega⟩
  calc
    (2*t+z-3)*free.card = ∑ _x ∈ free, (2*t+z-3) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ free, bank.count x := Finset.sum_le_sum each
    _ ≤ bank.length := listCountBound free bank

theorem terminalSeparate {X A : Type*} [DecidableEq X] [DecidableEq A]
    (t z p q : Nat) (bank : List X) (P Q : X → A) (x : X)
    (hx : P x ≠ Q x) (cost : z+(t-p)+(t-q) < bank.count x) :
    ∀ ans, terminalLegal t z p bank P ans → ¬terminalLegal t z q bank Q ans := by
  rintro ans ⟨len,eras,errP⟩ ⟨_,_,errQ⟩
  have bad := count_le_filter_sum P Q (fun o => decide (o=none)) (by simp)
    (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2)) (by simp) x hx bank ans len
  omega

namespace Leaf

def ideal {X : Type*} [PartialOrder X] (I : Finset X) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → y ∈ I → x ∈ I

def fits {X : Type*} [PartialOrder X] (lo hi I : Finset X) : Prop :=
  ideal I ∧ lo ⊆ I ∧ I ⊆ hi

theorem adjacent {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    {lo hi : Finset X} (il : ideal lo) (iu : ideal hi) (inc : lo ⊆ hi)
    {x : X} (hx : x ∈ hi \ lo) : ∃ I J, fits lo hi I ∧ fits lo hi J ∧
      x ∉ I ∧ x ∈ J ∧ ∀ y, y ≠ x → (y ∈ I ↔ y ∈ J) := by
  classical
  obtain ⟨xh,xl⟩ := Finset.mem_sdiff.mp hx
  let I := lo ∪ Finset.univ.filter (fun y => y<x)
  have ib {y} : y ∈ I ↔ y ∈ lo ∨ y<x := by simp [I]
  have ii : ideal I := by
    intro u v uv vI
    exact ib.mpr ((ib.mp vI).elim (fun h => Or.inl (il uv h)) (fun h => Or.inr (lt_of_le_of_lt uv h)))
  have ilow : lo ⊆ I := fun _ h => ib.mpr (Or.inl h)
  have ihigh : I ⊆ hi := fun _ h => (ib.mp h).elim (fun h => inc h) (fun h => iu h.le xh)
  refine ⟨I,insert x I,⟨ii,ilow,ihigh⟩,⟨?_,?_,?_⟩,?_,Finset.mem_insert_self _ _,?_⟩
  · intro u v uv hv
    rcases Finset.mem_insert.mp hv with rfl | old
    · rcases eq_or_lt_of_le uv with rfl | lt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ib.mpr (Or.inr lt))
    · exact Finset.mem_insert_of_mem (ii uv old)
  · exact ilow.trans (Finset.subset_insert _ _)
  · exact Finset.insert_subset xh ihigh
  · simpa [ib] using xl
  · intro y ne
    simp [ne]

def sameTrace {X : Type*} (yes no I : Finset X) : Prop := yes ⊆ I ∧ Disjoint no I

open scoped Classical in
noncomputable def lower {X : Type*} [Fintype X] [PartialOrder X] (yes : Finset X) : Finset X :=
  Finset.univ.filter fun x => ∃ y ∈ yes, x ≤ y

open scoped Classical in
noncomputable def upper {X : Type*} [Fintype X] [PartialOrder X] (no : Finset X) : Finset X :=
  Finset.univ.filter fun x => ¬ ∃ y ∈ no, y ≤ x

theorem lower_ideal {X : Type*} [Fintype X] [PartialOrder X] (yes : Finset X) : ideal (lower yes) := by
  classical
  intro x y xy mem
  obtain ⟨z,zy,yz⟩ := (Finset.mem_filter.mp mem).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,zy,xy.trans yz⟩

theorem upper_ideal {X : Type*} [Fintype X] [PartialOrder X] (no : Finset X) : ideal (upper no) := by
  classical
  intro x y xy mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rintro ⟨z,zm,zx⟩
  exact (Finset.mem_filter.mp mem).2 ⟨z,zm,zx.trans xy⟩

theorem fits_iff {X : Type*} [Fintype X] [PartialOrder X] (yes no I : Finset X) :
    fits (lower yes) (upper no) I ↔ ideal I ∧ sameTrace yes no I := by
  classical
  constructor
  · rintro ⟨ii,inc,sub⟩
    refine ⟨ii,fun x hx => inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,le_rfl⟩),?_⟩
    exact Finset.disjoint_left.mpr (fun x hn hi => (Finset.mem_filter.mp (sub hi)).2 ⟨x,hn,le_rfl⟩)
  · rintro ⟨ii,inc,dis⟩
    refine ⟨ii,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := (Finset.mem_filter.mp hx).2
      exact ii hxy (inc hy)
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rintro ⟨y,hy,hxy⟩
      exact Finset.disjoint_left.mp dis hy (ii hxy hx)

end Leaf

namespace Leaf

def penalty {X : Type*} [DecidableEq X] (bot top : X) (I : Finset X) : Nat :=
  (if bot ∈ I then 1 else 0) + (if top ∈ I then 0 else 1)

theorem penalty_le {X : Type*} [DecidableEq X] (bot top : X) (I : Finset X) : penalty bot top I ≤ 2 := by
  unfold penalty
  split <;> split <;> omega

theorem bot_iff {X : Type*} [PartialOrder X] (bot : X) (least : ∀ y, bot ≤ y)
    {I : Finset X} (ii : ideal I) : bot ∈ I ↔ I.Nonempty :=
  ⟨fun h => ⟨_,h⟩, fun ⟨y,h⟩ => ii (least y) h⟩

theorem top_iff {X : Type*} [Fintype X] [PartialOrder X] (top : X) (greatest : ∀ y, y ≤ top)
    {I : Finset X} (ii : ideal I) : top ∈ I ↔ I=Finset.univ := by
  constructor
  · intro h
    exact Finset.eq_univ_of_forall (fun y => ii (greatest y) h)
  · rintro rfl
    exact Finset.mem_univ _

def extra {X : Type*} [DecidableEq X] (bot top : X) (yes : Finset X) : X :=
  if yes=∅ then bot else top

theorem exceptional {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (bot top : X) (least : ∀ y, bot ≤ y) (greatest : ∀ y, y ≤ top)
    {yes no I J : Finset X} (read : yes.Nonempty ∨ no.Nonempty)
    (ii : ideal I) (ij : ideal J) (fi : sameTrace yes no I) (fj : sameTrace yes no J) (diff : I ≠ J)
    (low : penalty bot top I < 2) : penalty bot top I=1 ∧ penalty bot top J=2 ∧
      ¬ (extra bot top yes ∈ I ↔ extra bot top yes ∈ J) := by
  classical
  by_cases ib : bot ∈ I
  · have it : top ∈ I := by by_contra h; simp [penalty,ib,h] at low
    have allI := (top_iff top greatest ii).mp it
    have emptyN : no=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      exact Finset.disjoint_left.mp fi.2 hy (allI ▸ Finset.mem_univ _)
    have hy : yes.Nonempty := read.resolve_right (by simp [emptyN])
    have ny := hy.ne_empty
    obtain ⟨z,hz⟩ := hy
    have jb : bot ∈ J := ij (least z) (fj.1 hz)
    have jt : top ∉ J := fun h => diff (allI.trans ((top_iff top greatest ij).mp h).symm)
    simp [penalty,ib,it,jb,jt,extra,ny]
  · have ei : I=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ib ((bot_iff bot least ii).mpr h))
    have ey : yes=∅ := by exact Finset.subset_empty.mp (ei ▸ fi.1)
    have hn : no.Nonempty := read.resolve_left (by simp [ey])
    obtain ⟨z,hz⟩ := hn
    have jne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => diff (ei.trans h.symm))
    have jb := (bot_iff bot least ij).mpr jne
    have jt : top ∉ J := fun h => Finset.disjoint_left.mp fj.2 hz (ij (greatest z) h)
    simp [penalty,ei,jb,jt,extra,ey]

end Leaf

namespace Leaf

def encode {X A : Type*} [DecidableEq X] (base full : X → A) (I : Finset X) (x : X) : A :=
  if x ∈ I then full x else base x

theorem encode_ne {X A : Type*} [DecidableEq X] (base full : X → A) (sep : ∀ x, base x ≠ full x)
    {I J : Finset X} {x : X} : encode base full I x ≠ encode base full J x ↔ ¬ (x ∈ I ↔ x ∈ J) := by
  by_cases a : x ∈ I <;> by_cases b : x ∈ J <;> simp [encode,a,b,sep x,(sep x).symm]

theorem forkFree {X : Type*} [PartialOrder X] [DecidableEq X] {L U I J : Finset X}
    (fi : fits L U I) (fj : fits L U J) {x : X} (h : ¬ (x ∈ I ↔ x ∈ J)) : x ∈ U \ L := by
  apply Finset.mem_sdiff.mpr
  constructor
  · by_cases k : x ∈ I
    · exact fi.2.2 k
    · exact fj.2.2 (by simpa [k] using h)
  · exact fun l => h (iff_of_true (fi.2.1 l) (fj.2.1 l))

noncomputable def repeatBank {X : Type*} [DecidableEq X] (r : Nat) (free : Finset X) (e : X) :=
  e :: free.toList.flatMap (fun x => List.replicate r x)

theorem repeatLength {X : Type*} [DecidableEq X] (r : Nat) (free : Finset X) (e : X) :
    (repeatBank r free e).length=r*free.card+1 := by
  simp [repeatBank,List.length_flatMap,Nat.mul_comm]

theorem repeatCount {X : Type*} [DecidableEq X] {r : Nat} {free : Finset X} {e x : X} (hx : x ∈ free) :
    (repeatBank r free e).count x = r + (if e=x then 1 else 0) := by
  classical
  unfold repeatBank
  simp only [List.count_cons, beq_iff_eq]
  congr 1
  have gen (l : List X) (nd : l.Nodup) (w : x ∈ l) : (l.flatMap (fun i => List.replicate r i)).count x = r := by
    induction l with
    | nil => simp at w
    | cons a l ih =>
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons, List.count_append]
      by_cases e : a=x
      · subst a
        have z : (l.flatMap (fun i => List.replicate r i)).count x = 0 := by
          rw [List.count_eq_zero]
          intro h
          obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp h
          exact nd.1 ((List.mem_replicate.mp mem).2.symm ▸ hy)
        simp [z]
      · have xl := (List.mem_cons.mp w).resolve_left (Ne.symm e)
        simp [List.count_replicate, e, ih nd.2 xl]
  exact gen free.toList free.nodup_toList (Finset.mem_toList.mpr hx)

theorem terminalUpper {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (base full : X → A) (sep : ∀ x, base x ≠ full x) (bot top : X)
    (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (t z : Nat) (ht : 2 ≤ t)
    (yes no : Finset X) (read : yes.Nonempty ∨ no.Nonempty)
    (I J : Finset X) (fi : fits (lower yes) (upper no) I) (fj : fits (lower yes) (upper no) J)
    (diff : I ≠ J) :
    let bank := repeatBank (2*t+z-3) (upper no \ lower yes) (extra bot top yes)
    ∀ ans, terminalLegal t z (penalty bot top I) bank (encode base full I) ans →
      ¬terminalLegal t z (penalty bot top J) bank (encode base full J) ans := by
  classical
  obtain ⟨ii,tt⟩ := (fits_iff yes no I).mp fi
  obtain ⟨ij,ss⟩ := (fits_iff yes no J).mp fj
  let e := extra bot top yes
  have getDiff {x : X} (d : ¬ (x ∈ I ↔ x ∈ J)) := (encode_ne base full sep).mpr d
  have standard {x : X} (d : ¬ (x ∈ I ↔ x ∈ J)) := @repeatCount X _ (2*t+z-3) (upper no \ lower yes) e x (forkFree fi fj d)
  by_cases p : penalty bot top I < 2
  · obtain ⟨u,v,d⟩ := exceptional bot top least greatest read ii ij tt ss diff p
    apply terminalSeparate _ _ _ _ _ _ _ e (getDiff d)
    rw [standard d, if_pos rfl,u,v]
    omega
  by_cases q : penalty bot top J < 2
  · obtain ⟨u,v,d⟩ := exceptional bot top least greatest read ij ii ss tt diff.symm q
    have d' : ¬ (e ∈ I ↔ e ∈ J) := fun h => d h.symm
    apply terminalSeparate _ _ _ _ _ _ _ e (getDiff d')
    rw [standard d', if_pos rfl,u,v]
    omega
  have d : ∃ x, ¬(x ∈ I ↔ x ∈ J) := by by_contra! b; exact diff (Finset.ext b)
  obtain ⟨x,hx⟩ := d
  apply terminalSeparate _ _ _ _ _ _ _ x (getDiff hx)
  rw [standard hx]
  have := penalty_le bot top I
  have := penalty_le bot top J
  split <;> omega

end Leaf

namespace Leaf

def query {h : Nat} {X : Type*} (site : List Bool → X) (y : Fin h → Bool) (i : Fin h) : X :=
  site ((List.ofFn y).take i.val)

def yesSites {h : Nat} {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin h → Bool) : Finset X :=
  (Finset.univ.filter (fun i => y i = true)).image (query site y)

def noSites {h : Nat} {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin h → Bool) : Finset X :=
  (Finset.univ.filter (fun i => y i = false)).image (query site y)

theorem readSites {h : Nat} {X : Type*} [DecidableEq X] (hh : 0<h) (site : List Bool → X) (y : Fin h → Bool) :
    (yesSites site y).Nonempty ∨ (noSites site y).Nonempty := by
  let k : Fin h := ⟨0,hh⟩
  cases h : y k with
  | false => right; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  | true => left; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

theorem siteTrace {h : Nat} {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin h → Bool) (I : Finset X) :
    sameTrace (yesSites site y) (noSites site y) I ↔ ∀ i, y i = decide (query site y i ∈ I) := by
  classical
  constructor
  · rintro ⟨yes,no⟩ i
    cases h : y i with
    | true =>
      have hi : query site y i ∈ I := yes (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      simp [hi]
    | false =>
      have hi : query site y i ∉ I := Finset.disjoint_left.mp no (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      simp [hi]
  · intro h
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact of_decide_eq_true ((h i).symm.trans (Finset.mem_filter.mp hi).2)
    · apply Finset.disjoint_left.mpr
      intro x hx hin
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have eq := (h i).symm.trans (Finset.mem_filter.mp hi).2
      simp [hin] at eq

end Leaf

namespace Leaf

def recover (h : Nat) {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (t z q : Nat) : Prop :=
  ∃ (site : List Bool → X) (bank : (Fin h → Bool) → List X),
    (∀ y : Fin h → Bool, (List.ofFn (query site y)).Nodup) ∧
    (∀ I, ideal I → ∀ y, sameTrace (yesSites site y) (noSites site y) I → h+(bank y).length ≤ q) ∧
    ∀ I J, ideal I → ideal J → ∀ y, sameTrace (yesSites site y) (noSites site y) I →
      sameTrace (yesSites site y) (noSites site y) J → ∀ ans,
      terminalLegal t z (penalty bot top I) (bank y) (encode base full I) ans →
      terminalLegal t z (penalty bot top J) (bank y) (encode base full J) ans → I=J

end Leaf

namespace Leaf

noncomputable def uncertain {h : Nat} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin h → Bool) : Finset X := upper (noSites site y) \ lower (yesSites site y)

def compatible {h : Nat} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin h → Bool) : Prop := lower (yesSites site y) ⊆ upper (noSites site y)

theorem recoverLower {h : Nat} {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (t z q : Nat) (ht : 2 ≤ t) (ok : recover h bot top base full t z q) :
    ∃ site : List Bool → X, (∀ y, (List.ofFn (query (h:=h) site y)).Nodup) ∧
      ∀ y, compatible (h:=h) site y → h+(2*t+z-3)*(uncertain site y).card ≤ q := by
  classical
  obtain ⟨site,bank,nd,total,sep⟩ := ok
  refine ⟨site,nd,?_⟩
  intro y inc
  let Yes := yesSites site y
  let No := noSites site y
  have fl : fits (lower Yes) (upper No) (lower Yes) := ⟨lower_ideal Yes,Finset.Subset.rfl,inc⟩
  have ab := (fits_iff Yes No _).mp fl
  have price := total _ ab.1 y ab.2
  have count : (2*t+z-3)*(uncertain site y).card ≤ (bank y).length := by
    apply terminalLower (A := A) _ _ ht
    intro x hx
    obtain ⟨I,J,fi,fj,ni,mj,only⟩ := adjacent (lower_ideal Yes) (upper_ideal No) inc hx
    obtain ⟨ii,si⟩ := (fits_iff Yes No _).mp fi
    obtain ⟨ij,sj⟩ := (fits_iff Yes No _).mp fj
    refine ⟨encode base full I,encode base full J,penalty bot top I,penalty bot top J,
      penalty_le _ _ _,penalty_le _ _ _,?_,?_⟩
    · intro v d
      by_contra neq
      have same := only v neq
      exact d (by simp only [encode,same])
    · intro ans lp lq
      exact ni ((sep I J ii ij y si sj ans lp lq).symm ▸ mj)
  omega

theorem recoverUpper {h : Nat} {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (hh : 0<h) (site : List Bool → X)
    (nd : ∀ y, (List.ofFn (query (h:=h) site y)).Nodup)
    (cost : ∀ y, compatible (h:=h) site y → (h+1)+(2*t+z-3)*(uncertain site y).card ≤ q) :
    recover h bot top base full t z q := by
  classical
  let bank (y : Fin h → Bool) := repeatBank (2*t+z-3) (uncertain site y) (extra bot top (yesSites site y))
  refine ⟨site,bank,nd,?_,?_⟩
  · intro I ii y tr
    have fi := (fits_iff _ _ _).mpr ⟨ii,tr⟩
    have h := cost y (fi.2.1.trans fi.2.2)
    dsimp only [bank]
    rw [repeatLength]
    omega
  · intro I J ii ij y si sj ans lp lq
    by_contra diff
    exact terminalUpper base full sep bot top least greatest t z ht _ _ (readSites hh site y)
      I J ((fits_iff _ _ _).mpr ⟨ii,si⟩) ((fits_iff _ _ _).mpr ⟨ij,sj⟩) diff ans lp lq

theorem recover_mono {h : Nat} {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    {bot top : X} {base full : X → A} {t z q q' : Nat} (ok : recover h bot top base full t z q)
    (qq : q ≤ q') : recover h bot top base full t z q' := by
  obtain ⟨site,bank,nd,price,sep⟩ := ok
  exact ⟨site,bank,nd,fun I ii y tr => (price I ii y tr).trans qq,sep⟩

end Leaf

namespace Leaf

def fixedRecover (h : Nat) {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (site : List Bool → X) (t z q : Nat) : Prop :=
  ∃ (bank : (Fin h → Bool) → List X),
    (∀ y : Fin h → Bool, (List.ofFn (query site y)).Nodup) ∧
    (∀ I, ideal I → ∀ y, sameTrace (yesSites site y) (noSites site y) I → h+(bank y).length ≤ q) ∧
    ∀ I J, ideal I → ideal J → ∀ y, sameTrace (yesSites site y) (noSites site y) I →
      sameTrace (yesSites site y) (noSites site y) J → ∀ ans,
      terminalLegal t z (penalty bot top I) (bank y) (encode base full I) ans →
      terminalLegal t z (penalty bot top J) (bank y) (encode base full J) ans → I=J


end Leaf


namespace Leaf

open scoped Classical in
noncomputable def tip {h : Nat} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin h → Bool) : Nat :=
  if uncertain site y = ∅ ∨ ((yesSites site y).Nonempty ∧ (noSites site y).Nonempty)
  then 0 else 1

end Leaf

namespace Leaf

private theorem fixedAdaptive {h : Nat} {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (hh : 0<h) (site : List Bool → X)
    (nd : ∀ y, (List.ofFn (query (h:=h) site y)).Nodup)
    (cost : ∀ y, compatible (h:=h) site y →
      h+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q) :
    fixedRecover h bot top base full site t z q := by
  classical
  let r := 2*t+z-3
  let plain (y : Fin h → Bool) := (uncertain site y).toList.flatMap (fun x => List.replicate r x)
  let extraRead (y : Fin h → Bool) := extra bot top (yesSites site y)
  let bank (y : Fin h → Bool) := if tip site y = 0 then plain y else extraRead y :: plain y
  refine ⟨bank,nd,?_,?_⟩
  · intro I ii y tr
    have fi := (fits_iff _ _ _).mpr ⟨ii,tr⟩
    have price := cost y (fi.2.1.trans fi.2.2)
    have plen : (plain y).length = r*(uncertain site y).card := by
      simp [plain,List.length_flatMap,Nat.mul_comm]
    change h + (bank y).length ≤ q
    by_cases no : tip site y=0
    · simpa [bank,no,plen,r] using price
    · have bnd : tip site y ≤ 1 := by unfold tip; split <;> decide
      simp [bank,no,plen,r]
      omega
  · intro I J ii ij y si sj ans lp lq
    by_contra diff
    have fi := (fits_iff _ _ _).mpr ⟨ii,si⟩
    have fj := (fits_iff _ _ _).mpr ⟨ij,sj⟩
    by_cases zero : tip site y=0
    · have types : uncertain site y = ∅ ∨ ((yesSites site y).Nonempty ∧ (noSites site y).Nonempty) := by
        by_contra bad
        simp [tip,bad] at zero
      have d : ∃ x, ¬(x ∈ I ↔ x ∈ J) := by by_contra! b; exact diff (Finset.ext b)
      obtain ⟨x,hx⟩ := d
      have free : x ∈ uncertain site y := forkFree fi fj hx
      rcases types with empty | ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      · simp [empty] at free
      · have spent (K : Finset X) (ik : ideal K) (sk : sameTrace (yesSites site y) (noSites site y) K) :
            penalty bot top K = 2 := by
          have has : bot ∈ K := ik (least u) (sk.1 hu)
          have lacks : top ∉ K := fun m => Finset.disjoint_left.mp sk.2 hv (ik (greatest v) m)
          simp [penalty,has,lacks]
        have rep := @repeatCount X _ r (uncertain site y) x x free
        change (x :: plain y).count x = _ at rep
        simp only [List.count_cons_self,ite_true] at rep
        have ct : (bank y).count x = r := by simp [bank,zero]; omega
        apply terminalSeparate t z _ _ (bank y) (encode base full I) (encode base full J) x
          ((encode_ne base full sep).mpr hx) _ ans lp lq
        rw [ct,spent I ii si,spent J ij sj]
        dsimp [r]
        omega
    · have eq : bank y = repeatBank r (uncertain site y) (extraRead y) := by
        simp [bank,zero,repeatBank,plain]
      rw [eq] at lp lq
      exact terminalUpper base full sep bot top least greatest t z ht _ _ (readSites hh site y)
        I J fi fj diff ans lp lq


private theorem fixedLower {h : Nat} {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (t z q : Nat) (ht : 2 ≤ t) (site : List Bool → X) (ok : fixedRecover h bot top base full site t z q) :
    (∀ y, (List.ofFn (query (h:=h) site y)).Nodup) ∧
    ∀ y, compatible (h:=h) site y →
      h+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q := by
  classical
  obtain ⟨bank,nd,total,sep⟩ := ok
  refine ⟨nd,?_⟩
  intro y inc
  let yes := yesSites site y
  let no := noSites site y
  let free := uncertain site y
  let r := 2*t+z-3
  have ll : fits (lower yes) (upper no) (lower yes) := ⟨lower_ideal yes,Finset.Subset.rfl,inc⟩
  have lo := (fits_iff yes no _).mp ll
  have budget := total _ lo.1 y lo.2
  have price {I J : Finset X} {x : X} (ii : ideal I) (ij : ideal J)
      (si : sameTrace yes no I) (sj : sameTrace yes no J) (diff : I ≠ J)
      (only : ∀ u, u ≠ x → (u ∈ I ↔ u ∈ J)) :
      z+(t-penalty bot top I)+(t-penalty bot top J) < (bank y).count x := by
    by_contra! cheap
    have one (u : X) (e : encode base full I u ≠ encode base full J u) : u=x := by
      by_contra ne
      exact e (by simp only [encode,only u ne])
    obtain ⟨ans,len,eras,ei,ej⟩ := exists_ans_of_count_le
      (encode base full I) (encode base full J)
      (fun o => decide (o=none)) (by simp)
      (fun v => decide (v.1≠none ∧ v.1≠some v.2)) (by simp)
      x one (bank y) z (t-penalty bot top I) (t-penalty bot top J) cheap
    have := penalty_le bot top I
    have := penalty_le bot top J
    exact diff (sep I J ii ij y si sj ans ⟨len,eras,by omega⟩ ⟨len,eras,by omega⟩)
  have each (x : X) (hx : x ∈ free) : r ≤ (bank y).count x := by
    obtain ⟨I,J,fi,fj,ni,mj,only⟩ := adjacent (lower_ideal yes) (upper_ideal no) inc hx
    obtain ⟨ii,si⟩ := (fits_iff yes no _).mp fi
    obtain ⟨ij,sj⟩ := (fits_iff yes no _).mp fj
    have v := price ii ij si sj (fun e => ni (e.symm ▸ mj)) only
    have := penalty_le bot top I
    have := penalty_le bot top J
    dsimp [r]
    omega
  have weight : (∑ _x ∈ free, r) = r*free.card := by simp [Nat.mul_comm]
  have lim := listCountBound free (bank y)
  by_cases zero : free=∅ ∨ (yes.Nonempty ∧ no.Nonempty)
  · have bound := Finset.sum_le_sum each
    rw [weight] at bound
    have tt : tip site y=0 := ite_eq_left zero
    change h+r*free.card+tip site y ≤ q
    omega
  · have eprice {I J : Finset X} {x : X} (ii : ideal I) (ij : ideal J)
        (si : sameTrace yes no I) (sj : sameTrace yes no J) (except : penalty bot top I ≤ 1)
        (different : ¬ (x ∈ I ↔ x ∈ J)) (only : ∀ u, u ≠ x → (u ∈ I ↔ u ∈ J)) :
        ∃ u ∈ free, r < (bank y).count u := by
      have fi := (fits_iff yes no I).mpr ⟨ii,si⟩
      have fj := (fits_iff yes no J).mpr ⟨ij,sj⟩
      have count := price ii ij si sj (fun e => different (e ▸ Iff.rfl)) only
      have := penalty_le bot top J
      refine ⟨x,forkFree fi fj different,?_⟩
      dsimp [r]
      omega
    have nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => zero (Or.inl eq))
    obtain ⟨v,hv⟩ := nonempty
    obtain ⟨vhi,vlo⟩ := Finset.mem_sdiff.mp hv
    have strict : ∃ u ∈ free, r < (bank y).count u := by
      by_cases has : yes.Nonempty
      · have empty : no=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun a => zero (Or.inr ⟨has,a⟩))
        have miss : top ∉ yes := fun ht => vlo (Finset.mem_filter.mpr ⟨Finset.mem_univ _,top,ht,greatest _⟩)
        let J := (Finset.univ : Finset X).erase top
        have ij : ideal J := by
          intro a b le hb
          have ne := (Finset.mem_erase.mp hb).1
          exact Finset.mem_erase.mpr ⟨fun e => ne (le_antisymm (greatest b) (e ▸ le)),Finset.mem_univ _⟩
        refine eprice (I:=Finset.univ) (J:=J) (x:=top)
          (by intro a b ab hb; exact Finset.mem_univ _) ij ⟨Finset.subset_univ _,by simp [empty]⟩
          ⟨fun w hw => Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ hw),Finset.mem_univ _⟩, by simp [empty]⟩
          (by simp [penalty]) (by simp [J]) ?_
        intro u ne
        simp [J,ne]
      · have empty : yes=∅ := Finset.not_nonempty_iff_eq_empty.mp has
        have miss : bot ∉ no := fun hb => (Finset.mem_filter.mp vhi).2 ⟨bot,hb,least _⟩
        have ij : ideal ({bot} : Finset X) := by
          intro a b le hb
          have eb := Finset.mem_singleton.mp hb
          exact Finset.mem_singleton.mpr (le_antisymm (eb ▸ le) (least a))
        refine eprice (I:=∅) (J:={bot}) (x:=bot)
          (by intro a b ab hb; exact (Finset.notMem_empty _ hb).elim) ij ⟨by simp [empty],by simp⟩
          ⟨by simp [empty],by simpa using miss⟩ (by simp [penalty]) (by simp) ?_
        intro u ne
        simp [ne]
    have bound := Finset.sum_lt_sum each strict
    rw [weight] at bound
    have tt : tip site y=1 := ite_eq_right zero
    change h+r*free.card+tip site y ≤ q
    omega


theorem fixedExact {h : Nat} {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (hh : 0 < h) (site : List Bool → X) :
    fixedRecover h bot top base full site t z q ↔
      (∀ y, (List.ofFn (query (h:=h) site y)).Nodup) ∧ ∀ y, compatible (h:=h) site y →
        h+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q :=
  ⟨fixedLower bot top least greatest base full t z q ht site,fun ⟨nd,bd⟩ =>
    fixedAdaptive bot top least greatest base full sep t z q ht hh site nd bd⟩

theorem compatibleFalse {h : Nat} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) : compatible site (fun _ : Fin h => false) := by
  classical
  simp [compatible,lower,yesSites]

theorem tipBound {h : Nat} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin h → Bool) : tip site y ≤ 1 := by
  unfold tip
  split <;> decide

end Leaf

namespace Code

def price (r k : Nat) := r*(k/2) + k % 2

theorem basePrice (k : Nat) : price 2 k = k := by unfold price; omega

theorem priceCode (r v e : Nat) (he : e ≤ 1) : price r (2*v+e) = r*v+e := by
  have half : (2*v+e)/2 = v := by omega
  have rest : (2*v+e)%2 = e := by omega
  simp only [price,half,rest]

theorem priceMono {r : Nat} (hr : 1≤r) : Monotone (price r) := by
  intro i j LE
  have halves : i/2 ≤ j/2 := by omega
  by_cases same : i/2=j/2
  · unfold price
    rw [same]
    omega
  · have successor : i/2+1 ≤ j/2 := by omega
    have gap := Nat.mul_le_mul_left r successor
    rw [Nat.mul_add,Nat.mul_one] at gap
    unfold price
    omega

theorem priceStrict {r : Nat} (hr : 2≤r) : StrictMono (price r) := by
  intro i j lt
  have halves : i/2 ≤ j/2 := by omega
  by_cases same : i/2=j/2
  · unfold price
    rw [same]
    omega
  · have successor : i/2+1 ≤ j/2 := by omega
    have gap := Nat.mul_le_mul_left r successor
    rw [Nat.mul_add,Nat.mul_one] at gap
    unfold price
    omega

theorem tie {r c k : Nat} (hr : 1≤r) :
    price r k ≤ price r c ↔ k ≤ c+(if r=1 then c % 2 else 0) := by
  by_cases one : r=1
  · subst r
    simp only [price,Nat.one_mul,ite_true]
    omega
  · simp only [one,ite_false,Nat.add_zero]
    exact (priceStrict (r:=r) (by omega)).le_iff_le

theorem freshSchedule {α X : Type*} [Fintype X] [Nonempty X] {h : Nat}
    (cap : h ≤ Fintype.card X) : ∃ site : List α → X,
      ∀ y : Fin h → α, (List.ofFn (fun i : Fin h => site ((List.ofFn y).take i.val))).Nodup := by
  classical
  let e : Fin h ↪ X := (Fin.castLEEmb cap).trans (Fintype.equivFin X).symm.toEmbedding
  let site (l : List α) := if lt : l.length<h then e ⟨l.length,lt⟩ else Classical.arbitrary X
  refine ⟨site,fun y => ?_⟩
  have eq : (fun i : Fin h => site ((List.ofFn y).take i.val)) = e := by
    funext i
    simp [site,List.length_take,List.length_ofFn,i.isLt]
  rw [eq]
  exact List.nodup_ofFn.mpr e.injective

end Code

namespace Code

theorem minimax {A Y : Type*} [Fintype Y] (h : Nat)
    (works : A → Nat → Nat → Nat → Prop) (legal : A → Prop) (live : A → Y → Prop)
    (vars tip : A → Y → Nat) (existsLegal : ∃ P, legal P)
    (existsLive : ∀ P, legal P → ∃ y, live P y)
    (bit : ∀ P y, live P y → tip P y ≤ 1)
    (criterion : ∀ P t z q, 2 ≤ t → (works P t z q ↔ legal P ∧
      ∀ y, live P y → h+(2*t+z-3)*vars P y+tip P y ≤ q)) :
    ∃ C : Nat, (∃ P, works P 2 1 (h+C)) ∧
      (∀ P q, works P 2 1 q → h+C ≤ q) ∧
      ∀ t z : Nat, 2 ≤ t →
        let r := 2*t+z-3
        (∀ q, (∃ P,works P t z q) ↔ h+r*(C/2)+C % 2 ≤ q) ∧
        (∀ P, ((∃ q,works P t z q ∧ ∀ T q',works T t z q' → q≤q') ↔
          works P 2 1 (h+C+(if r=1 then C % 2 else 0)))) := by
  classical
  let good (P : A) := Finset.univ.filter (live P)
  let enc (P : A) (y : Y) := 2*vars P y + tip P y
  let worst (P : A) := (good P).sup (enc P)
  have leafEq (P : A) (r : Nat) (y : Y) (hy : live P y) :
      r*vars P y+tip P y = price r (enc P y) := (priceCode _ _ _ (bit P y hy)).symm
  have peak (P : A) (ok : legal P) : ∃ y, live P y ∧ worst P=enc P y := by
    obtain ⟨y,hy⟩ := existsLive P ok
    obtain ⟨v,m,eq⟩ := Finset.exists_mem_eq_sup (good P)
      ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩ (enc P)
    exact ⟨v,(Finset.mem_filter.mp m).2,eq⟩
  have bound (P : A) (y : Y) (hy : live P y) : enc P y ≤ worst P :=
    Finset.le_sup (f:=enc P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have priceAt (P : A) (t z q : Nat) (ht : 2≤t) : works P t z q ↔
      legal P ∧ h+price (2*t+z-3) (worst P) ≤ q := by
    rw [criterion P t z q ht]
    constructor
    · rintro ⟨ok,all⟩
      obtain ⟨y,hy,w⟩ := peak P ok
      refine ⟨ok,?_⟩
      simpa only [w,←leafEq P _ y hy,Nat.add_assoc] using all y hy
    · rintro ⟨ok,qb⟩
      refine ⟨ok,fun y hy => ?_⟩
      rw [Nat.add_assoc,leafEq P _ y hy]
      exact (Nat.add_le_add_left (priceMono (by omega) (bound P y hy)) h).trans qb
  have base (P : A) (q : Nat) : works P 2 1 q ↔ legal P ∧ h+worst P ≤ q := by
    simpa only [show 2*2+1-3=2 by decide,basePrice] using priceAt P 2 1 q (by decide)
  have ex : ∃ k, ∃ P, legal P ∧ worst P=k := by
    obtain ⟨P,hP⟩ := existsLegal
    exact ⟨worst P,P,hP,rfl⟩
  let C := Nat.find ex
  obtain ⟨opt,okOpt,optC⟩ := Nat.find_spec ex
  have cMin (P : A) (ok : legal P) : C ≤ worst P :=
    Nat.find_min' ex ⟨P,ok,rfl⟩
  refine ⟨C,⟨opt,(base opt _).mpr ⟨okOpt,by rw [optC]⟩⟩,?_,?_⟩
  · intro P q feas
    obtain ⟨ok,b⟩ := (base P q).mp feas
    exact (Nat.add_le_add_left (cMin P ok) h).trans b
  · intro t z ht
    let r := 2*t+z-3
    have hr : 1≤r := by dsimp [r]; omega
    have first : ∀ q, (∃ P, works P t z q) ↔ h+price r C ≤ q := by
      intro q
      constructor
      · rintro ⟨P,feas⟩
        obtain ⟨ok,v⟩ := (priceAt P t z q ht).mp feas
        exact (Nat.add_le_add_left (priceMono hr (cMin P ok)) h).trans v
      · intro v
        exact ⟨opt,(priceAt opt t z q ht).mpr ⟨okOpt,by simpa only [optC] using v⟩⟩
    refine ⟨fun q => by simpa only [price,←Nat.add_assoc] using first q,?_⟩
    intro P
    have best : (∃ q, works P t z q ∧ ∀ T q', works T t z q' → q≤q') ↔
        works P t z (h+price r C) := by
      constructor
      · rintro ⟨q,feas,lowest⟩
        obtain ⟨T,hT⟩ := (first _).mpr le_rfl
        obtain ⟨ok,b⟩ := (priceAt P t z q ht).mp feas
        exact (priceAt P t z _ ht).mpr ⟨ok,b.trans (lowest T _ hT)⟩
      · intro feas
        exact ⟨_,feas,fun T q' feasible => (first q').mp ⟨T,feasible⟩⟩
    rw [best,priceAt P t z _ ht,base]
    change (legal P ∧ h + price r (worst P) ≤ h + price r C) ↔
      legal P ∧ h + worst P ≤ h + C + (if r=1 then C % 2 else 0)
    rw [Nat.add_assoc h C,Nat.add_le_add_iff_left,Nat.add_le_add_iff_left,tie hr]

end Code

namespace RowLift
abbrev Word := Nat → Fin 3

def Up (a c : Fin 3) := (a.val + 1) % 3 = c.val

def Valid (b : Nat) (A : Word) := ∀ j < b, A j ≠ A (j+1)

noncomputable def pref (A : Word) (j : Nat) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ((Finset.range j).filter (fun i => Up (A i) (A (i+1)))).card

lemma pref_zero (A : Word) : pref A 0 = 0 := by
  classical
  simp [pref]

lemma pref_succ (A : Word) (j : Nat) :
    pref A (j+1) = pref A j + (if ((A j).val + 1) % 3 = (A (j+1)).val then 1 else 0) := by
  classical
  by_cases h : Up (A j) (A (j+1))
  · have he : ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]
  · have he : ¬ ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]

def rise (a c : Fin 3) : Nat := if (a.val + 1) % 3 = c.val then 1 else 0

theorem square_rises : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    rise a b + rise b d = rise a c + rise c d := by decide

theorem color_step : ∀ a c : Fin 3, a ≠ c →
    (((a.val : Int) + 2 * (rise a c : Int) - 1) % 3) = (c.val : Int) := by decide

theorem pref_add_rise (A : Nat → Fin 3) (j : Nat) :
    pref A (j+1) = pref A j + rise (A j) (A (j+1)) := pref_succ A j

theorem adjacent_row_rises (F G : Nat → Fin 3) (b : Nat)
    (hF : ∀ j < b, F j ≠ F (j+1)) (hG : ∀ j < b, G j ≠ G (j+1))
    (hFG : ∀ j ≤ b, F j ≠ G j) (j : Nat) (hj : j ≤ b) :
    pref F j + rise (F j) (G j) = rise (F 0) (G 0) + pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have hj' : j < b := by omega
    have ha := ih (by omega)
    have hb := square_rises (F j) (F (j+1)) (G j) (G (j+1))
      (hF j hj') (hFG j (by omega)) (hFG (j+1) hj) (hG j hj')
    rw [pref_add_rise F j, pref_add_rise G j]
    omega

theorem grid_rises (f : Nat → Nat → Fin 3) (b l : Nat)
    (hv : ∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j)
    (hh : ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1))
    (i j : Nat) (hi : i ≤ l) (hj : j ≤ b) :
    pref (f 0) j + pref (fun k => f k j) i =
      pref (fun k => f k 0) i + pref (f i) j := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have hi' : i < l := by omega
    have ha := ih (by omega)
    have hb := adjacent_row_rises (f i) (f (i+1)) b (hh i (by omega)) (hh _ hi) (hv i hi') j hj
    rw [pref_add_rise (fun k => f k j) i, pref_add_rise (fun k => f k 0) i]
    omega

theorem color_from_rises (F : Nat → Fin 3) (l : Nat) (hv : ∀ i < l, F i ≠ F (i+1)) :
    (((F 0).val : Int) + 2 * (pref F l : Int) - (l : Int)) % 3 = ((F l).val : Int) := by
  induction l with
  | zero =>
    have h := (F 0).isLt
    simp only [pref, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    omega
  | succ l ih =>
    have ha := ih (fun i hi => hv i (by omega))
    have hb := color_step (F l) (F (l+1)) (hv l (by omega))
    rw [pref_add_rise]
    push_cast
    omega

theorem pref_congr (F G : Nat → Fin 3) (b : Nat) (h : ∀ j ≤ b, F j = G j) (j : Nat)
    (hj : j ≤ b) : pref F j = pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref_add_rise, pref_add_rise, ih (by omega), h j (by omega), h _ hj]

lemma pref_bounds (A : Word) {j b : Nat} (h : j ≤ b) :
    pref A j ≤ pref A b ∧ pref A b ≤ pref A j + (b-j) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [pref_succ]
    split <;> omega


end RowLift

abbrev paint (v : Nat) : Fin 3 := ⟨v % 3, Nat.mod_lt _ (by decide)⟩

theorem paint_front (v : Nat) : RowLift.rise (paint v) (paint (v+1)) = 1 := by
  unfold RowLift.rise
  apply ite_eq_left
  change ((v % 3)+1) % 3 = (v+1) % 3
  omega

theorem paint_back (v : Nat) : RowLift.rise (paint (v+2)) (paint (v+1)) = 0 := by
  unfold RowLift.rise
  apply ite_eq_right
  change ¬ (((v+2) % 3)+1) % 3 = (v+1) % 3
  omega

theorem row_two {n phase : Nat} (F : Nat → Nat → Fin 3)
    (hor : ∀ j≤n, ∀ i<n+1, F j i ≠ F j (i+1))
    (ver : ∀ j<n, ∀ i≤n+1, F j i ≠ F (j+1) i)
    (left : ∀ j≤n, F j 0 = paint (phase+j+2))
    (right : ∀ j≤n, F j (n+1) = paint (phase+(n+1)+j))
    (lower : ∀ i≤n, F 0 i = paint (phase+i+2)) :
    ∀ j≤n, ∀ i≤n+1, F j i = paint (phase+i+j) ∨ F j i = paint (phase+i+j+2) := by
  have bottom (i : Nat) (hi : i≤n) : RowLift.pref (F 0) i=i := by
    induction i with
    | zero => exact RowLift.pref_zero _
    | succ i ih =>
      rw [RowLift.pref_add_rise,ih (by omega),lower i (by omega),lower _ hi]
      rw [show phase+(i+1)+2 = (phase+i+2)+1 by omega,paint_front]
  have count : ∀ j≤n, RowLift.pref (F j) (n+1) = n := by
    intro j hj
    induction j with
    | zero =>
      rw [RowLift.pref_add_rise,bottom n le_rfl,lower n le_rfl,right _ (by omega)]
      simpa [Nat.add_assoc] using congrArg (n+·) (paint_back (phase+n))
    | succ j ih =>
      have e := RowLift.adjacent_row_rises (F j) (F (j+1)) (n+1) (hor j (by omega))
        (hor _ hj) (ver j (by omega)) _ le_rfl
      rw [ih (by omega),right _ (by omega),right _ hj,left _ (by omega),left _ hj] at e
      rw [show phase+(n+1)+(j+1) = phase+(n+1)+j+1 by omega,paint_front,
        show phase+(j+1)+2=phase+j+2+1 by omega,paint_front] at e
      omega
  intro j hj i hi
  have bounds := RowLift.pref_bounds (F j) hi
  have lbound := RowLift.pref_bounds (F j) (Nat.zero_le i)
  rw [RowLift.pref_zero] at lbound
  rw [count _ hj] at bounds
  have color := RowLift.color_from_rises (F j) i (fun i' h => hor j hj i' (by omega))
  rw [left _ hj] at color
  by_cases e : RowLift.pref (F j) i = i
  · right; apply Fin.ext; change (F j i).val = (phase+i+j+2) % 3
    dsimp [paint] at color
    omega
  · left; apply Fin.ext; change (F j i).val = (phase+i+j) % 3
    dsimp [paint] at color
    omega


namespace Mesh
abbrev side (b : Nat) := b+3
abbrev edge (b : Nat) := 2*side b+b
abbrev mid (b x : Nat) := side b ≤ x ∧ x ≤ side b+b
abbrev gap (b x : Nat) := b<x ∧ x<side b
def band (b x : Nat) := x % side b ≤ b
def border (b x : Nat) := x≤b ∨ 2*side b≤x
def mesh (b x y : Nat) := x≤edge b ∧ y≤edge b ∧ (band b x ∨ band b y)
def junc (b x y : Nat) := mid b x ∧ mid b y

theorem bands {b x : Nat} (hx : x≤edge b) : band b x ↔ border b x ∨ mid b x := by
  unfold band border mid
  by_cases lo : x<side b
  · rw [Nat.mod_eq_of_lt lo]; dsimp [side] at *; omega
  by_cases high : x<2*side b
  · rw [Nat.mod_eq_sub_mod (by omega : side b ≤ x),Nat.mod_eq_of_lt (by omega)]
    dsimp [side] at *; omega
  · rw [Nat.mod_eq_sub_mod (by omega : side b ≤ x),Nat.mod_eq_sub_mod (by omega : side b ≤ x-side b)]
    have sm : x-side b-side b<side b := by dsimp [side,edge] at *; omega
    rw [Nat.mod_eq_of_lt sm]; dsimp [edge,side] at *; omega

theorem joint_iff (b x y : Nat) :
    mesh b x y ∧ band b x ∧ band b y ∧ ¬ border b x ∧ ¬ border b y ↔ junc b x y := by
  unfold mesh junc
  constructor
  · rintro ⟨⟨hx,hy,_⟩,bx,by',lx,ly⟩
    exact ⟨((bands hx).mp bx).resolve_left lx,((bands hy).mp by').resolve_left ly⟩
  · rintro ⟨hx,hy⟩
    have bounds {v : Nat} (m : mid b v) : v≤edge b ∧ ¬border b v := by
      dsimp [mid,edge,border,side] at *; omega
    have mx := bounds hx; have my := bounds hy
    have bx := (bands mx.1).mpr (Or.inr hx)
    have by' := (bands my.1).mpr (Or.inr hy)
    exact ⟨⟨mx.1,my.1,Or.inl bx⟩,bx,by',mx.2,my.2⟩

structure Choice (b : Nat) where
  cell : Nat → Nat → Bool
  inside : ∀ {x y}, cell x y=true → junc b x y
  left : ∀ {x y}, junc b x y → cell (x+1) y=true → cell x y=true
  down : ∀ {x y}, junc b x y → cell x (y+1)=true → cell x y=true

def piece (b x y : Nat) : Nat :=
  if mid b y ∧ gap b x then x-b else if mid b x ∧ gap b y then y-b else 0

def draw (b : Nat) (s : Nat → Nat → Bool) (x y : Nat) : Fin 3 :=
  paint (x+y+ if s x y then 2 else piece b x y)

def good (b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x y, mesh b x y →
    (mesh b (x+1) y → f x y ≠ f (x+1) y) ∧ (mesh b x (y+1) → f x y ≠ f x (y+1))

theorem mid_gap_disj {b x : Nat} : mid b x → ¬gap b x := by
  dsimp [mid,gap]; omega

theorem piece_symm (b x y : Nat) : piece b x y = piece b y x := by
  unfold piece
  split_ifs with a c d <;> try rfl
  exact (mid_gap_disj a.1 c.2).elim

theorem paint_ne (u v : Nat) : paint u ≠ paint v ↔ u % 3 ≠ v % 3 := by
  exact not_congr Fin.ext_iff

theorem shifted_ne {q a c : Nat} (h : a % 3 ≠ (1+c) % 3) : paint (q+a) ≠ paint (q+1+c) := by
  intro eq
  have v : q+a ≡ q+(1+c) [MOD 3] := by
    simpa [Nat.add_assoc,Nat.ModEq] using congrArg Fin.val eq
  exact h (Nat.ModEq.add_left_cancel' q v)

theorem draw_h {b : Nat} (s : Choice b) {x y : Nat} (l : mesh b x y)
    (r : mesh b (x+1) y) : draw b s.cell x y ≠ draw b s.cell (x+1) y := by
  have bx := bands l.1
  have bx' := bands r.1
  have by' := bands l.2.1
  rcases l with ⟨lx,ly,px⟩; rcases r with ⟨rx,_,pr⟩
  have inside₁ := s.inside (x:=x) (y:=y)
  have inside₂ := s.inside (x:=x+1) (y:=y)
  have lower := s.left (x:=x) (y:=y)
  by_cases m : mid b y
  · have ng := mid_gap_disj m
    unfold draw
    rw [show x+1+y=x+y+1 by omega]
    apply shifted_ne
    simp only [piece,m,ng,and_false,true_and,ite_false]
    cases a : s.cell x y <;> cases c : s.cell (x+1) y <;>
      simp only [Bool.false_eq_true, eq_self,ite_true,ite_false] <;>
      simp_all only [junc,mid,gap,side,true_implies,imp_false,not_and,not_true_eq_false] <;>
      (try split_ifs) <;> simp_all <;> omega
  · have n₁ : s.cell x y = false := by cases e : s.cell x y <;> simp_all [junc]
    have n₂ : s.cell (x+1) y = false := by cases e : s.cell (x+1) y <;> simp_all [junc]
    have same : piece b x y = piece b (x+1) y := by
      simp only [piece,m,false_and,ite_false]
      by_cases g : gap b y
      · have nb : ¬band b y := by rw [by']; dsimp [border,mid,gap,side] at *; omega
        have b₁ := bx.mp (px.resolve_right nb)
        have b₂ := bx'.mp (pr.resolve_right nb)
        have e : mid b x ↔ mid b (x+1) := by dsimp [border,mid,side] at *; omega
        simp [e]
      · simp [g]
    simp only [draw,n₁,n₂,Bool.false_eq_true,ite_false]
    rw [same]
    rw [paint_ne]; omega

def Choice.swap {b : Nat} (s : Choice b) : Choice b where
  cell x y := s.cell y x
  inside h := And.comm.mp (s.inside h)
  left h c := s.down (And.comm.mp h) c
  down h c := s.left (And.comm.mp h) c

theorem draw_v {b : Nat} (s : Choice b) {x y : Nat} (l : mesh b x y)
    (u : mesh b x (y+1)) : draw b s.cell x y ≠ draw b s.cell x (y+1) := by
  have v := draw_h s.swap (x:=y) (y:=x) (by exact ⟨l.2.1,l.1,l.2.2.symm⟩)
    (by exact ⟨u.2.1,u.1,u.2.2.symm⟩)
  simpa only [draw,Choice.swap,add_comm y x,add_comm (y+1) x,piece_symm b y x,piece_symm b (y+1) x] using v

theorem good_draw {b : Nat} (s : Choice b) : good b (draw b s.cell) :=
  fun _ _ h => ⟨draw_h s h,draw_v s h⟩

end Mesh

namespace Mesh
abbrev orig (b : Nat) := b+2
abbrev width (b : Nat) := b+1
abbrev phase (b : Nat) := orig b + orig b

def zeroCell (_ _ : Nat) := false
def base (b : Nat) := draw b zeroCell
def fixedOut (b : Nat) (f : Nat → Nat → Fin 3) :=
  ∀ x y, mesh b x y → ¬junc b x y → f x y = base b x y

def box (b : Nat) (f : Nat → Nat → Fin 3) (j i : Nat) :=
  if j=0 then paint (phase b+i+(if i≤width b then 2 else 0)) else
  if i=0 then paint (phase b+j+2) else
  if i=width b+1 then paint (phase b+i+j) else f (orig b+i) (orig b+j)

theorem in_box {b i : Nat} (h : i≤width b+1) :
    mid b (orig b+i) ↔ 0 < i ∧ i≤width b := by
  dsimp [mid,side,orig,width] at *; omega

theorem bound_box {b i : Nat} (h : i≤width b+1) : orig b+i ≤ edge b := by
  dsimp [orig,edge,side,width] at *; omega

theorem mesh_box {b i j : Nat} (hi : i≤width b+1) (hj : j≤width b)
    (alive : 0 < j ∨ (0 < i ∧ i≤width b)) :
    mesh b (orig b+i) (orig b+j) := by
  have x := bound_box hi
  have y := bound_box (show j≤width b+1 by omega)
  refine ⟨x,y,?_⟩
  rcases alive with a|a
  · exact Or.inr ((bands y).mpr (Or.inr ((in_box (by omega)).mpr ⟨a,hj⟩)))
  · exact Or.inl ((bands x).mpr (Or.inr ((in_box hi).mpr a)))

theorem box_eq {b : Nat} {f : Nat → Nat → Fin 3} (fix : fixedOut b f) {i j : Nat}
    (hi : i≤width b+1) (hj : j≤width b) (alive : 0 < j ∨ (0 < i ∧ i≤width b)) :
    box b f j i = f (orig b+i) (orig b+j) := by
  have mesh' := mesh_box hi hj alive
  have mx := in_box hi
  have my := in_box (b:=b) (i:=j) (by omega)
  by_cases j0 : j=0
  · subst j
    have xi : 0 < i ∧ i≤width b := by omega
    have ix := mx.mpr xi
    have ng : ¬mid b (orig b+0) := by dsimp [orig,mid,side]; omega
    have gapY : gap b (orig b+0) := by dsimp [orig,gap,side]; omega
    rw [fix _ _ mesh' (fun a => ng a.2)]
    simp only [box,ite_true,xi.2,base,draw,zeroCell,Bool.false_eq_true,ite_false]
    apply congrArg paint; unfold piece
    split_ifs <;> dsimp [orig,phase,mid,gap,side,width] at * <;> omega
  · have jy : mid b (orig b+j) := my.mpr ⟨by omega,hj⟩
    have ng := mid_gap_disj jy
    by_cases i0 : i=0
    · subst i
      have nx : ¬mid b (orig b+0) := by dsimp [orig,mid,side]; omega
      have gx : gap b (orig b+0) := by dsimp [orig,gap,side]; omega
      rw [fix _ _ mesh' (fun a => nx a.1)]
      simp only [box,j0,ite_false,ite_true,base,draw,zeroCell,Bool.false_eq_true]
      apply congrArg paint; unfold piece
      split_ifs <;> dsimp [orig,phase,mid,gap,side,width] at * <;> omega
    by_cases ie : i=width b+1
    · have nx : ¬mid b (orig b+i) := by dsimp [orig,mid,side,width] at *; omega
      have gx : ¬gap b (orig b+i) := by dsimp [orig,gap,side,width] at *; omega
      rw [fix _ _ mesh' (fun a => nx a.1)]
      unfold box; rw [ite_eq_right j0,ite_eq_right i0,ite_eq_left ie]
      change paint (phase b+i+j) = paint (orig b+i+(orig b+j)+piece b (orig b+i) (orig b+j))
      apply congrArg paint; unfold piece
      split_ifs <;> dsimp [orig,phase,mid,gap,side,width] at * <;> omega
    · simp [box,j0,i0,ie]

theorem box_two {b : Nat} {f : Nat → Nat → Fin 3} (hf : good b f) (fix : fixedOut b f)
    {i j : Nat} (hi : 0 < i ∧ i≤width b) (hj : 0 < j ∧ j≤width b) :
    f (orig b+i) (orig b+j) = paint (phase b+i+j) ∨
    f (orig b+i) (orig b+j) = paint (phase b+i+j+2) := by
  have left (j : Nat) (_ : j≤width b) : box b f j 0 = paint (phase b+j+2) := by
    by_cases h : j=0 <;> simp [box,h]
  have right (j : Nat) (_ : j≤width b) :
      box b f j (width b+1) = paint (phase b+(width b+1)+j) := by
    by_cases h : j=0 <;> simp [box,h]
  have bot (i : Nat) (hi : i≤width b) : box b f 0 i = paint (phase b+i+2) := by simp [box,hi]
  have hor (j : Nat) (hj' : j≤width b) (i : Nat) (hi' : i < width b+1) :
      box b f j i ≠ box b f j (i+1) := by
    by_cases h : j=0
    · subst j
      by_cases e : i=width b
      · subst i; rw [bot _ le_rfl,right _ (by omega)]
        intro v; have q := congrArg Fin.val v; dsimp [paint] at q; omega
      · rw [bot _ (by omega),bot _ (by omega)]
        intro v; have q := congrArg Fin.val v; dsimp [paint] at q; omega
    · have a : 0 < j := by omega
      rw [box_eq fix (by omega) hj' (Or.inl a),box_eq fix (by omega) hj' (Or.inl a)]
      have g := (hf _ _ (mesh_box (i:=i) (by omega) hj' (Or.inl a))).1
        (show mesh b (orig b+i+1) (orig b+j) from mesh_box (i:=i+1) (by omega) hj' (Or.inl a))
      exact g
  have ver (j : Nat) (hj' : j < width b) (i : Nat) (hi' : i≤width b+1) :
      box b f j i ≠ box b f (j+1) i := by
    by_cases il : i=0
    · subst i; rw [left _ (by omega),left _ (by omega)]
      intro v; have q := congrArg Fin.val v; dsimp [paint] at q; omega
    by_cases ir : i=width b+1
    · subst i; rw [right _ (by omega),right _ (by omega)]
      intro v; have q := congrArg Fin.val v; dsimp [paint] at q; omega
    have inner : 0 < i ∧ i≤width b := by omega
    rw [box_eq fix hi' (by omega) (Or.inr inner),box_eq fix hi' (by omega) (Or.inr inner)]
    exact (hf _ _ (mesh_box hi' (by omega) (Or.inr inner))).2
      (show mesh b (orig b+i) (orig b+j+1) from mesh_box hi' (j:=j+1) (by omega) (Or.inr inner))
  have ans := row_two (box b f) hor ver left right bot j hj.2 i (by omega)
  rwa [box_eq fix (by omega) hj.2 (Or.inr hi)] at ans

end Mesh

namespace Mesh
abbrev Shade := Nat → Nat → Fin 3

theorem two_colors {b : Nat} {f : Shade} (goodf : good b f) (fix : fixedOut b f)
    {x y : Nat} (cell : junc b x y) : f x y = paint (x+y) ∨ f x y = paint (x+y+2) := by
  let i := x-orig b; let j := y-orig b
  have hi : 0 < i ∧ i≤width b := by dsimp [i,orig,width,mid,side,junc] at *; omega
  have hj : 0 < j ∧ j≤width b := by dsimp [j,orig,width,mid,side,junc] at *; omega
  have ex : orig b+i=x := by dsimp [i,orig,width,mid,side,junc] at *; omega
  have ey : orig b+j=y := by dsimp [j,orig,width,mid,side,junc] at *; omega
  have e := box_two goodf fix hi hj
  rwa [ex,ey,show phase b+i+j=x+y by dsimp [phase]; omega] at e

def bit (b : Nat) (f : Shade) (x y : Nat) : Bool :=
  decide (mid b x ∧ mid b y ∧ f x y = paint (x+y+2))

theorem bit_spec {b x y : Nat} {f : Shade} :
    bit b f x y = true ↔ junc b x y ∧ f x y = paint (x+y+2) := by
  simp [bit,junc,and_assoc]

def recovered {b : Nat} {f : Shade} (goodf : good b f) (fix : fixedOut b f) : Choice b where
  cell := bit b f
  inside h := (bit_spec.mp h).1
  left := by
    intro x y h q
    refine bit_spec.mpr ⟨h,?_⟩
    have that := bit_spec.mp q
    rcases two_colors goodf fix h with e|e
    · have ne := (goodf x y ((joint_iff b x y).mpr h).1).1 ((joint_iff b (x+1) y).mpr that.1).1
      rw [e,that.2] at ne
      exact False.elim (ne (by apply Fin.ext; dsimp [paint]; omega))
    · exact e
  down := by
    intro x y h q
    refine bit_spec.mpr ⟨h,?_⟩
    have that := bit_spec.mp q
    rcases two_colors goodf fix h with e|e
    · have ne := (goodf x y ((joint_iff b x y).mpr h).1).2 ((joint_iff b x (y+1)).mpr that.1).1
      rw [e,that.2] at ne
      exact False.elim (ne (by apply Fin.ext; dsimp [paint]; omega))
    · exact e

theorem piece_mid {b x y : Nat} (h : junc b x y) : piece b x y = 0 := by
  simp [piece,mid_gap_disj h.1,mid_gap_disj h.2]

theorem recovered_eq {b : Nat} {f : Shade} (goodf : good b f) (fix : fixedOut b f)
    {x y : Nat} (h : mesh b x y) : draw b (recovered goodf fix).cell x y=f x y := by
  change draw b (bit b f) x y = f x y
  by_cases c : junc b x y
  · unfold draw
    rw [piece_mid c]
    cases e : bit b f x y
    · simp
      rcases two_colors goodf fix c with he|he
      · exact he.symm
      · rw [bit_spec.mpr ⟨c,he⟩] at e; contradiction
    · simpa using (bit_spec.mp e).2.symm
  · rw [fix _ _ h c]
    have e : bit b (base b) x y = false := by
      cases e : bit b (base b) x y <;> simp_all [bit_spec]
    simp [base,draw,zeroCell,e]
    by_cases he : bit b f x y
    · exact False.elim (c (bit_spec.mp he).1)
    · simp [he]

def allCell (b : Nat) (x y : Nat) := decide (mid b x ∧ mid b y)
def vacant (b : Nat) : Choice b where
  cell := zeroCell
  inside h := by contradiction
  left _ h := by contradiction
  down _ h := by contradiction

def loaded (b : Nat) : Choice b where
  cell := allCell b
  inside h := by simpa [allCell,junc] using h
  left h _ := by simpa [allCell,junc] using h
  down h _ := by simpa [allCell,junc] using h

theorem draw_fixed {b : Nat} (s : Choice b) : fixedOut b (draw b s.cell) := by
  intro x y _ h
  have e : s.cell x y = false := by
    cases d : s.cell x y
    · rfl
    · exact (h (s.inside d)).elim
  simp [draw,base,zeroCell,e]

theorem loaded_diff {b x y : Nat} (h : junc b x y) :
    base b x y ≠ draw b (loaded b).cell x y := by
  have sel : (loaded b).cell x y=true := decide_eq_true h
  simp [base,draw,zeroCell,sel,piece_mid h,paint_ne]
  omega

theorem base_affine {b x y : Nat} (h : mesh b x y)
    (pin : border b x ∨ border b y ∨ (band b x ∧ band b y)) : (base b x y).val = (x+y)%3 := by
  have bx := (bands h.1)
  have by' := (bands h.2.1)
  have bad {v : Nat} : gap b v → ¬border b v ∧ ¬mid b v := by dsimp [gap,border,mid,side]; omega
  have zero : piece b x y=0 := by
    unfold piece
    split_ifs with e f
    · have bg := bad e.2; have xno : ¬band b x := fun q => (bx.mp q).elim bg.1 bg.2
      rcases pin with pin|pin|pin
      · exact (bg.1 pin).elim
      · dsimp [mid,border,side] at e pin; omega
      · exact (xno pin.1).elim
    · have bg := bad f.2; have yno : ¬band b y := fun q => (by'.mp q).elim bg.1 bg.2
      rcases pin with pin|pin|pin
      · dsimp [mid,border,side] at f pin; omega
      · exact (bg.1 pin).elim
      · exact (yno pin.2).elim
    · rfl
  simp [base,draw,zeroCell,zero]

end Mesh

namespace Mesh
abbrev Point := Nat × Nat
def toView (b : Nat) : Finset Point :=
  ((Finset.range (edge b+1)) ×ˢ (Finset.range (edge b+1))).filter
    (fun p => p.1 % side b≤b ∨ p.2 % side b≤b)
def toJunction (b : Nat) : Finset Point := (toView b).filter
  (fun p => p.1 % side b≤b ∧ p.2 % side b≤b ∧ ¬(p.1≤b ∨ 2*side b≤p.1) ∧ ¬(p.2≤b ∨ 2*side b≤p.2))
theorem memView {b : Nat} {v : Point} : v∈toView b ↔ mesh b v.1 v.2 := by
  simp [toView,mesh,band,and_assoc,Nat.lt_succ_iff]
theorem memJunction {b : Nat} {v : Point} : v∈toJunction b ↔ junc b v.1 v.2 := by
  simpa only [toJunction,Finset.mem_filter,memView,band,border] using
    (show _ ↔ _ from joint_iff b v.1 v.2)

def agree (U : Finset Point) (f g : Shade) := ∀ v∈U, f v.1 v.2=g v.1 v.2
def fits (b : Nat) (f : Shade) := good b f ∧ fixedOut b f
def full (b : Nat) := draw b (loaded b).cell

theorem fixed_fin {b : Nat} {f : Shade} :
    agree (toView b \ toJunction b) f (base b) ↔ fixedOut b f := by
  constructor
  · intro p x y hm hj
    exact p (x,y) (Finset.mem_sdiff.mpr ⟨memView.mpr hm,fun m => hj (memJunction.mp m)⟩)
  · intro p v hv
    exact p _ _ (memView.mp (Finset.mem_sdiff.mp hv).1)
      (fun j => (Finset.mem_sdiff.mp hv).2 (memJunction.mpr j))

theorem fits_draw {b : Nat} (s : Choice b) : fits b (draw b s.cell) :=
  ⟨good_draw s,draw_fixed s⟩
theorem fits_recovered {b : Nat} {f : Shade} (fit : fits b f) :
    agree (toView b) f (draw b (recovered fit.1 fit.2).cell) :=
  fun _ hv => (recovered_eq fit.1 fit.2 (memView.mp hv)).symm

abbrev Site (b : Nat) := Fin (width b) × Fin (width b)
def siteAt {b : Nat} (u : Site b) : Point := (side b+u.1.val,side b+u.2.val)
def siteTo {b x y : Nat} (h : junc b x y) : Site b :=
  (⟨x-side b,by dsimp [junc,mid,side,width] at *; omega⟩,
    ⟨y-side b,by dsimp [junc,mid,side,width] at *; omega⟩)

theorem siteAt_to {b x y : Nat} (h : junc b x y) : siteAt (siteTo h) = (x,y) := by
  apply Prod.ext <;> simp only [siteTo,siteAt] <;> dsimp [junc,mid,side] at * <;> omega
theorem siteAt_mem {b : Nat} (u : Site b) : junc b (siteAt u).1 (siteAt u).2 := by
  have l:=u.1.isLt; have r:=u.2.isLt
  dsimp [siteAt,junc,mid,side,width] at *; omega
theorem siteTo_at {b : Nat} (u : Site b) :
    siteTo (siteAt_mem u) = u := by
  rcases u with ⟨x,y⟩
  apply Prod.ext <;> apply Fin.ext <;> dsimp [siteAt,siteTo] <;> omega

theorem down_closed {b : Nat} (s : Choice b) {x y u v : Nat}
    (l : junc b x y) (r : junc b u v) (hx : x≤u) (hy : y≤v) (yes : s.cell u v=true) :
      s.cell x y=true := by
  have decX (k : Nat) (kx : x≤k) (ku : k≤u) : s.cell k v=true → s.cell x v=true := by
    induction k,kx using Nat.le_induction with
    | base => exact id
    | succ k hk ih =>
      intro t
      apply ih (by omega)
      apply s.left _ t
      dsimp [junc,mid] at *; omega
  have decY (k : Nat) (ky : y≤k) (kv : k≤v) : s.cell x k=true → s.cell x y=true := by
    induction k,ky using Nat.le_induction with
    | base => exact id
    | succ k hk ih =>
      intro t
      apply ih (by omega)
      apply s.down _ t
      dsimp [junc,mid] at *; omega
  exact decY v hy le_rfl (decX u hx le_rfl yes)

def idealOf {b : Nat} (s : Choice b) : Finset (Site b) :=
  Finset.univ.filter (fun u => s.cell (siteAt u).1 (siteAt u).2)
def isIdeal {b : Nat} (I : Finset (Site b)) :=
  ∀ u v : Site b, u≤v → v∈I → u∈I

theorem ideal_closed {b : Nat} (s : Choice b) : isIdeal (idealOf s) := by
  intro u v uv hv
  simp only [idealOf,Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact down_closed s (siteAt_mem u) (siteAt_mem v) (Nat.add_le_add_left uv.1 _)
    (Nat.add_le_add_left uv.2 _) hv

noncomputable def ofIdeal {b : Nat} (I : Finset (Site b)) (low : isIdeal I) : Choice b := by
  classical
  let p x y := if h : junc b x y then decide (siteTo h ∈ I) else false
  have spec {x y} : p x y=true ↔ ∃ h : junc b x y, siteTo h ∈ I := by
    dsimp [p]; split <;> simp_all
  refine ⟨p,fun h => (spec.mp h).choose,?_,?_⟩
  · intro x y h ht
    obtain ⟨h',m⟩ := spec.mp ht
    apply spec.mpr
    exact ⟨h,low (siteTo h) (siteTo h') (by
      constructor <;> apply Fin.mk_le_mk.mpr <;> omega) m⟩
  · intro x y h ht
    obtain ⟨h',m⟩ := spec.mp ht
    apply spec.mpr
    exact ⟨h,low (siteTo h) (siteTo h') (by
      constructor <;> apply Fin.mk_le_mk.mpr <;> omega) m⟩

theorem reads_ideal {b : Nat} (I : Finset (Site b)) (low : isIdeal I) (u : Site b) :
    (ofIdeal I low).cell (siteAt u).1 (siteAt u).2 = true ↔ u∈I := by
  classical
  simp [ofIdeal,siteAt_mem u, siteTo_at]

end Mesh

namespace Mesh
abbrev Probe := List (Fin 3) → Point
abbrev Bank := List (Fin 3) → List Point
abbrev History (depth : Nat) := Fin depth → Fin 3

def probes {depth : Nat} (P : Probe) (y : History depth) : List Point :=
  List.ofFn fun i : Fin depth => P ((List.ofFn y).take i.val)
def path {depth : Nat} (P : Probe) (f : Shade) (y : History depth) : Prop := ∀ i : Fin depth,
  let u := P ((List.ofFn y).take i.val)
  y i = f u.1 u.2
def spent (b : Nat) (f : Shade) : Nat :=
  (if f (side b) (side b)=base b (side b) (side b) then 0 else 1) +
  (if f (side b+b) (side b+b)=full b (side b+b) (side b+b) then 0 else 1)
def legal {depth : Nat} (b t z : Nat) (B : Bank) (f : Shade) (y : History depth) (ans : List (Option (Fin 3))) :=
  let word := (B (List.ofFn y)).map fun u => f u.1 u.2
  ans.length=word.length ∧ (ans.filter (fun v => decide (v=none))).length≤z ∧
    spent b f + ((ans.zip word).filter (fun v => decide (v.1≠none ∧ v.1≠some v.2))).length≤t

def profileOK (b depth : Nat) (P : Probe) (B : Bank) := ∀ y : History depth,
  (probes P y).Nodup ∧ (∀ u ∈ probes P y, u ∈ toJunction b) ∧ ∀ u ∈ B (List.ofFn y), u ∈ toJunction b

def legalProbe (b depth : Nat) (P : Probe) := ∀ y : History depth,
  (probes P y).Nodup ∧ ∀ u ∈ probes P y, u ∈ toJunction b

def works (b depth : Nat) (P : Probe) (t z q : Nat) (allowed : Shade → Prop) := ∃ (B : Bank),
  profileOK b depth P B ∧
  (∀ f : Shade, allowed f → ∀ y : History depth, path P f y → depth+(B (List.ofFn y)).length≤q) ∧
  ∀ (f g : Shade) (y : History depth) (ans : List (Option (Fin 3))), allowed f → allowed g →
    path P f y → path P g y → legal b t z B f y ans → legal b t z B g y ans → agree (toView b) f g

theorem junction_sub {b : Nat} : toJunction b ⊆ toView b := Finset.filter_subset _ _
theorem agree_sym {b : Nat} {f g : Shade} (h : agree (toView b) f g) : agree (toView b) g f :=
  fun p hp => (h p hp).symm
theorem agree_chain {b : Nat} {f g h : Shade}
    (l : agree (toView b) f g) (r : agree (toView b) g h) : agree (toView b) f h :=
  fun p hp => (l p hp).trans (r p hp)

theorem near_corner (b : Nat) : junc b (side b) (side b) := by dsimp [junc,mid]; omega
theorem far_corner (b : Nat) : junc b (side b+b) (side b+b) := by dsimp [junc,mid]; omega

theorem same_spent {b : Nat} {f g : Shade} (h : agree (toView b) f g) : spent b f=spent b g := by
  have e1 := h (side b,side b) (junction_sub (memJunction.mpr (near_corner b)))
  have e2 := h (side b+b,side b+b) (junction_sub (memJunction.mpr (far_corner b)))
  dsimp only at e1 e2
  unfold spent
  rw [e1,e2]

theorem same_path {b depth : Nat} {P : Probe} {B : Bank} (ok : profileOK b depth P B)
    {f g : Shade} (eq : agree (toView b) f g) {y : History depth} :
    path P f y → path P g y := by
  intro v i
  let u := P ((List.ofFn y).take i.val)
  have mem : u ∈ probes P y := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact (v i).trans (eq u (junction_sub ((ok y).2.1 u mem)))

theorem same_legal {b depth t z : Nat} {P : Probe} {B : Bank} (ok : profileOK b depth P B)
    {f g : Shade} (eq : agree (toView b) f g) {y : History depth} {ans : List (Option (Fin 3))} :
    legal b t z B f y ans → legal b t z B g y ans := by
  have words : (B (List.ofFn y)).map (fun u => f u.1 u.2) =
      (B (List.ofFn y)).map (fun u => g u.1 u.2) :=
    List.map_congr_left fun u hu => eq u (junction_sub ((ok y).2.2 u hu))
  unfold legal; rw [same_spent eq,words]; exact id

theorem works_map {b depth t z q : Nat} {P : Probe} {C D : Shade → Prop}
    (lift : ∀ f, C f → ∃ g, D g ∧ agree (toView b) f g) :
    works b depth P t z q D → works b depth P t z q C := by
  rintro ⟨B,ok,bound,sep⟩
  refine ⟨B,ok,?_,?_⟩
  · intro f hf y p
    obtain ⟨g,hg,eq⟩ := lift f hf
    exact bound g hg y (same_path ok eq p)
  · intro f g y ans hf hg pf pg lf lg
    obtain ⟨u,hu,e1⟩ := lift f hf
    obtain ⟨v,hv,e2⟩ := lift g hg
    exact agree_chain e1 (agree_chain (sep u v y ans hu hv (same_path ok e1 pf) (same_path ok e2 pg)
      (same_legal ok e1 lf) (same_legal ok e2 lg)) (agree_sym e2))

def idealsDrawn (b : Nat) (f : Shade) := ∃ I : Finset (Site b), ∃ low : isIdeal I, f=draw b (ofIdeal I low).cell

theorem ideal_inverse {b : Nat} (s : Choice b) :
    (ofIdeal (idealOf s) (ideal_closed s)).cell=s.cell := by
  funext x y
  by_cases h : junc b x y
  · let u := siteTo h
    have atU : siteAt u=(x,y) := siteAt_to h
    have rule := reads_ideal (idealOf s) (ideal_closed s) u
    have mem : u ∈ idealOf s ↔ s.cell x y=true := by simp [idealOf,atU]
    rw [atU] at rule
    exact Bool.eq_iff_iff.mpr (rule.trans mem)
  · have neg (c : Choice b) : c.cell x y=false := by
      cases e : c.cell x y <;> simp_all [c.inside]
    rw [neg,neg]

theorem physical_game_iff (b depth : Nat) (P : Probe) (t z q : Nat) :
    works b depth P t z q (fits b) ↔ works b depth P t z q (idealsDrawn b) := by
  constructor
  · apply works_map
    rintro f ⟨I,low,rfl⟩
    exact ⟨_,fits_draw _,fun _ _ => rfl⟩
  · apply works_map
    intro f fit
    let s := recovered fit.1 fit.2
    refine ⟨draw b s.cell,⟨idealOf s,ideal_closed s,by rw [ideal_inverse]⟩,fits_recovered fit⟩

theorem ideal_spent {b : Nat} (s : Choice b) :
    spent b (draw b s.cell) =
      (if s.cell (side b) (side b) then 1 else 0) +
      (if s.cell (side b+b) (side b+b) then 0 else 1) := by
  unfold spent
  have a := piece_mid (near_corner b)
  have z := piece_mid (far_corner b)
  have yes : (loaded b).cell (side b+b) (side b+b)=true := decide_eq_true (show mid b _ ∧ mid b _ from far_corner b)
  simp only [draw,base,full,zeroCell,Bool.false_eq_true,ite_false,yes,ite_true,a,z,Nat.add_zero]
  cases s.cell (side b) (side b) <;> cases s.cell (side b+b) (side b+b) <;>
    simp [paint,Fin.ext_iff] <;> (try split_ifs) <;> omega

end Mesh

namespace Mesh
def step (u v : Fin 3) : Int := if (u.val+1) % 3 = v.val then 1 else -1
def coil (f : Shade) (x y : Nat) : Int :=
  ∑ i ∈ Finset.range 3, (step (f (x+i) y) (f (x+i+1) y) +
    step (f (x+3) (y+i)) (f (x+3) (y+i+1)) -
    step (f (x+i) (y+3)) (f (x+i+1) (y+3)) - step (f x (y+i)) (f x (y+i+1)))
theorem oppStep : ∀ v w : Fin 3, v ≠ w → step v w = -step w v := by decide
theorem rim_mesh {b x y : Nat} (hx : x≤edge b) (hy : y≤edge b)
    (rim : (border b x ∨ mid b x) ∨ (border b y ∨ mid b y)) : mesh b x y :=
  ⟨hx,hy,rim.elim (fun e => Or.inl ((bands hx).mpr e)) (fun e => Or.inr ((bands hy).mpr e))⟩
theorem rimAgree {b : Nat} {f : Shade} (fix : fixedOut b f) {x y : Nat}
    (hx : x≤edge b) (hy : y≤edge b) (rim : (border b x ∨ mid b x) ∨ (border b y ∨ mid b y))
    (n : ¬junc b x y) : f x y = base b x y := fix x y (rim_mesh hx hy rim) n

set_option maxHeartbeats 1600000 in
theorem coil00 {b : Nat} (hb : 0 < b) {f : Shade} (goodf : good b f) (fix : fixedOut b f) :
    coil f b b = coil (base b) b b := by
  have e00 : f (b) (b) = base b (b) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e10 : f (b+1) (b) = base b (b+1) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e20 : f (b+2) (b) = base b (b+2) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e30 : f (b+3) (b) = base b (b+3) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e31 : f (b+3) (b+1) = base b (b+3) (b+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e32 : f (b+3) (b+2) = base b (b+3) (b+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e23 : f (b+2) (b+3) = base b (b+2) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e13 : f (b+1) (b+3) = base b (b+1) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e03 : f (b) (b+3) = base b (b) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e02 : f (b) (b+2) = base b (b) (b+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e01 : f (b) (b+1) = base b (b) (b+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have n0 : base b (b+2) (b+3) = paint (((b+3)+(b+3))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have n1 : base b (b+3) (b+2) = paint (((b+3)+(b+3))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have hc : junc b (b+3) (b+3) := by dsimp [junc,mid,side]; omega
  have bc : base b (b+3) (b+3) = paint ((b+3)+(b+3)) := by simp [base,draw,zeroCell,piece_mid hc]
  have df : f (b+3) (b+3) ≠ paint (((b+3)+(b+3))+1) := by
    rcases two_colors goodf fix hc with e|e <;> rw [e,paint_ne] <;> omega
  have db : paint ((b+3)+(b+3)) ≠ paint (((b+3)+(b+3))+1) := by rw [paint_ne]; omega
  have af := oppStep _ _ df
  have ab := oppStep _ _ db
  simp only [coil,Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Int.zero_add]
  simp only [Nat.add_assoc,Nat.reduceAdd] at e00 e10 e20 e30 e31 e32 e23 e13 e03 e02 e01 n0 n1 bc af ab ⊢
  simp only [e00, e10, e20, e30, e31, e32, e23, e13, e03, e02, e01,n0,n1,bc]
  omega

set_option maxHeartbeats 1600000 in
theorem coil01 {b : Nat} (hb : 0 < b) {f : Shade} (goodf : good b f) (fix : fixedOut b f) :
    coil f b (side b+b) = coil (base b) b (side b+b) := by
  have e00 : f (b) ((side b+b)) = base b (b) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e10 : f (b+1) ((side b+b)) = base b (b+1) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e20 : f (b+2) ((side b+b)) = base b (b+2) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e31 : f (b+3) ((side b+b)+1) = base b (b+3) ((side b+b)+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e32 : f (b+3) ((side b+b)+2) = base b (b+3) ((side b+b)+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e33 : f (b+3) ((side b+b)+3) = base b (b+3) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e23 : f (b+2) ((side b+b)+3) = base b (b+2) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e13 : f (b+1) ((side b+b)+3) = base b (b+1) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e03 : f (b) ((side b+b)+3) = base b (b) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e02 : f (b) ((side b+b)+2) = base b (b) ((side b+b)+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e01 : f (b) ((side b+b)+1) = base b (b) ((side b+b)+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have n0 : base b (b+2) ((side b+b)) = paint (((b+3)+((side b+b)))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have n1 : base b (b+3) ((side b+b)+1) = paint (((b+3)+((side b+b)))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have hc : junc b (b+3) ((side b+b)) := by dsimp [junc,mid,side]; omega
  have bc : base b (b+3) ((side b+b)) = paint ((b+3)+((side b+b))) := by simp [base,draw,zeroCell,piece_mid hc]
  have df : f (b+3) ((side b+b)) ≠ paint (((b+3)+((side b+b)))+1) := by
    rcases two_colors goodf fix hc with e|e <;> rw [e,paint_ne] <;> omega
  have db : paint ((b+3)+((side b+b))) ≠ paint (((b+3)+((side b+b)))+1) := by rw [paint_ne]; omega
  have af := oppStep _ _ df
  have ab := oppStep _ _ db
  simp only [coil,Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Int.zero_add]
  simp only [Nat.add_assoc,Nat.reduceAdd] at e00 e10 e20 e31 e32 e33 e23 e13 e03 e02 e01 n0 n1 bc af ab ⊢
  simp only [e00, e10, e20, e31, e32, e33, e23, e13, e03, e02, e01,n0,n1,bc]
  omega

set_option maxHeartbeats 1600000 in
theorem coil10 {b : Nat} (hb : 0 < b) {f : Shade} (goodf : good b f) (fix : fixedOut b f) :
    coil f (side b+b) b = coil (base b) (side b+b) b := by
  have e00 : f ((side b+b)) (b) = base b ((side b+b)) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e10 : f ((side b+b)+1) (b) = base b ((side b+b)+1) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e20 : f ((side b+b)+2) (b) = base b ((side b+b)+2) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e30 : f ((side b+b)+3) (b) = base b ((side b+b)+3) (b) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e31 : f ((side b+b)+3) (b+1) = base b ((side b+b)+3) (b+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e32 : f ((side b+b)+3) (b+2) = base b ((side b+b)+3) (b+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e33 : f ((side b+b)+3) (b+3) = base b ((side b+b)+3) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e23 : f ((side b+b)+2) (b+3) = base b ((side b+b)+2) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e13 : f ((side b+b)+1) (b+3) = base b ((side b+b)+1) (b+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e02 : f ((side b+b)) (b+2) = base b ((side b+b)) (b+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e01 : f ((side b+b)) (b+1) = base b ((side b+b)) (b+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have n0 : base b ((side b+b)+1) (b+3) = paint ((((side b+b))+(b+3))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have n1 : base b ((side b+b)) (b+2) = paint ((((side b+b))+(b+3))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have hc : junc b ((side b+b)) (b+3) := by dsimp [junc,mid,side]; omega
  have bc : base b ((side b+b)) (b+3) = paint (((side b+b))+(b+3)) := by simp [base,draw,zeroCell,piece_mid hc]
  have df : f ((side b+b)) (b+3) ≠ paint ((((side b+b))+(b+3))+1) := by
    rcases two_colors goodf fix hc with e|e <;> rw [e,paint_ne] <;> omega
  have db : paint (((side b+b))+(b+3)) ≠ paint ((((side b+b))+(b+3))+1) := by rw [paint_ne]; omega
  have af := oppStep _ _ df
  have ab := oppStep _ _ db
  simp only [coil,Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Int.zero_add]
  simp only [Nat.add_assoc,Nat.reduceAdd] at e00 e10 e20 e30 e31 e32 e33 e23 e13 e02 e01 n0 n1 bc af ab ⊢
  simp only [e00, e10, e20, e30, e31, e32, e33, e23, e13, e02, e01,n0,n1,bc]
  omega

set_option maxHeartbeats 1600000 in
theorem coil11 {b : Nat} (hb : 0 < b) {f : Shade} (goodf : good b f) (fix : fixedOut b f) :
    coil f (side b+b) (side b+b) = coil (base b) (side b+b) (side b+b) := by
  have e10 : f ((side b+b)+1) ((side b+b)) = base b ((side b+b)+1) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e20 : f ((side b+b)+2) ((side b+b)) = base b ((side b+b)+2) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e30 : f ((side b+b)+3) ((side b+b)) = base b ((side b+b)+3) ((side b+b)) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e31 : f ((side b+b)+3) ((side b+b)+1) = base b ((side b+b)+3) ((side b+b)+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e32 : f ((side b+b)+3) ((side b+b)+2) = base b ((side b+b)+3) ((side b+b)+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e33 : f ((side b+b)+3) ((side b+b)+3) = base b ((side b+b)+3) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e23 : f ((side b+b)+2) ((side b+b)+3) = base b ((side b+b)+2) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e13 : f ((side b+b)+1) ((side b+b)+3) = base b ((side b+b)+1) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e03 : f ((side b+b)) ((side b+b)+3) = base b ((side b+b)) ((side b+b)+3) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e02 : f ((side b+b)) ((side b+b)+2) = base b ((side b+b)) ((side b+b)+2) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have e01 : f ((side b+b)) ((side b+b)+1) = base b ((side b+b)) ((side b+b)+1) := by
    apply rimAgree fix <;> dsimp [edge,mid,border,side,junc] <;> omega
  have n0 : base b ((side b+b)+1) ((side b+b)) = paint ((((side b+b))+((side b+b)))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have n1 : base b ((side b+b)) ((side b+b)+1) = paint ((((side b+b))+((side b+b)))+1) := by
    unfold base draw zeroCell; apply Fin.ext; dsimp [paint,piece]
    split_ifs <;> dsimp [mid,gap,side] at * <;> omega
  have hc : junc b ((side b+b)) ((side b+b)) := by dsimp [junc,mid,side]; omega
  have bc : base b ((side b+b)) ((side b+b)) = paint (((side b+b))+((side b+b))) := by simp [base,draw,zeroCell,piece_mid hc]
  have df : f ((side b+b)) ((side b+b)) ≠ paint ((((side b+b))+((side b+b)))+1) := by
    rcases two_colors goodf fix hc with e|e <;> rw [e,paint_ne] <;> omega
  have db : paint (((side b+b))+((side b+b))) ≠ paint ((((side b+b))+((side b+b)))+1) := by rw [paint_ne]; omega
  have af := oppStep _ _ df
  have ab := oppStep _ _ db
  simp only [coil,Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Int.zero_add]
  simp only [Nat.add_assoc,Nat.reduceAdd] at e10 e20 e30 e31 e32 e33 e23 e13 e03 e02 e01 n0 n1 bc af ab ⊢
  simp only [e10, e20, e30, e31, e32, e33, e23, e13, e03, e02, e01,n0,n1,bc]
  omega

theorem coils_fixed {b : Nat} (hb : 0 < b) {f : Shade} (hf : good b f) (fix : fixedOut b f)
    (a : Fin 2 × Fin 2) : coil f (a.1.val*side b+b) (a.2.val*side b+b) =
      coil (base b) (a.1.val*side b+b) (a.2.val*side b+b) := by
  rcases a with ⟨i,j⟩
  have ix : i.val=0 ∨ i.val=1 := by omega
  have jy : j.val=0 ∨ j.val=1 := by omega
  rcases ix with ix|ix <;> rcases jy with jy|jy <;> simp only [ix,jy,Nat.zero_mul,Nat.one_mul,Nat.zero_add]
  · exact coil00 hb hf fix
  · exact coil01 hb hf fix
  · exact coil10 hb hf fix
  · exact coil11 hb hf fix
end Mesh

namespace Mesh

noncomputable def Summary (h : Nat) (works : Probe → Nat → Nat → Nat → Prop) : Prop := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact
    let Best := fun (P : Probe) (t z : Nat) =>
      ∃ q : Nat, works P t z q ∧ ∀ (T : Probe) (q' : Nat), works T t z q' → q ≤ q'
    ∃ C : Nat, (∃ P : Probe, works P 2 1 (h+C)) ∧
      (∀ (P : Probe) (q : Nat), works P 2 1 q → h+C ≤ q) ∧
      ∀ t z : Nat, 2 ≤ t →
        let r := 2*t+z-3
        (∀ q : Nat, ((∃ P : Probe, works P t z q) ↔ h+r*(C/2)+C % 2 ≤ q)) ∧
        (∀ P : Probe, (Best P t z ↔
          works P 2 1 (h+C+(if r=1 then C % 2 else 0)))) 

def tableBound (b : Nat) := ∀ h : Nat, 1 ≤ h → h ≤ (b+1)^2 →
  Summary h (fun P t z q => works b h P t z q (idealsDrawn b))

theorem summary_of {h : Nat} {A B : Probe → Nat → Nat → Nat → Prop} (s : Summary h B)
    (e : ∀ P t z q, A P t z q ↔ B P t z q) : Summary h A := by
  have eq : A=B := funext fun P => funext fun t => funext fun z => funext fun q => propext (e P t z q)
  rw [eq]
  exact s

theorem ok_on_view {b : Nat} {f : Shade} :
    (∀ v ∈ toView b, (((v.1+1,v.2)∈toView b → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
      ((v.1,v.2+1)∈toView b → f v.1 v.2 ≠ f v.1 (v.2+1)))) ↔ good b f := by
  constructor
  · intro a x y h
    obtain ⟨l,r⟩ := a (x,y) (memView.mpr h)
    exact ⟨fun p => l (memView.mpr p),fun p => r (memView.mpr p)⟩
  · intro a v m
    obtain ⟨l,r⟩ := a _ _ (memView.mp m)
    exact ⟨fun p => l (memView.mp p),fun p => r (memView.mp p)⟩

noncomputable def physicalBlock (b : Nat) : Prop := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact
    let s : Nat := 2
    let p := b+3
    let D := s*p+b
    let F := Fin s × Fin s
    let Coloring := Nat → Nat → Fin 3
    let band := fun (x : Nat) => x % p ≤ b
    let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
    let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
      (fun v => band v.1 ∨ band v.2)
    let affine := fun (x y : Nat) => (x+y) % 3
    let proper := fun (f : Coloring) => ∀ v ∈ V,
      ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
      ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
    let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
    let dx := fun (f : Coloring) x y => step (f x y) (f (x+1) y)
    let dy := fun (f : Coloring) x y => step (f x y) (f x (y+1))
    let wind := fun (f : Coloring) (a : F) =>
      let x := a.1.val*p+b
      let y := a.2.val*p+b
      (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
        dx f (x+i) (y+3) - dy f x (y+i))) / 6
    let agree := fun (U : Finset (Nat × Nat)) (f g : Coloring) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
    let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
    let n := b+1
    let X := Nat × Nat
    ∃ a full : Coloring, proper a ∧
      (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
        (a v.1 v.2).val = affine v.1 v.2) ∧
      (let fits := fun (f : Coloring) => proper f ∧ agree (V \ J) f a
       fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
       (∀ f : Coloring, fits f → wind f = wind a) ∧
       ∀ h : Nat, 1 ≤ h → h ≤ n^2 →
         let spent := fun (f : Coloring) =>
           (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
         let works := fun (P : List (Fin 3) → X) (t z q : Nat) =>
           ∃ B : List (Fin 3) → List X,
             let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
             let path := fun (f : Coloring) (y : Fin h → Fin 3) => ∀ i : Fin h,
               let u := P ((List.ofFn y).take i.val)
               y i = f u.1 u.2
             let legal := fun (f : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
               let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
               ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
                 spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
             (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
             (∀ f : Coloring, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
             ∀ (f g : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
               fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
         let Best := fun (P : List (Fin 3) → X) (t z : Nat) =>
           ∃ q : Nat, works P t z q ∧ ∀ (T : List (Fin 3) → X) (q' : Nat), works T t z q' → q ≤ q'
         ∃ C : Nat, (∃ P : List (Fin 3) → X, works P 2 1 (h+C)) ∧
           (∀ (P : List (Fin 3) → X) (q : Nat), works P 2 1 q → h+C ≤ q) ∧
           ∀ t z : Nat, 2 ≤ t →
             let r := 2*t+z-3
             (∀ q : Nat, ((∃ P : List (Fin 3) → X, works P t z q) ↔ h+r*(C/2)+C % 2 ≤ q)) ∧
             (∀ P : List (Fin 3) → X, (Best P t z ↔
               works P 2 1 (h+C+(if r=1 then C % 2 else 0)))) )

noncomputable def srcView (b : Nat) : Finset Point := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact ((Finset.range (edge b+1)) ×ˢ (Finset.range (edge b+1))).filter (fun v => v.1 % side b ≤ b ∨ v.2 % side b ≤ b)
noncomputable def srcJ (b : Nat) : Finset Point := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (toView b).filter (fun v => v.1 % side b ≤ b ∧ v.2 % side b ≤ b ∧ ¬(v.1≤b ∨ 2*side b≤v.1) ∧ ¬(v.2≤b ∨ 2*side b≤v.2))
noncomputable def srcDiff (b : Nat) : Finset Point := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact toView b \ toJunction b
theorem dEq (b : Nat) : srcDiff b = toView b \ toJunction b := by unfold srcDiff; congr!
theorem srcVeq (b : Nat) : srcView b = toView b := by unfold srcView toView; congr!
theorem srcJeq (b : Nat) : srcJ b = toJunction b := by unfold srcJ toJunction; congr!

noncomputable def literalWorks (b h : Nat) (P : Probe) (t z q : Nat) : Prop := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact
    let s : Nat := 2
    let p := b+3
    let D := s*p+b
    let Coloring := Nat → Nat → Fin 3
    let band := fun (x : Nat) => x % p ≤ b
    let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
    let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
      (fun v => band v.1 ∨ band v.2)
    let proper := fun (f : Coloring) => ∀ v ∈ V,
      ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
      ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
    let agree := fun (U : Finset (Nat × Nat)) (f g : Coloring) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
    let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
    let X := Nat × Nat
    let a := base b
    let full := Mesh.full b
    let fits := fun (f : Coloring) => proper f ∧ agree (V \ J) f a
    let spent := fun (f : Coloring) =>
           (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
    let works := fun (P : List (Fin 3) → X) (t z q : Nat) =>
           ∃ B : List (Fin 3) → List X,
             let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
             let path := fun (f : Coloring) (y : Fin h → Fin 3) => ∀ i : Fin h,
               let u := P ((List.ofFn y).take i.val)
               y i = f u.1 u.2
             let legal := fun (f : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
               let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
               ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
                 spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
             (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
             (∀ f : Coloring, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
             ∀ (f g : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
               fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
    works P t z q

theorem literal_works_iff (b h : Nat) (P : Probe) (t z q : Nat) :
    literalWorks b h P t z q ↔ works b h P t z q (idealsDrawn b) := by
  unfold literalWorks
  dsimp only
  have vnorm := srcVeq b; unfold srcView at vnorm
  have jnorm := srcJeq b; unfold srcJ at jnorm
  have dnorm := dEq b; unfold srcDiff at dnorm
  simp only [vnorm,jnorm,dnorm]
  have core := physical_game_iff b h P t z q
  convert core using 1
  simp only [works,fits,legal,path,probes,profileOK,spent,← ok_on_view,← fixed_fin,side,agree]
  congr!

theorem physical_of_table {b : Nat} (hb : 0<b) (table : tableBound b) :
    physicalBlock b := by
  classical
  unfold physicalBlock
  dsimp only
  have vnorm := srcVeq b; unfold srcView at vnorm
  have jnorm := srcJeq b; unfold srcJ at jnorm
  have dnorm := dEq b; unfold srcDiff at dnorm
  refine ⟨base b,full b,?_,?_,?_,?_,?_,?_⟩
  · simp only [vnorm,jnorm,dnorm]
    change (∀ v ∈ toView b, _) 
    exact ok_on_view.mpr (good_draw (vacant b))
  · simp only [vnorm,jnorm,dnorm]
    intro v hv family
    exact base_affine (memView.mp hv) family
  · simp only [vnorm,jnorm,dnorm]
    constructor
    · exact ok_on_view.mpr (good_draw (loaded b))
    · exact fixed_fin.mpr (draw_fixed (loaded b))
  · simp only [vnorm,jnorm,dnorm]
    intro v hv
    exact loaded_diff (memJunction.mp hv)
  · simp only [vnorm,jnorm,dnorm]
    intro f hf
    have f1 := ok_on_view.mp hf.1
    have f2 := fixed_fin.mp hf.2
    funext a
    have e := congrArg (fun d : Int => d/6) (coils_fixed hb f1 f2 a)
    convert e using 1 <;> dsimp only [coil,step,side] <;> congr!
  · intro h hh cap
    change Summary h (literalWorks b h)
    exact summary_of (table h hh cap) (literal_works_iff b h)

end Mesh

namespace Mesh

def small (b : Nat) : Site b := (0,0)
def large (b : Nat) : Site b := (Fin.last b,Fin.last b)
def bAt {b : Nat} (u : Site b) := base b (siteAt u).1 (siteAt u).2
def fAt {b : Nat} (u : Site b) := full b (siteAt u).1 (siteAt u).2
theorem sepAt {b : Nat} (u : Site b) : bAt u ≠ fAt u := loaded_diff (siteAt_mem u)
theorem smallest {b : Nat} (u : Site b) : small b ≤ u := ⟨Nat.zero_le _,Nat.zero_le _⟩
theorem largest {b : Nat} (u : Site b) : u ≤ large b := ⟨Fin.le_last _,Fin.le_last _⟩

def pointSite (b : Nat) (u : Point) := if h : mid b u.1 ∧ mid b u.2 then siteTo h else small b
theorem pointRight {b : Nat} {u : Point} (m : u∈toJunction b) : siteAt (pointSite b u) = u := by
  unfold pointSite; rw [dite_eq_left (show mid b u.1 ∧ mid b u.2 from memJunction.mp m)]; exact siteAt_to _
theorem pointLeft {b : Nat} (u : Site b) : pointSite b (siteAt u)=u := by
  unfold pointSite; rw [dite_eq_left (show mid b _ ∧ mid b _ from siteAt_mem u)]; exact siteTo_at _
theorem at_inj (b : Nat) : Function.Injective (siteAt (b:=b)) :=
  Function.LeftInverse.injective (pointLeft (b:=b))

noncomputable abbrev drawn {b : Nat} (I : Finset (Site b)) (h : Leaf.ideal I) := draw b (ofIdeal I (fun _ _ => @h _ _)).cell

theorem draw_read {b : Nat} (I : Finset (Site b)) (h : Leaf.ideal I) (u : Site b) :
    drawn I h (siteAt u).1 (siteAt u).2 = Leaf.encode bAt fAt I u := by
  have bit := reads_ideal I (fun _ _ => @h _ _) u
  have sel : (loaded b).cell (siteAt u).1 (siteAt u).2 = true :=
    decide_eq_true (siteAt_mem u)
  by_cases m : u∈I
  · have v := bit.mpr m
    simp [drawn,Leaf.encode,fAt,full,draw,m,sel,v]
  · have v : (ofIdeal I (fun _ _ => @h _ _)).cell (siteAt u).1 (siteAt u).2 = false := by
      cases e : (ofIdeal I (fun _ _ => @h _ _)).cell (siteAt u).1 (siteAt u).2
      · rfl
      · exact (m (bit.mp e)).elim
    simp [drawn,Leaf.encode,bAt,base,draw,zeroCell,m,v]

theorem dollar {b : Nat} (I : Finset (Site b)) (h : Leaf.ideal I) :
    spent b (drawn I h) = Leaf.penalty (small b) (large b) I := by
  let s := ofIdeal I (fun _ _ => @h _ _)
  have l : s.cell (side b) (side b)=true ↔ small b∈I := by
    simpa [small,siteAt,s] using reads_ideal I (fun _ _ => @h _ _) (small b)
  have u : s.cell (side b+b) (side b+b)=true ↔ large b∈I := by
    simpa [large,siteAt,s] using reads_ideal I (fun _ _ => @h _ _) (large b)
  change spent b (draw b s.cell) = _
  rw [ideal_spent]
  simp only [Leaf.penalty,l,u]

def trace3 {depth : Nat} {X : Type*} (P : List (Fin 3) → X) (y : History depth) (i : Fin depth) :=
  P ((List.ofFn y).take i.val)
def fixedSiteGame (b depth : Nat) (P : List (Fin 3) → Site b) (t z q : Nat) := ∃ (B : History depth → List (Site b)),
  (∀ y : History depth, (List.ofFn (trace3 P y)).Nodup) ∧
  (∀ I : Finset (Site b), Leaf.ideal I → ∀ y : History depth,
    (∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) → depth+(B y).length≤q) ∧
  ∀ I J : Finset (Site b), Leaf.ideal I → Leaf.ideal J → ∀ y : History depth,
    (∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) →
    (∀ i, y i = Leaf.encode bAt fAt J (trace3 P y i)) → ∀ ans,
    terminalLegal t z (Leaf.penalty (small b) (large b) I) (B y) (Leaf.encode bAt fAt I) ans →
    terminalLegal t z (Leaf.penalty (small b) (large b) J) (B y) (Leaf.encode bAt fAt J) ans → I=J

def listHist {depth : Nat} {α : Type*} [Inhabited α] (ys : List α) (i : Fin depth) := ys.getD i.val default
theorem listHist_ofFn {depth : Nat} {α : Type*} [Inhabited α] (y : Fin depth → α) : listHist (List.ofFn y) = y := by
  funext i
  have bound : i.val < (List.ofFn y).length := by simp
  simp only [listHist,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some,List.getElem_ofFn]

theorem legal_map {depth b t z : Nat} {I : Finset (Site b)} {h : Leaf.ideal I} {B : Bank} {y : History depth}
    {sites : List (Site b)} (bank : B (List.ofFn y)=sites.map siteAt) (ans : List (Option (Fin 3))) :
    legal b t z B (drawn I h) y ans ↔
    terminalLegal t z (Leaf.penalty (small b) (large b) I) sites (Leaf.encode bAt fAt I) ans := by
  unfold legal terminalLegal
  rw [dollar,bank,List.map_map]
  simp [Function.comp_def,draw_read]

theorem drawn_agree {b : Nat} {I J : Finset (Site b)} {hi : Leaf.ideal I} {hj : Leaf.ideal J} :
    agree (toView b) (drawn I hi) (drawn J hj) ↔ I=J := by
  constructor
  · intro a; ext u
    have v := a (siteAt u) (junction_sub (memJunction.mpr (siteAt_mem u)))
    rw [draw_read,draw_read] at v
    by_contra hn; exact ((Leaf.encode_ne bAt fAt sepAt (I:=I) (J:=J) (x:=u)).mpr hn) v
  · rintro rfl; exact fun _ _ => rfl

def ternarySite (b : Nat) (P : Probe) (xs : List (Fin 3)) : Site b := pointSite b (P xs)

theorem ternaryAt {b depth : Nat} {P : Probe} (ok : legalProbe b depth P)
    (y : History depth) (i : Fin depth) : siteAt (trace3 (ternarySite b P) y i) = P ((List.ofFn y).take i.val) :=
  pointRight ((ok y).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem ternaryNodup {b depth : Nat} {P : Probe} (ok : legalProbe b depth P) :
    ∀ y : History depth,(List.ofFn (trace3 (ternarySite b P) y)).Nodup := by
  intro y
  have s : (List.ofFn (trace3 (ternarySite b P) y)).map siteAt = probes P y := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact ternaryAt ok y i
  exact List.Nodup.of_map siteAt (s ▸ (ok y).1)

theorem physical_site_fixed (b depth : Nat) (P : Probe) (t z q : Nat) :
    works b depth P t z q (idealsDrawn b) ↔
    legalProbe b depth P ∧ fixedSiteGame b depth (ternarySite b P) t z q := by
  constructor
  · rintro ⟨B,ok,bd,sp⟩
    have okP : legalProbe b depth P := fun y => ⟨(ok y).1,(ok y).2.1⟩
    let S := ternarySite b P
    let T (y : History depth) := (B (List.ofFn y)).map (pointSite b)
    have pEq (y : History depth) (i : Fin depth) : siteAt (trace3 S y i) = P ((List.ofFn y).take i.val) :=
      ternaryAt okP y i
    have bank (y : History depth) : B (List.ofFn y) = (T y).map siteAt := by
      dsimp [T]; rw [List.map_map]
      calc
        _ = (B (List.ofFn y)).map id := (List.map_id _).symm
        _ = _ := List.map_congr_left fun v hv => (pointRight ((ok y).2.2 v hv)).symm
    have paths (I : Finset (Site b)) (h : Leaf.ideal I) (y : History depth)
        (v : ∀ i, y i = Leaf.encode bAt fAt I (trace3 S y i)) : path P (drawn I h) y := by
      intro i; dsimp; rw [←pEq,draw_read]; exact v i
    refine ⟨okP,T,ternaryNodup okP,?_,?_⟩
    · intro I h y v
      have k := bd _ ⟨I,fun _ _ => @h _ _,rfl⟩ y (paths I h y v)
      simpa [T] using k
    · intro I J h l y vi vj ans ki kj
      apply drawn_agree.mp
      exact sp _ _ y ans ⟨I,fun _ _ => @h _ _,rfl⟩ ⟨J,fun _ _ => @l _ _,rfl⟩
        (paths I h y vi) (paths J l y vj) ((legal_map (bank y) ans).mpr ki) ((legal_map (bank y) ans).mpr kj)
  · rintro ⟨okP,T,_,bd,sp⟩
    let S := ternarySite b P
    let B (l : List (Fin 3)) := (T (listHist l)).map siteAt
    have bank (y : History depth) : B (List.ofFn y)=(T y).map siteAt := by simp only [B,listHist_ofFn]
    have paths (I : Finset (Site b)) (h : Leaf.ideal I) (y : History depth)
        (p : path P (drawn I h) y) : ∀ i, y i = Leaf.encode bAt fAt I (trace3 S y i) := by
      intro i
      rw [←draw_read I h]
      have atU := ternaryAt okP y i
      change siteAt (trace3 S y i) = _ at atU
      rw [atU]
      exact p i
    refine ⟨B,?_,?_,?_⟩
    · intro y
      refine ⟨(okP y).1,(okP y).2,?_⟩
      rw [bank]
      intro u hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
      exact memJunction.mpr (siteAt_mem v)
    · rintro f ⟨I,h,rfl⟩ y path
      have k := bd I (fun _ _ => h _ _) y (paths I (fun _ _ => h _ _) y path)
      rw [bank,List.length_map]; exact k
    · rintro f g y ans ⟨I,h,rfl⟩ ⟨J,l,rfl⟩ vi vj ki kj
      let hi : Leaf.ideal I := fun _ _ => h _ _
      let hj : Leaf.ideal J := fun _ _ => l _ _
      apply (drawn_agree (hi:=hi) (hj:=hj)).mpr
      exact sp I J hi hj y (paths I hi y vi) (paths J hj y vj) ans
        ((legal_map (I:=I) (h:=hi) (bank y) ans).mp ki) ((legal_map (I:=J) (h:=hj) (bank y) ans).mp kj)
end Mesh

namespace Mesh
def recode {A C : Type*} (next : List C → A → C) (xs : List A) : List C :=
  xs.foldl (fun ys x => ys ++ [next ys x]) []

def whole {depth : Nat} {A C : Type*} (next : List C → A → C) (y : Fin depth → A) (i : Fin depth) : C :=
  next (recode next ((List.ofFn y).take i.val)) (y i)

theorem take_recode {depth : Nat} {A C : Type*} (next : List C → A → C) (y : Fin depth → A) (i : Fin depth) :
    (List.ofFn (whole next y)).take i.val = recode next ((List.ofFn y).take i.val) := by
  have htake (k : Nat) (hk : k ≤ depth) :
      (List.ofFn (whole next y)).take k = recode next ((List.ofFn y).take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have k₀ : k < (List.ofFn (whole next y)).length := by simpa using hk
      have k₁ : k < (List.ofFn y).length := by simpa using hk
      rw [List.take_succ_eq_append_getElem k₀, List.take_succ_eq_append_getElem k₁,
        ih (Nat.le_of_lt (Nat.lt_of_succ_le hk))]
      simp only [List.getElem_ofFn,whole,recode,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact htake i.val i.isLt.le


def sitePaint {b : Nat} (P : List (Fin 3) → Site b) (xs : List (Fin 3)) (v : Bool) : Fin 3 :=
  if v then fAt (P xs) else bAt (P xs)

def boolSite (b : Nat) (P : List (Fin 3) → Site b) (xs : List Bool) : Site b :=
  P (recode (sitePaint P) xs)

private theorem paintQuery {b depth : Nat} (P : List (Fin 3) → Site b) (y : Fin depth → Bool)
    (i : Fin depth) : trace3 P (whole (sitePaint P) y) i=Leaf.query (boolSite b P) y i := by
  unfold trace3 Leaf.query boolSite; rw [take_recode]

theorem boolSite_nodup {b depth : Nat} (P : List (Fin 3) → Site b)
    (hP : ∀ y : History depth, (List.ofFn (trace3 P y)).Nodup) :
    ∀ y : Fin depth → Bool, (List.ofFn (Leaf.query (boolSite b P) y)).Nodup := by
  intro y
  rw [← show trace3 P (whole (sitePaint P) y) = Leaf.query (boolSite b P) y from funext (paintQuery P y)]
  exact hP _

private def siteRead {b depth : Nat} (P : List (Fin 3) → Site b) (y : History depth) (i : Fin depth) :=
  decide (y i = fAt (trace3 P y i))

private theorem readBit {b depth : Nat} (P : List (Fin 3) → Site b) (y : History depth)
    (I : Finset (Site b)) (valid : ∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) (i : Fin depth) :
    siteRead P y i = decide (trace3 P y i ∈ I) := by
  unfold siteRead
  rw [valid i]
  by_cases m : trace3 P y i ∈ I <;> simp [Leaf.encode,m,sepAt]

private theorem readPrefix {b depth : Nat} (P : List (Fin 3) → Site b) (y : History depth)
    (I : Finset (Site b)) (valid : ∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) (k : Nat) (cap : k ≤ depth) :
    recode (sitePaint P) ((List.ofFn (siteRead P y)).take k) = (List.ofFn y).take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h₁ : k < (List.ofFn (siteRead P y)).length := by simpa using cap
    have h₂ : k < (List.ofFn y).length := by simpa using cap
    let i : Fin depth := ⟨k,Nat.lt_of_succ_le cap⟩
    rw [List.take_succ_eq_append_getElem h₁,List.take_succ_eq_append_getElem h₂]
    simp only [recode,List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
    change recode (sitePaint P) ((List.ofFn (siteRead P y)).take k) ++
      [sitePaint P (recode (sitePaint P) ((List.ofFn (siteRead P y)).take k)) (siteRead P y i)] =
      (List.ofFn y).take k ++ [y i]
    rw [ih (Nat.le_of_succ_le cap),readBit P y I valid i]
    apply congrArg (fun v => (List.ofFn y).take k ++ [v])
    rw [valid i]
    change (if decide (trace3 P y i ∈ I) then fAt (trace3 P y i) else bAt (trace3 P y i)) = _
    by_cases m : trace3 P y i ∈ I <;> simp [Leaf.encode,m]

theorem site_fixed_iff (b depth : Nat) (P : List (Fin 3) → Site b) (t z q : Nat)
    (hP : ∀ y : History depth, (List.ofFn (trace3 P y)).Nodup) :
    fixedSiteGame b depth P t z q ↔
      Leaf.fixedRecover depth (small b) (large b) bAt fAt (boolSite b P) t z q := by
  constructor
  · rintro ⟨B,_,bd,sp⟩
    let S := boolSite b P
    let next := sitePaint P
    let T (y : Fin depth → Bool) := B (whole next y)
    have pe (I : Finset (Site b)) (y : Fin depth → Bool) (tr : Leaf.sameTrace (Leaf.yesSites S y) (Leaf.noSites S y) I) :
        ∀ i, whole next y i=Leaf.encode bAt fAt I (trace3 P (whole next y) i) := by
      have hr := (Leaf.siteTrace S y I).mp tr
      intro i
      rw [paintQuery P y i,whole,hr i]
      change (if decide (Leaf.query S y i ∈ I) then fAt (Leaf.query S y i) else bAt (Leaf.query S y i)) = Leaf.encode bAt fAt I (Leaf.query S y i)
      by_cases m : Leaf.query S y i∈I <;> simp [m,Leaf.encode]
    refine ⟨T,boolSite_nodup P hP,?_,?_⟩
    · intro I h y tr; exact bd I h (whole next y) (pe I y tr)
    · intro I J hI hJ y tI tJ ans aI aJ
      exact sp I J hI hJ (whole next y) (pe I y tI) (pe J y tJ) ans aI aJ
  · rintro ⟨T,_,bd,sp⟩
    have pe (I : Finset (Site b)) (y : History depth) (v : ∀ i, y i=Leaf.encode bAt fAt I (trace3 P y i)) :
        Leaf.sameTrace (Leaf.yesSites (boolSite b P) (siteRead P y))
          (Leaf.noSites (boolSite b P) (siteRead P y)) I := by
      apply (Leaf.siteTrace _ _ _).mpr
      intro i
      change siteRead P y i = decide (P (recode (sitePaint P) ((List.ofFn (siteRead P y)).take i.val)) ∈ I)
      rw [readPrefix P y I v i.val i.isLt.le]
      exact readBit P y I v i
    refine ⟨fun y => T (siteRead P y),hP,?_,?_⟩
    · intro I h y tr; exact bd I h _ (pe I y tr)
    · intro I J hI hJ y tI tJ ans aI aJ
      exact sp I J hI hJ _ (pe I y tI) (pe J y tJ) ans aI aJ

end Mesh

namespace Mesh

def decodeSite (b : Nat) (P : Probe) : List Bool → Site b := boolSite b (ternarySite b P)

theorem decodeNodup {b h : Nat} {P : Probe} (ok : legalProbe b h P) :
    ∀ y : Fin h → Bool, (List.ofFn (Leaf.query (decodeSite b P) y)).Nodup :=
  boolSite_nodup _ (ternaryNodup ok)

theorem meshFixed (b h : Nat) (P : Probe) (t z q : Nat) :
    works b h P t z q (idealsDrawn b) ↔ legalProbe b h P ∧
      Leaf.fixedRecover h (small b) (large b) bAt fAt (decodeSite b P) t z q := by
  rw [physical_site_fixed]
  constructor
  · rintro ⟨ok,game⟩
    exact ⟨ok,(site_fixed_iff b h (ternarySite b P) t z q (ternaryNodup ok)).mp game⟩
  · rintro ⟨ok,recovered⟩
    exact ⟨ok,(site_fixed_iff b h (ternarySite b P) t z q (ternaryNodup ok)).mpr recovered⟩
end Mesh

namespace Mesh

theorem legalProbeExists {b h : Nat} (cap : h ≤ (b+1)^2) : ∃ P, legalProbe b h P := by
  classical
  have room : h ≤ Fintype.card (Site b) := by simpa [Site,width,pow_two] using cap
  let atSite (i : Fin h) : Site b := (Fintype.equivFin (Site b)).symm (Fin.castLE room i)
  have inj : Function.Injective atSite := by
    intro i j eq
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card (Site b)) => x.val) ((Fintype.equivFin (Site b)).symm.injective eq))
  let P (w : List (Fin 3)) : Point :=
    if e : w.length < h then siteAt (atSite ⟨w.length,e⟩) else siteAt (small b)
  refine ⟨P,?_⟩
  intro y
  have e (i : Fin h) : P ((List.ofFn y).take i.val) = siteAt (atSite i) := by
    have len : ((List.ofFn y).take i.val).length = i.val := by
      simp [List.length_take]
    simp only [P, len, i.isLt, dite_true]
  have vals : probes P y = List.ofFn (fun i : Fin h => siteAt (atSite i)) := by
    unfold probes
    simp_rw [e]
  rw [vals]
  refine ⟨List.nodup_ofFn.mpr ((at_inj b).comp inj),?_⟩
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact memJunction.mpr (siteAt_mem _)

end Mesh

namespace Mesh

theorem tablePrice (b : Nat) : tableBound b := by
  intro h hh cap
  let run (P : Probe) (t z q : Nat) := works b h P t z q (idealsDrawn b)
  let live (P : Probe) (y : Fin h → Bool) := Leaf.compatible (decodeSite b P) y
  let widthAt (P : Probe) (y : Fin h → Bool) := (Leaf.uncertain (decodeSite b P) y).card
  let tipAt (P : Probe) (y : Fin h → Bool) := Leaf.tip (decodeSite b P) y
  have spec (P : Probe) (t z q : Nat) (ht : 2 ≤ t) : run P t z q ↔ legalProbe b h P ∧
      ∀ y, live P y → h+(2*t+z-3)*widthAt P y+tipAt P y ≤ q := by
    rw [show run P t z q = works b h P t z q (idealsDrawn b) from rfl, meshFixed,
      Leaf.fixedExact (small b) (large b) smallest largest bAt fAt sepAt t z q ht hh (decodeSite b P)]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,decodeNodup a.1,a.2⟩⟩
  obtain ⟨C,ex,mn,all⟩ := Code.minimax h run (legalProbe b h) live widthAt tipAt
    (legalProbeExists cap) (fun P _ => ⟨_,Leaf.compatibleFalse (decodeSite b P)⟩)
    (fun P y _ => Leaf.tipBound (decodeSite b P) y) spec
  refine ⟨C,ex,mn,?_⟩
  intro t z ht
  obtain ⟨threshold,best⟩ := all t z ht
  refine ⟨threshold,?_⟩
  intro P
  by_cases tie : 2*t+z-3=1 <;> simpa only [tie,ite_true,ite_false] using best P

end Mesh

end PEqualNP.Outside.L_lib_2719

theorem PEqualNP.Outside.L_lib_2719 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b : Nat, 0 < b →
  let s : Nat := 2
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let Coloring := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : Coloring) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : Coloring) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : Coloring) x y => step (f x y) (f x (y+1))
  let wind := fun (f : Coloring) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : Coloring) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let X := Nat × Nat
  ∃ a full : Coloring, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : Coloring) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : Coloring, fits f → wind f = wind a) ∧
     ∀ h : Nat, 1 ≤ h → h ≤ n^2 →
       let spent := fun (f : Coloring) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (P : List (Fin 3) → X) (t z q : Nat) =>
         ∃ B : List (Fin 3) → List X,
           let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
           let path := fun (f : Coloring) (y : Fin h → Fin 3) => ∀ i : Fin h,
             let u := P ((List.ofFn y).take i.val)
             y i = f u.1 u.2
           let legal := fun (f : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
             let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
             ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
               spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
           (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
           (∀ f : Coloring, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
           ∀ (f g : Coloring) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
             fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
       let Best := fun (P : List (Fin 3) → X) (t z : Nat) =>
         ∃ q : Nat, works P t z q ∧ ∀ (T : List (Fin 3) → X) (q' : Nat), works T t z q' → q ≤ q'
       ∃ C : Nat, (∃ P : List (Fin 3) → X, works P 2 1 (h+C)) ∧
         (∀ (P : List (Fin 3) → X) (q : Nat), works P 2 1 q → h+C ≤ q) ∧
         ∀ t z : Nat, 2 ≤ t →
           let r := 2*t+z-3
           (∀ q : Nat, ((∃ P : List (Fin 3) → X, works P t z q) ↔ h+r*(C/2)+C % 2 ≤ q)) ∧
           (∀ P : List (Fin 3) → X, (Best P t z ↔
             works P 2 1 (h+C+(if r=1 then C % 2 else 0)))) )) := by
  intro b hb
  exact PEqualNP.Outside.L_lib_2719.Mesh.physical_of_table hb (PEqualNP.Outside.L_lib_2719.Mesh.tablePrice b)
