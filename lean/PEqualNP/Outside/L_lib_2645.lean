import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2645_aux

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


noncomputable def physicalQ (b : ℕ) (q : ℕ → ℕ → ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s : Nat := 2
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let X := Nat × Nat
  ∃ a full : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     ∀ t z : Nat, 2 ≤ t →
       let h : Nat := 3
       let spent := fun (f : C) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (q : Nat) =>
         ∃ (P : List (Fin 3) → X) (B : List (Fin 3) → List X),
           let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
           let path := fun (f : C) (y : Fin h → Fin 3) => ∀ i : Fin h,
             let u := P ((List.ofFn y).take i.val)
             y i = f u.1 u.2
           let legal := fun (f : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
             let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
             ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
               spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
           (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
           (∀ f : C, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
           ∀ (f g : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
             fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
       ∀ price : Nat, works price ↔ q t z ≤ price)



namespace Mesh

theorem enoughRooms (b : ℕ) (hb : 0<b) : 3≤(b+1)^2 := by nlinarith [Nat.zero_le (b*b)]

noncomputable def gridPrice (b : ℕ) (hb : 0<b) : ℕ :=
  (tablePrice b 3 (by decide) (enoughRooms b hb)).choose

noncomputable def fixedBudget (b : ℕ) (hb : 0<b) (t z : ℕ) : ℕ :=
  3+(2*t+z-3)*(gridPrice b hb/2)+gridPrice b hb % 2

theorem fixedBudget_spec (b : ℕ) (hb : 0<b) (t z q : ℕ) (ht : 2≤t) :
    (∃ P, works b 3 P t z q (idealsDrawn b)) ↔ fixedBudget b hb t z≤q :=
  ((tablePrice b 3 (by decide) (enoughRooms b hb)).choose_spec.2.2 t z ht).1 q

theorem gridPrice_physical (b : ℕ) (hb : 0<b) : physicalQ b (fixedBudget b hb) := by
  classical
  unfold physicalQ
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
  · intro t z ht q
    apply Iff.trans _ (fixedBudget_spec b hb t z q ht)
    apply exists_congr
    intro P
    exact literal_works_iff b 3 P t z q

theorem implementSite {b t z q : ℕ} (site : List Bool → Site b)
    (game : Leaf.fixedRecover 3 (small b) (large b) bAt fAt site t z q) :
    ∃ P, works b 3 P t z q (idealsDrawn b) := by
  obtain ⟨T,nd,bd,sp⟩ := game
  let next (xs : List Bool) (v : Fin 3) := decide (v=fAt (site xs))
  let P (xs : List (Fin 3)) := site (recode next xs)
  let raw (xs : List (Fin 3)) := siteAt (P xs)
  have qe (y : History 3) (i : Fin 3) : Leaf.query site (whole next y) i=trace3 P y i := by
    unfold trace3 Leaf.query P; rw [take_recode]
  have pe (I : Finset (Site b)) (y : History 3) (v : ∀ i, y i=Leaf.encode bAt fAt I (trace3 P y i)) :
      Leaf.sameTrace (Leaf.yesSites site (whole next y)) (Leaf.noSites site (whole next y)) I := by
    apply (Leaf.siteTrace _ _ _).mpr
    intro i
    rw [qe,whole,v i]
    change decide (Leaf.encode bAt fAt I (trace3 P y i)=fAt (trace3 P y i)) = _
    by_cases m : trace3 P y i∈I <;> simp [m,Leaf.encode,sepAt]
  have uq (y : History 3) : (List.ofFn (trace3 P y)).Nodup := by
    rw [←show Leaf.query site (whole next y)=trace3 P y from funext (qe y)]
    exact nd _
  refine ⟨raw,(physical_site_fixed ..).mpr ⟨?_,?_⟩⟩
  · intro y
    have seq : probes raw y=(List.ofFn (trace3 P y)).map siteAt := by rw [List.map_ofFn]; rfl
    rw [seq]
    refine ⟨(uq y).map (at_inj b),?_⟩
    intro u mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact memJunction.mpr (siteAt_mem _)
  · have cast : ternarySite b raw=P := funext fun xs => pointLeft (P xs)
    rw [cast]
    refine ⟨fun y => T (whole next y),uq,?_,?_⟩
    · intro I hi y tr; exact bd I hi (whole next y) (pe I y tr)
    · intro I J hi hj y vi vj ans ai aj
      exact sp I J hi hj (whole next y) (pe I y vi) (pe J y vj) ans ai aj

end Mesh

structure AnaLayout (S : ℕ) where
  A : ℤ
  X : ℤ
  Y : ℤ
  U : ℤ
  V : ℤ
  M : ℤ
  L : ℤ
  horiz : 0 < A ∧ A < X ∧ X < U ∧ U < S ∧ X < M ∧ M < S
  vert : 0 < L ∧ L < (S:ℤ)-A ∧ 0 < V ∧ V < (S:ℤ)-A ∧ (S:ℤ)-A < Y ∧ Y < S
  mixX : 2*M=(S:ℤ)+A
  mixY : 2*L=Y

abbrev AnaGrid (n : ℕ) := Fin n × Fin n

def anaDual {n : ℕ} (x : AnaGrid n) : AnaGrid n := (x.2.rev,x.1.rev)

theorem anaDualSq {n : ℕ} (x : AnaGrid n) : anaDual (anaDual x)=x := by simp [anaDual]

theorem anaDualLe {n : ℕ} (x y : AnaGrid n) : anaDual x ≤ anaDual y ↔ y ≤ x := by
  simp only [anaDual,Prod.le_def,Fin.rev_le_rev,and_comm]

noncomputable def anaFree {n : ℕ} (yes no : Finset (AnaGrid n)) :=
  Leaf.upper no \ Leaf.lower yes

theorem anaFreeMem {n : ℕ} (yes no : Finset (AnaGrid n)) (x : AnaGrid n) :
    x ∈ anaFree yes no ↔ (∀ p ∈ yes, ¬x ≤ p) ∧ (∀ p ∈ no, ¬p ≤ x) := by
  classical
  simp [anaFree,Leaf.lower,Leaf.upper,and_comm]
  grind

theorem anaDualCard {n : ℕ} (yes no : Finset (AnaGrid n)) :
    (anaFree (no.image anaDual) (yes.image anaDual)).card=(anaFree yes no).card := by
  have hinj : Function.Injective (@anaDual n) := Function.Involutive.injective anaDualSq
  have h : anaFree (no.image anaDual) (yes.image anaDual) = (anaFree yes no).image anaDual := by
    ext x
    obtain ⟨z,rfl⟩ := (Function.Involutive.surjective (@anaDualSq n)) x
    simp only [anaFreeMem, Finset.mem_image, exists_prop, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, anaDualLe, hinj.eq_iff, exists_eq_right]
    tauto
  rw [h,Finset.card_image_of_injective _ hinj]

def anaAxis {n : ℕ} (hn : 0 < n) (a : ℤ) : Fin n :=
  ⟨(a-1).toNat % n, Nat.mod_lt _ hn⟩

theorem anaAxisVal {n : ℕ} (hn : 0 < n) {a : ℤ}
    (lo : 0 < a) (hi : a < (n:ℤ)+1) : ((anaAxis hn a).val:ℤ)+1=a := by
  have le : 0 ≤ a-1 := by omega
  have lt : (a-1).toNat < n := by omega
  change (((a-1).toNat % n:ℕ):ℤ)+1=a
  rw [Nat.mod_eq_of_lt lt,Int.toNat_of_nonneg le]
  omega

theorem anaSum {n : ℕ} (F A B C : Finset (AnaGrid n))
    (fa : Disjoint F A) (fb : Disjoint F B) (fc : Disjoint F C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    F.card+A.card+B.card+C.card ≤ n^2 := by
  have h := Finset.card_le_univ (((F ∪ A) ∪ B) ∪ C)
  rw [Finset.card_union_of_disjoint (by simp [fc,ac,bc]),
    Finset.card_union_of_disjoint (by simp [fb,ab]),Finset.card_union_of_disjoint fa] at h
  simpa [Fintype.card_prod,pow_two] using h

theorem anaFreeDown {n : ℕ} (yes no : Finset (AnaGrid n)) {q : AnaGrid n}
    (hq : q ∈ yes) (R : Finset (AnaGrid n)) (hR : ∀ p ∈ R, p ≤ q) : Disjoint (anaFree yes no) R := by
  exact Finset.disjoint_left.mpr fun p h1 h2 => ((anaFreeMem yes no p).mp h1).1 q hq (hR p h2)

theorem anaFreeUp {n : ℕ} (yes no : Finset (AnaGrid n)) {q : AnaGrid n}
    (hq : q ∈ no) (R : Finset (AnaGrid n)) (hR : ∀ p ∈ R, q ≤ p) : Disjoint (anaFree yes no) R := by
  exact Finset.disjoint_left.mpr fun p h1 h2 => ((anaFreeMem yes no p).mp h1).2 q hq (hR p h2)

def anaPoint {n : ℕ} (hn : 0 < n) (x y : ℤ) : AnaGrid n := (anaAxis hn x,anaAxis hn y)

theorem anaYYyes {n : ℕ} (yes no : Finset (AnaGrid n))
    {q z : AnaGrid n} (hq : q ∈ yes) (hz : z ∈ yes)
     :
    (anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(z.1.val-q.1.val)*(z.2.val+1) ≤ n^2 := by
  let A := (Finset.Iic q.1) ×ˢ (Finset.Iic q.2)
  have fA := anaFreeDown yes no hq A (by
    intro p hp
    simp only [A,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ioc q.1 z.1) ×ˢ (Finset.Iic z.2)
  have fB := anaFreeDown yes no hz B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1.2,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have sum := anaSum (anaFree yes no) A B ∅ fA fB (by simp) dAB (by simp) (by simp)
  simpa [A,B,Finset.card_product,Fin.card_Iic,Fin.card_Ici,Fin.card_Ioc,Fin.card_Ico, Nat.add_assoc] using sum

theorem anaYYno {n : ℕ} (yes no : Finset (AnaGrid n))
    {q z : AnaGrid n} (hq : q ∈ yes) (hz : z ∈ no)
    (h0 : q.1 < z.1) :
    (anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(n-z.1.val)*(n-z.2.val) ≤ n^2 := by
  let A := (Finset.Iic q.1) ×ˢ (Finset.Iic q.2)
  have fA := anaFreeDown yes no hq A (by
    intro p hp
    simp only [A,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici z.1) ×ˢ (Finset.Ici z.2)
  have fB := anaFreeUp yes no hz B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have sum := anaSum (anaFree yes no) A B ∅ fA fB (by simp) dAB (by simp) (by simp)
  simpa [A,B,Finset.card_product,Fin.card_Iic,Fin.card_Ici,Fin.card_Ioc,Fin.card_Ico, Nat.add_assoc] using sum

theorem anaYNyes {n : ℕ} (yes no : Finset (AnaGrid n))
    {q r z : AnaGrid n} (hr : r ∈ yes) (hq : q ∈ no) (hz : z ∈ yes)
    (h0 : r.1 < q.1) (h1 : z.2 < q.2) :
    (anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(z.1.val-r.1.val)*(z.2.val+1) ≤ n^2 := by
  let A := (Finset.Iic r.1) ×ˢ (Finset.Iic r.2)
  have fA := anaFreeDown yes no hr A (by
    intro p hp
    simp only [A,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici q.1) ×ˢ (Finset.Ici q.2)
  have fB := anaFreeUp yes no hq B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let C := (Finset.Ioc r.1 z.1) ×ˢ (Finset.Iic z.2)
  have fC := anaFreeDown yes no hz C (by
    intro p hp
    simp only [C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1.2,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [B,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have sum := anaSum (anaFree yes no) A B C fA fB fC dAB dAC dBC
  simpa [A,B,C,Finset.card_product,Fin.card_Iic,Fin.card_Ici,Fin.card_Ioc,Fin.card_Ico, Nat.add_assoc] using sum

theorem anaYNno {n : ℕ} (yes no : Finset (AnaGrid n))
    {q r z : AnaGrid n} (hr : r ∈ yes) (hq : q ∈ no) (hz : z ∈ no)
    (h0 : r.1 < q.1) (h1 : r.1 < z.1) :
    (anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(n-z.1.val)*(q.2.val-z.2.val) ≤ n^2 := by
  let A := (Finset.Iic r.1) ×ˢ (Finset.Iic r.2)
  have fA := anaFreeDown yes no hr A (by
    intro p hp
    simp only [A,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici q.1) ×ˢ (Finset.Ici q.2)
  have fB := anaFreeUp yes no hq B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2⟩)
  let C := (Finset.Ici z.1) ×ˢ (Finset.Ico z.2 q.2)
  have fC := anaFreeUp yes no hz C (by
    intro p hp
    simp only [C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2.1⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [B,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc,Finset.mem_Ico] at hp hq
    omega
  have sum := anaSum (anaFree yes no) A B C fA fB fC dAB dAC dBC
  simpa [A,B,C,Finset.card_product,Fin.card_Iic,Fin.card_Ici,Fin.card_Ioc,Fin.card_Ico, Nat.add_assoc] using sum


def anaR {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) := anaPoint hn p.A ((n:ℤ)+1-p.A)
def anaQ {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) := anaPoint hn p.X p.Y
def anaU {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) := anaPoint hn p.U p.V
def anaM {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) := anaPoint hn p.M p.L

def anaSite {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) : List Bool → AnaGrid n
  | [] => anaR hn p
  | [true] => anaQ hn p
  | [false] => anaDual (anaQ hn p)
  | true :: q :: _ => if q then anaU hn p else anaM hn p
  | false :: q :: _ => anaDual (if !q then anaU hn p else anaM hn p)

theorem branchArea {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) {P M : ℝ} (positive : P  ≤  (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧ P  ≤  (p.X:ℝ)*p.Y+((n:ℝ)+1-p.U)*((n:ℝ)+1-p.V)) (mixed : M  ≤  (p.A:ℝ)*((n:ℝ)+1-p.A)+((n:ℝ)+1-p.X)*((n:ℝ)+1-p.Y)+((n:ℝ)+1-p.A)*p.Y/4)
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : anaR hn p ∈ yes)
    (hq : anaQ hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then anaU hn p else anaM hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℝ)  ≤  (n:ℝ)^2-(if qbit then P else M) := by
  have hh := p.horiz
  have hv := p.vert
  have hx := p.mixX
  have hy := p.mixY
  push_cast at hh hv hx
  let r := anaR hn p
  let q := anaQ hn p
  let u := anaU hn p
  let m := anaM hn p
  have a (v : ℤ) (lo : 0 < v) (hi : v < (n:ℤ)+1) := anaAxisVal hn lo hi
  have r1 : ((r.1.val:ℤ)+1)=p.A := a p.A (by omega) (by omega)
  have r2 : ((r.2.val:ℤ)+1)=(n:ℤ)+1-p.A := a _ (by omega) (by omega)
  have q1 : ((q.1.val:ℤ)+1)=p.X := a _ (by omega) (by omega)
  have q2 : ((q.2.val:ℤ)+1)=p.Y := a _ (by omega) (by omega)
  have u1 : ((u.1.val:ℤ)+1)=p.U := a _ (by omega) (by omega)
  have u2 : ((u.2.val:ℤ)+1)=p.V := a _ (by omega) (by omega)
  have m1 : ((m.1.val:ℤ)+1)=p.M := a _ (by omega) (by omega)
  have m2 : ((m.2.val:ℤ)+1)=p.L := a _ (by omega) (by omega)
  have mx : 2*(p.M:ℝ)=(n:ℝ)+1+p.A := by exact_mod_cast hx
  have my : 2*(p.L:ℝ)=(p.Y:ℝ) := by exact_mod_cast hy
  have fym : ((p.M:ℝ)-p.A)*p.L = (((n:ℝ)+1)-p.A)*p.Y/4 := by linear_combination (p.L:ℝ)/2*mx+((n:ℝ)+1-p.A)/4*my
  have fyn : (((n:ℝ)+1)-p.M)*((p.Y:ℝ)-p.L)=(((n:ℝ)+1)-p.A)*p.Y/4 := by
    linear_combination -(p.Y:ℝ)/4*mx+(p.M-((n:ℝ)+1))/2*my
  have av0 : (((r.1.val+1):ℕ):ℝ)=(p.A:ℝ) := by
    exact_mod_cast (show (((r.1.val+1):ℕ):ℤ)=(p.A:ℤ) by omega)
  have av1 : (((r.2.val+1):ℕ):ℝ)=((n:ℝ)+1-p.A:ℝ) := by
    exact_mod_cast (show (((r.2.val+1):ℕ):ℤ)=((n:ℤ)+1-p.A:ℤ) by omega)
  have av2 : (((n-q.1.val):ℕ):ℝ)=(((n:ℝ)+1)-(p.X:ℝ)) := by
    exact_mod_cast (show (((n-q.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.X:ℤ)) by omega)
  have av3 : (((n-q.2.val):ℕ):ℝ)=(((n:ℝ)+1)-(p.Y:ℝ)) := by
    exact_mod_cast (show (((n-q.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.Y:ℤ)) by omega)
  have av4 : (((n-m.1.val):ℕ):ℝ)=(((n:ℝ)+1)-(p.M:ℝ)) := by
    exact_mod_cast (show (((n-m.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.M:ℤ)) by omega)
  have av5 : (((q.2.val-m.2.val):ℕ):ℝ)=((p.Y:ℝ)-(p.L:ℝ)) := by
    exact_mod_cast (show (((q.2.val-m.2.val):ℕ):ℤ)=((p.Y:ℤ)-(p.L:ℤ)) by omega)
  have av6 : (((m.1.val-r.1.val):ℕ):ℝ)=((p.M:ℝ)-(p.A:ℝ)) := by
    exact_mod_cast (show (((m.1.val-r.1.val):ℕ):ℤ)=((p.M:ℤ)-(p.A:ℤ)) by omega)
  have av7 : (((m.2.val+1):ℕ):ℝ)=(p.L:ℝ) := by
    exact_mod_cast (show (((m.2.val+1):ℕ):ℤ)=(p.L:ℤ) by omega)
  have av8 : (((q.1.val+1):ℕ):ℝ)=(p.X:ℝ) := by
    exact_mod_cast (show (((q.1.val+1):ℕ):ℤ)=(p.X:ℤ) by omega)
  have av9 : (((q.2.val+1):ℕ):ℝ)=(p.Y:ℝ) := by
    exact_mod_cast (show (((q.2.val+1):ℕ):ℤ)=(p.Y:ℤ) by omega)
  have av10 : (((n-u.1.val):ℕ):ℝ)=(((n:ℝ)+1)-(p.U:ℝ)) := by
    exact_mod_cast (show (((n-u.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.U:ℤ)) by omega)
  have av11 : (((n-u.2.val):ℕ):ℝ)=(((n:ℝ)+1)-(p.V:ℝ)) := by
    exact_mod_cast (show (((n-u.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.V:ℤ)) by omega)
  have av12 : (((u.1.val-q.1.val):ℕ):ℝ)=((p.U:ℝ)-(p.X:ℝ)) := by
    exact_mod_cast (show (((u.1.val-q.1.val):ℕ):ℤ)=((p.U:ℤ)-(p.X:ℤ)) by omega)
  have av13 : (((u.2.val+1):ℕ):ℝ)=(p.V:ℝ) := by
    exact_mod_cast (show (((u.2.val+1):ℕ):ℤ)=(p.V:ℤ) by omega)
  cases qbit <;> cases zbit
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz ⊢
    have h := anaYNno yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(n-m.1.val)*(q.2.val-m.2.val):ℕ):ℝ))  ≤  (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av4,av5,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,mixed,fyn]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz ⊢
    have h := anaYNyes yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(m.1.val-r.1.val)*(m.2.val+1):ℕ):ℝ))  ≤  (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av6,av7,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,mixed,fym]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz ⊢
    have h := anaYYno yes no (q:=q) (z:=u) hq hz (by omega)
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(n-u.1.val)*(n-u.2.val):ℕ):ℝ))  ≤  (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av10,av11,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,positive.2]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz ⊢
    have h := anaYYyes yes no (q:=q) (z:=u) hq hz
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(u.1.val-q.1.val)*(u.2.val+1):ℕ):ℝ))  ≤  (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av12,av13,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,positive.1]

private theorem areaSiteFacts {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) :
    anaDual (anaR hn p)=anaR hn p ∧ anaR hn p≠anaQ hn p ∧
    anaR hn p≠anaU hn p ∧ anaQ hn p≠anaU hn p ∧
    anaR hn p≠anaM hn p ∧ anaQ hn p≠anaM hn p := by
  let r := anaR hn p
  let q := anaQ hn p
  let u := anaU hn p
  let m := anaM hn p
  have hh := p.horiz
  have hv := p.vert
  push_cast at hh hv
  have a (v : ℤ) (lo : 0 < v) (hi : v < (n:ℤ)+1) := anaAxisVal hn lo hi
  have r1 : ((r.1.val:ℤ)+1)=p.A := a p.A (by omega) (by omega)
  have r2 : ((r.2.val:ℤ)+1)=(n:ℤ)+1-p.A := a _ (by omega) (by omega)
  have q1 : ((q.1.val:ℤ)+1)=p.X := a _ (by omega) (by omega)
  have u1 : ((u.1.val:ℤ)+1)=p.U := a _ (by omega) (by omega)
  have m1 : ((m.1.val:ℤ)+1)=p.M := a _ (by omega) (by omega)
  change anaDual r=r ∧ r≠q ∧ r≠u ∧ q≠u ∧ r≠m ∧ q≠m
  constructor
  · apply Prod.ext <;> apply Fin.ext <;> dsimp only [anaDual,Fin.rev] <;> omega
  repeat' constructor
  all_goals
    intro e
    have := congrArg (fun z : AnaGrid n => z.1.val) e
    omega

theorem policyBranches {n : ℕ} (hn : 2  ≤  n) (p : AnaLayout (n+1)) {P M : ℝ} (positive : P  ≤  (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧ P  ≤  (p.X:ℝ)*p.Y+((n:ℝ)+1-p.U)*((n:ℝ)+1-p.V)) (mixed : M  ≤  (p.A:ℝ)*((n:ℝ)+1-p.A)+((n:ℝ)+1-p.X)*((n:ℝ)+1-p.Y)+((n:ℝ)+1-p.A)*p.Y/4) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
         ≤  (n:ℝ)^2-(if y 0 = y 1 then P else M) := by
  have pos : 0 < n := by omega
  let site := anaSite pos p
  refine ⟨site,?_⟩
  intro y
  let yes := Leaf.yesSites site y
  let no := Leaf.noSites site y
  let r := anaR pos p
  let q := anaQ pos p
  let u := anaU pos p
  let m := anaM pos p
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := areaSiteFacts pos p
  change anaDual r=r at dr
  change r≠q at rq
  change r≠u at ru
  change q≠u at qu
  change r≠m at rm
  change q≠m at qm
  have distinct : Function.Injective (@anaDual n) := Function.Involutive.injective anaDualSq
  have rdq : r ≠ anaDual q := by rw [← dr]; exact distinct.ne rq
  have rdu : r ≠ anaDual u := by rw [← dr]; exact distinct.ne ru
  have rdm : r ≠ anaDual m := by rw [← dr]; exact distinct.ne rm
  have mem (i : Fin 3) : Leaf.query site y i ∈ (if y i then yes else no) := by
    cases h : y i with
    | false => exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    | true => exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have reads (f : Fin 3 → AnaGrid n) : List.ofFn f = [f 0,f 1,f 2] := by rfl
  have bits : List.ofFn y=[y 0,y 1,y 2] := by rfl
  have first : Leaf.query site y 0=r := by simp [Leaf.query,bits,site,anaSite,r]
  have second : Leaf.query site y 1=(if y 0 then q else anaDual q) := by
    cases h : y 0 <;> simp [Leaf.query,bits,site,anaSite,q,h]
  have third : Leaf.query site y 2=(if y 0 then (if y 1 then u else m)
      else anaDual (if !y 1 then u else m)) := by
    cases h : y 0 <;> cases k : y 1 <;> simp [Leaf.query,bits,site,anaSite,u,m,h,k]
  have a0 := mem 0
  have a1 := mem 1
  have a2 := mem 2
  rw [first] at a0
  rw [second] at a1
  rw [third] at a2
  constructor
  · rw [reads,first,second,third]
    cases a : y 0 <;> cases b : y 1 <;>
      simp [rq,ru,qu,rm,qm,rdq,rdu,rdm,distinct.eq_iff,a,b]
  change ((anaFree yes no).card:ℝ)  ≤  _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2
    have out := branchArea pos p positive mixed yes no (y 1) (y 2) a0 a1 a2
    cases b : y 1 <;> simpa [a,b] using out
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2
    rw [← anaDualCard yes no]
    have out := branchArea pos p positive mixed (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    convert out ?_ ?_ ?_ using 1
    · cases b : y 1 <;> simp [a,b]
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2


namespace Mesh

theorem weightUpper {b t z : ℕ} (hb : 0<b) (ht : 2 ≤ t) (p : AnaLayout (b+1+1)) {P M : ℝ}
    (pos : P  ≤  (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧
      P  ≤  (p.X:ℝ)*p.Y+(((b+1:ℕ):ℝ)+1-p.U)*(((b+1:ℕ):ℝ)+1-p.V))
    (mix : M  ≤  (p.A:ℝ)*(((b+1:ℕ):ℝ)+1-p.A)+(((b+1:ℕ):ℝ)+1-p.X)*(((b+1:ℕ):ℝ)+1-p.Y)+(((b+1:ℕ):ℝ)+1-p.A)*p.Y/4) :
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    (fixedBudget b hb t z:ℝ)  ≤  4+r*((((b+2:ℕ):ℝ)-1)^2-P+max 0 (P-M-1/r)) := by
  intro r
  have rp : 0<r := by dsimp [r]; exact_mod_cast (show 0<2*t+z-3 by omega)
  let price := 4+r*((((b+2:ℕ):ℝ)-1)^2-P+max 0 (P-M-1/r))
  obtain ⟨site,ok⟩ := policyBranches (by omega : 2 ≤ b+1) p pos mix
  have mid : ((b+1:ℕ):ℝ)^2=(((b+2:ℕ):ℝ)-1)^2 := by push_cast; ring
  have fees (y : Fin 3 → Bool) : ((3+(2*t+z-3)*(Leaf.uncertain site y).card+Leaf.tip site y:ℕ):ℝ)  ≤  price := by
    let w : ℝ := (Leaf.uncertain site y).card
    obtain ⟨_,card⟩ := ok y
    change w  ≤  ((b+1:ℕ):ℝ)^2-(if y 0 = y 1 then P else M) at card
    rw [mid] at card
    change (3+(2*t+z-3)*(Leaf.uncertain site y).card+Leaf.tip site y:ℕ)  ≤  price
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    change 3+r*w+(Leaf.tip site y:ℝ)  ≤  price
    have hi := le_max_left (0:ℝ) (P-M-1/r)
    by_cases same : y 0=y 1
    · rw [if_pos same] at card
      have up : Leaf.tip site y ≤ 1 := by unfold Leaf.tip; split <;> decide
      have up' : (Leaf.tip site y:ℝ) ≤ 1 := by exact_mod_cast up
      have total := mul_le_mul_of_nonneg_left (card.trans (le_add_of_nonneg_right hi)) rp.le
      dsimp only [price]
      linarith
    · rw [if_neg same] at card
      have on (i : Fin 3) (bit : y i=true) : (Leaf.yesSites site y).Nonempty :=
        ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,bit⟩)⟩
      have off (i : Fin 3) (bit : y i=false) : (Leaf.noSites site y).Nonempty :=
        ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,bit⟩)⟩
      have both : (Leaf.yesSites site y).Nonempty ∧ (Leaf.noSites site y).Nonempty := by
        cases e0 : y 0 <;> cases e1 : y 1
        · simp [e0,e1] at same
        · exact ⟨on 1 e1,off 0 e0⟩
        · exact ⟨on 0 e0,off 1 e1⟩
        · simp [e0,e1] at same
      have tip : Leaf.tip site y = 0 := by simp [Leaf.tip,both]
      have low := le_max_right (0:ℝ) (P-M-1/r)
      have lb := mul_le_mul_of_nonneg_left low rp.le
      have total := mul_le_mul_of_nonneg_left card rp.le
      have cancel : r*(1/r)=1 := by field_simp
      dsimp only [price]; rw [tip,Nat.cast_zero]
      linarith
  have p0 := (Nat.cast_nonneg (α:=ℝ) _).trans (fees fun _ => false)
  have good : fixedBudget b hb t z  ≤  ⌊price⌋₊ := by
    apply (fixedBudget_spec b hb t z _ ht).mp
    apply implementSite site
    apply (Leaf.fixedExact (small b) (large b) smallest largest bAt fAt sepAt t z _ ht (by decide) site).mpr
    refine ⟨fun y => (ok y).1,?_⟩
    intro y _
    exact (Nat.le_floor_iff p0).mpr (fees y)
  exact ((Nat.cast_le (α:=ℝ)).mpr good).trans (Nat.floor_le p0)

end Mesh



noncomputable def value (r : ℝ) (b d k : ℤ) : ℝ :=
  let root := Real.sqrt 5209
  let h := (75-root)/4
  let j := (k:ℝ)/64
  (b:ℝ)^2/(1024*root)+(h-1/4)*(d:ℝ)^2/48-(4*h-1)*j/3+max 0 (j-1/r)

theorem boundedIndices {r B : ℝ} (hr : 1 ≤ r) {b d k : ℤ}
    (hd : |(d:ℝ)| ≤ 8) (hv : value r b d k ≤ B) :
    let M := 100000*(max B 0+1)
    |(b:ℝ)| ≤ M ∧ |(d:ℝ)| ≤ M ∧ |(k:ℝ)| ≤ M := by
  let root := Real.sqrt 5209
  let h := (75-root)/4
  let j := (k:ℝ)/64
  let c := (4*h-1)/3
  let top := (b:ℝ)^2/(1024*root)
  let mid := (h-1/4)*(d:ℝ)^2/48
  let tail := max 0 (j-1/r)
  have sq : root^2=5209 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ root := Real.sqrt_nonneg _
  have l : 72 < root := by nlinarith
  have u : root < 73 := by nlinarith
  have cL : 1/3 ≤ c := by dsimp [c,h]; linarith
  have cU : c ≤ 2/3 := by dsimp [c,h]; linarith
  have hmid : 0 ≤ h-1/4 := by dsimp [h]; linarith
  have nn : 0 ≤ mid := by dsimp [mid]; positivity
  have tp : 0 ≤ top := by dsimp [top]; positivity
  have n : 0 ≤ tail := le_max_left _ _
  have large : j - 1/r ≤ tail := le_max_right _ _
  have recp : 1/r ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have val : top + mid - c*j + tail ≤ B := by
    convert hv using 1
    dsimp [value,top,mid,c,tail,j,h,root]
    ring
  have bounds : top ≤ max B 0 + 1 ∧ |j| ≤ 3*(max B 0+1) := by
    have e : B ≤ max B 0 := le_max_left _ _
    rcases le_total 0 j with p | p
    · have s := mul_le_mul_of_nonneg_right cU p
      rw [abs_of_nonneg p]
      constructor <;> linarith
    · have s := mul_le_mul_of_nonpos_right cL p
      rw [abs_of_nonpos p]
      constructor <;> linarith
  have mp : 0 ≤ max B 0 := le_max_right _ _
  have bnd : (b:ℝ)^2 ≤ 74752*(max B 0+1) := by
    have den : 0 < 1024*root := by linarith
    have q := (div_le_iff₀ den).mp bounds.1
    have q' := mul_le_mul_of_nonneg_left u.le (show 0 ≤ max B 0 + 1 by linarith)
    change (b:ℝ)^2 ≤ (max B 0+1)*(1024*root) at q
    linarith
  have bk := bounds.2
  rw [abs_le] at bk
  change -(3*(max B 0+1)) ≤ (k:ℝ)/64 ∧ (k:ℝ)/64 ≤ 3*(max B 0+1) at bk
  dsimp only
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · nlinarith [sq_nonneg ((b:ℝ)+1/2)]
  · nlinarith [sq_nonneg ((b:ℝ)-1/2)]

theorem finiteValues (r B : ℝ) (hr : 1 ≤ r) :
    {u : ℝ | (∃ b d k : ℤ, |(d:ℝ)| ≤ 8 ∧ u = value r b d k) ∧ u ≤ B}.Finite := by
  let m : ℝ := 100000*(max B 0+1)
  let cutoff : ℤ := ⌈m⌉
  let box : Set ℤ := Set.Icc (-cutoff) cutoff
  let table := box ×ˢ (box ×ˢ box)
  let read := fun (z : ℤ × ℤ × ℤ) => value r z.1 z.2.1 z.2.2
  have one : box.Finite := Set.finite_Icc _ _
  have all : table.Finite := one.prod (one.prod one)
  apply (all.image read).subset
  rintro _ ⟨⟨b,d,k,hd,rfl⟩,hv⟩
  obtain ⟨hb,hd',hk⟩ := boundedIndices hr hd hv
  have mem (a : ℤ) (ha : |(a:ℝ)| ≤ m) : a ∈ box := by
    have h := ha.trans (Int.le_ceil _)
    have h' : |a| ≤ cutoff := by exact_mod_cast h
    exact abs_le.mp h'
  exact ⟨(b,d,k),⟨mem b hb,mem d hd',mem k hk⟩,rfl⟩

theorem candidateFinite (r B : ℝ) (hr : 1 ≤ r) (recurs : ℝ → Prop)
    (necessary : ∀ u : ℝ, recurs u → ∃ s A X Y : ℕ, Even s ∧ Even A ∧ Even X ∧ Even Y ∧
      0 < A ∧ A < s ∧ 0 < X ∧ X < s ∧ 0 < Y ∧ Y < s ∧
      let v : ℝ := s
      let a : ℝ := A
      let x : ℝ := X
      let y : ℝ := Y
      let b := 384*x+148*y-304*v
      let d := 8*a-4*v+y
      let j := (48*v*x-64*v^2+56*v*y-y^2+d^2)/64
      |d| ≤ 8 ∧ u = b^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*d^2/48-
        (4*((75-Real.sqrt 5209)/4)-1)*j/3+max 0 (j-1/r)) :
    {u : ℝ | recurs u ∧ u ≤ B}.Finite := by
  apply (finiteValues r B hr).subset
  rintro u ⟨hu,hub⟩
  obtain ⟨s,A,X,Y,_,_,_,_,_,_,_,_,_,_,hd,e⟩ := necessary u hu
  let b : ℤ := 384*(X:ℤ)+148*(Y:ℤ)-304*(s:ℤ)
  let d : ℤ := 8*(A:ℤ)-4*(s:ℤ)+(Y:ℤ)
  let k : ℤ := 48*(s:ℤ)*(X:ℤ)-64*(s:ℤ)^2+56*(s:ℤ)*(Y:ℤ)-(Y:ℤ)^2+d^2
  refine ⟨⟨b,d,k,?_,?_⟩,hub⟩
  · simpa only [d,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using hd
  · simpa only [value,k,b,d,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow] using e




def doubleUnit (z : ℤ × ℤ) : ℤ × ℤ := (z.1^2+5209*z.2^2, 2*z.1*z.2)

def units : ℕ → ℤ × ℤ
  | 0 => (2955610046581729929607660611707817279163611335775025080970135113601811951719514725940456860894130046473211424801,
          40951513331334705594468902633951674893319364513532578841999988935024470577074531707398081308337724158309918120)
  | n+1 => doubleUnit (units n)

theorem unitNorm (n : ℕ) : (units n).1^2-5209*(units n).2^2=1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change ((units n).1^2+5209*(units n).2^2)^2-5209*(2*(units n).1*(units n).2)^2=1
    calc
      _ = ((units n).1^2-5209*(units n).2^2)^2 := by ring
      _ = 1 := by rw [ih]; norm_num

theorem largeUnit : ∃ C T : ℤ, 1 ≤ C ∧ 1 ≤ T ∧ 72*C ≤ T ∧ T ≤ 73*C ∧ 72*T ≤ 5209*C ∧ 5209*C ≤ 73*T ∧
    (1+5209*3072*C)^2-5209*(3072*T)^2=1 := by
  let p := (units 7).1
  let q := (units 7).2
  refine ⟨(p-1)/(5209*3072),q/3072,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  have hp : 1+5209*3072*((p-1)/(5209*3072))=p := by decide +kernel
  have hq : 3072*(q/3072)=q := by decide +kernel
  rw [hp,hq]
  exact unitNorm 7

def bi (s x y : ℤ) := 384*x+148*y-304*s
def di (s a y : ℤ) := 8*a-4*s+y
def ki (s a x y : ℤ) := 48*s*x-64*s^2+56*s*y-y^2+(di s a y)^2

theorem normId (s a x y : ℤ) :
    (5209*s+bi s x y)^2-5209*(75*s-4*y)^2 =
      (bi s x y)^2+83344*(ki s a x y-(di s a y)^2) := by unfold bi ki di; ring

theorem fixedIndices (C T s a x y : ℤ) (norm : (1+5209*3072*C)^2-5209*(3072*T)^2=1) :
    let Z := 5209*s+bi s x y
    let W := 75*s-4*y
    let ds := C*Z+T*W
    let dw := 5209*C*W+T*Z
    let s' := s+3072*ds
    let y' := y+768*(75*ds-dw)
    let a' := a+96*(dw-59*ds)
    let x' := x+2*(148*dw-9884*ds)
    bi s' x' y'=bi s x y ∧ di s' a' y'=di s a y ∧ ki s' a' x' y'=ki s a x y ∧
      (Even s → Even s') ∧ (Even a → Even a') ∧ (Even x → Even x') ∧ (Even y → Even y') := by
  intro Z W ds dw s' y' a' x'
  have hb : bi s' x' y'=bi s x y := by unfold bi; dsimp only [s',x',y']; ring
  have hd : di s' a' y'=di s a y := by unfold di; dsimp only [s',a',y']; ring
  have hz : 5209*s'+bi s' x' y'=(1+5209*3072*C)*Z+5209*(3072*T)*W := by
    rw [hb]; dsimp only [s',ds,Z]; ring
  have hw : 75*s'-4*y'=(1+5209*3072*C)*W+(3072*T)*Z := by dsimp only [s',y',dw,W]; ring
  have same : (5209*s'+bi s' x' y')^2-5209*(75*s'-4*y')^2=Z^2-5209*W^2 := by
    rw [hz,hw]
    linear_combination (Z^2-5209*W^2)*norm
  change (5209*s'+bi s' x' y')^2-5209*(75*s'-4*y')^2=(5209*s+bi s x y)^2-5209*(75*s-4*y)^2 at same
  rw [normId s' a' x' y',normId s a x y,hb,hd] at same
  refine ⟨hb,hd,by linarith,?_,?_,?_,?_⟩
  · rintro ⟨v,hv⟩; exact ⟨v+1536*ds,by dsimp only [s']; linarith⟩
  · rintro ⟨v,hv⟩; exact ⟨v+48*(dw-59*ds),by dsimp only [a']; linarith⟩
  · rintro ⟨v,hv⟩; exact ⟨v+(148*dw-9884*ds),by dsimp only [x']; linarith⟩
  · rintro ⟨v,hv⟩; exact ⟨v+384*(75*ds-dw),by dsimp only [y']; linarith⟩

def legal (s a x y : ℤ) : Prop :=
  Even s ∧ Even a ∧ Even x ∧ Even y ∧ 0<a ∧ a<s ∧ 0<x ∧ x<s ∧ 0<y ∧ y<s

theorem successor {s a x y : ℤ} (seed : legal s a x y) :
    ∃ s' a' x' y' : ℤ, s<s' ∧ legal s' a' x' y' ∧
      bi s' x' y'=bi s x y ∧ di s' a' y'=di s a y ∧ ki s' a' x' y'=ki s a x y := by
  obtain ⟨C,T,hc,ht,c72,c73,t72,t73,norm⟩ := largeUnit
  obtain ⟨es,ea,ex,ey,ap,as',xp,xs,yp,ys⟩ := seed
  let Z := 5209*s+bi s x y
  let W := 75*s-4*y
  let ds := C*Z+T*W
  let dw := 5209*C*W+T*Z
  have pZ : 0<Z := by dsimp [Z,bi]; linarith
  have pW : 0<W := by dsimp [W]; linarith
  have pD : 0<ds := by dsimp [ds]; positivity
  have lo : 72*ds ≤ dw := by
    dsimp only [ds,dw]
    linarith only [mul_le_mul_of_nonneg_right c72 pZ.le,mul_le_mul_of_nonneg_right t72 pW.le]
  have hi : dw ≤ 73*ds := by
    dsimp only [ds,dw]
    linarith only [mul_le_mul_of_nonneg_right c73 pZ.le,mul_le_mul_of_nonneg_right t73 pW.le]
  let s' := s+3072*ds
  let y' := y+768*(75*ds-dw)
  let a' := a+96*(dw-59*ds)
  let x' := x+2*(148*dw-9884*ds)
  obtain ⟨hb,hd,hk,es',ea',ex',ey'⟩ := fixedIndices C T s a x y norm
  refine ⟨s',a',x',y',by dsimp [s']; linarith,?_,hb,hd,hk⟩
  refine ⟨es' es,ea' ea,ex' ex,ey' ey,?_,?_,?_,?_,?_,?_⟩ <;>
    dsimp only [s',a',x',y'] <;> linarith

theorem unboundedOrbit {s a x y : ℤ} (seed : legal s a x y) (N : ℕ) :
    ∃ s' a' x' y' : ℤ, s+(N:ℤ) ≤ s' ∧ legal s' a' x' y' ∧
      bi s' x' y'=bi s x y ∧ di s' a' y'=di s a y ∧ ki s' a' x' y'=ki s a x y := by
  induction N with
  | zero => exact ⟨s,a,x,y,by simp,seed,rfl,rfl,rfl⟩
  | succ N ih =>
    obtain ⟨S,A,X,Y,wide,ok,hb,hd,hk⟩ := ih
    obtain ⟨S',A',X',Y',growth,ok',b',d',k'⟩ := successor ok
    exact ⟨S',A',X',Y',by push_cast; omega,ok',b'.trans hb,d'.trans hd,k'.trans hk⟩

noncomputable def dens := (5209*Real.sqrt 5209-375203)/1536

noncomputable def canonicalLoss (r : ℝ) (s a x y : ℤ) : ℝ :=
  let p := (x:ℝ)*y+((s:ℝ)-x)*s/4
  dens*(s:ℝ)^2-p+max 0 (((ki s a x y:ℤ):ℝ)/64-1/r)

noncomputable def boundK (b d k : ℤ) : ℝ :=
  let m := (b:ℝ)^2+83344*((k:ℝ)-(d:ℝ)^2)
  |m| *(|m|+4*|(b:ℝ)|)

theorem lossBound {s a x y : ℤ} (seed : legal s a x y) (r : ℝ) :
    (s:ℝ)*|canonicalLoss r s a x y - value r (bi s x y) (di s a y) (ki s a x y)| ≤
      boundK (bi s x y) (di s a y) (ki s a x y) := by
  obtain ⟨_,_,_,_,_,_,hx,hxs,hy,hys⟩ := seed
  let root := Real.sqrt 5209
  let b : ℝ := bi s x y
  let d : ℝ := di s a y
  let k : ℝ := ki s a x y
  let Z := 5209*(s:ℝ)+b
  let W := 75*(s:ℝ)-4*(y:ℝ)
  let T := Z-root*W
  let D := Z+root*W
  let M := b^2+83344*(k-d^2)
  let err := canonicalLoss r s a x y - value r (bi s x y) (di s a y) (ki s a x y)
  have hr : root^2=5209 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ root := Real.sqrt_nonneg _
  have r1 : 1 < root := by nlinarith
  have rne := (show 0<root by linarith).ne'
  have one : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ s by omega)
  have pos : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  have poy : (0:ℝ)<(y:ℝ) := by exact_mod_cast hy
  have sly : (y:ℝ)<(s:ℝ) := by exact_mod_cast hys
  have W0 : 0≤W := by dsimp [W]; linarith
  have Zs : (s:ℝ) ≤ Z := by dsimp [Z,b,bi]; push_cast; linarith
  have D0 : (s:ℝ) ≤ D := by dsimp only [D]; linarith [mul_nonneg r0 W0]
  have bz : b = 384*(x:ℝ)+148*(y:ℝ)-304*(s:ℝ) := by dsimp [b,bi]; push_cast; rfl
  have dz : d = 8*(a:ℝ)-4*(s:ℝ)+(y:ℝ) := by dsimp [d,di]; push_cast; rfl
  have kz : k=48*(s:ℝ)*(x:ℝ)-64*(s:ℝ)^2+56*(s:ℝ)*(y:ℝ)-(y:ℝ)^2+d^2 := by dsimp [k,ki,d]; push_cast; rfl
  have eq1 : T*D=M := by
    dsimp only [T,D,Z,W,M]; rw [kz,bz]; ring_nf; rw [hr]; ring
  have eq2 : 3072*root*err=T*(T-4*b) := by
    change 3072*root*((dens*(s:ℝ)^2-((x:ℝ)*y+((s:ℝ)-x)*s/4)+max 0 (k/64-1/r)) -
      (b^2/(1024*root)+((75-root)/4-1/4)*d^2/48-(4*((75-root)/4)-1)*(k/64)/3+max 0 (k/64-1/r))) = _
    change 3072*root*((((5209*root-375203)/1536)*(s:ℝ)^2-((x:ℝ)*y+((s:ℝ)-x)*s/4)+max 0 (k/64-1/r)) -
      (b^2/(1024*root)+((75-root)/4-1/4)*d^2/48-(4*((75-root)/4)-1)*(k/64)/3+max 0 (k/64-1/r))) = _
    dsimp only [T,Z,W]; rw [kz,bz,dz]; field_simp [rne]; ring_nf; simp only [hr]; ring
  have t1 : (s:ℝ)*|T| ≤ |M| := by
    rw [←eq1,abs_mul,abs_of_nonneg (show 0≤D by linarith)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right D0 (abs_nonneg T)
  have t2 : |T|≤|M| := by linarith [mul_le_mul_of_nonneg_right one (abs_nonneg T)]
  have t3 : |T-4*b| ≤ |M|+4*|b| := by
    calc
      _ ≤ |T| + |4*b| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  have e0 : |err| ≤ |T| *|T-4*b| := by
    rw [←abs_mul,←eq2,abs_mul,abs_of_nonneg (show 0 ≤ 3072*root by linarith)]
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3072*root by linarith) (abs_nonneg err)]
  change (s:ℝ)*|err| ≤ |M| *(|M|+4*|b|)
  calc
    _ ≤ (s:ℝ)*(|T| *|T-4*b|) := mul_le_mul_of_nonneg_left e0 (by linarith)
    _ = ((s:ℝ)*|T|)*|T-4*b| := by ring
    _ ≤ _ := mul_le_mul t1 t3 (abs_nonneg _) (abs_nonneg _)

theorem recurringCanonical {s a x y : ℤ} (seed : legal s a x y) (r δ : ℝ) (hp : 0<δ) (N : ℕ) :
    ∃ S A X Y : ℤ, (N:ℤ) ≤ S ∧ legal S A X Y ∧
      |canonicalLoss r S A X Y - value r (bi s x y) (di s a y) (ki s a x y)| < δ := by
  let budget := boundK (bi s x y) (di s a y) (ki s a x y)
  obtain ⟨m,hm⟩ := exists_nat_gt (budget/δ)
  obtain ⟨S,A,X,Y,wide,hseed,b,d,k⟩ := unboundedOrbit seed (max N m)
  obtain ⟨_,_,_,_,hs1,hs2,_,_,_,_⟩ := seed
  have hS : (N:ℤ) ≤ S := by exact_mod_cast (show (N:ℤ) ≤ S by omega)
  have hmS : (m:ℝ) ≤ (S:ℝ) := by exact_mod_cast (show (m:ℤ) ≤ S by omega)
  have price := lossBound hseed r
  rw [b,d,k] at price
  refine ⟨S,A,X,Y,hS,hseed,?_⟩
  have lt := (div_lt_iff₀ hp).mp (hm.trans_le hmS)
  have Sp : (0:ℝ)<(S:ℝ) := by exact_mod_cast (show (0:ℤ)<S by omega)
  exact lt_of_mul_lt_mul_left (price.trans_lt (by simpa only [mul_comm] using lt)) Sp.le

noncomputable def trace (s x y : ℤ) : ℝ :=
  5209*(s:ℝ)+(bi s x y:ℝ)-Real.sqrt 5209*(75*(s:ℝ)-4*(y:ℝ))

noncomputable def mag (s a x y : ℤ) : ℝ :=
  |(bi s x y:ℝ)^2+83344*((ki s a x y:ℝ)-(di s a y:ℝ)^2)|

theorem traceBound {s a x y : ℤ} (seed : legal s a x y) : (s:ℝ)*|trace s x y| ≤ mag s a x y := by
  obtain ⟨_,_,_,_,_,_,hx,_,hy,hys⟩ := seed
  let Z : ℝ := 5209*(s:ℝ)+(bi s x y:ℝ)
  let W : ℝ := 75*(s:ℝ)-4*(y:ℝ)
  let R := Real.sqrt 5209
  have sq : R^2=5209 := Real.sq_sqrt (by norm_num)
  have zs : (s:ℝ) ≤ Z := by
    dsimp [Z,bi]
    push_cast
    have h1 : (x:ℝ)>0 := by exact_mod_cast hx
    have h2 : (y:ℝ)>0 := by exact_mod_cast hy
    have h3 : (s:ℝ)>(y:ℝ) := by exact_mod_cast hys
    linarith
  have w0 : 0≤W := by dsimp [W]; exact_mod_cast (show 0≤75*s-4*y by omega)
  have rs : 0≤R := Real.sqrt_nonneg _
  have D : (s:ℝ) ≤ Z+R*W := by linarith [mul_nonneg rs w0]
  have s0 : (0:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 0≤ s by omega)
  have id : mag s a x y=|(Z-R*W)*(Z+R*W)| := by
    unfold mag
    congr 1
    calc
      _ = Z^2-5209*W^2 := by dsimp [Z,W]; exact_mod_cast (normId s a x y).symm
      _ = _ := by linear_combination W^2*sq
  rw [id,abs_mul,abs_of_nonneg (s0.trans D)]
  change (s:ℝ)*|Z-R*W| ≤ |Z-R*W| *(Z+R*W)
  simpa [mul_comm] using mul_le_mul_of_nonneg_right D (abs_nonneg (Z-R*W))

theorem separation (θ K : ℝ) (C : ℕ) (one : 1≤|θ|)
    (irr : ∀ x y : ℤ, (x:ℝ)+θ*(y:ℝ)=0 → x=0 ∧ y=0) :
    ∃ N : ℕ, ∀ H x y : ℤ, (N:ℤ)≤H → |x|≤C → (H:ℝ)*|(x:ℝ)+θ*(y:ℝ)| ≤ K → x=0 ∧ y=0 := by
  classical
  let box := Finset.Icc (-(C:ℤ)-1) ((C:ℤ)+1)
  let pairs := box ×ˢ box
  let f (p : ℤ × ℤ) : ℕ := ⌊K/|(p.1:ℝ)+θ*(p.2:ℝ)|⌋₊+1
  obtain ⟨m,hm⟩ := exists_nat_gt K
  refine ⟨max (pairs.sup f) (m+1),?_⟩
  intro H x y hN bx e
  have pos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hmH : (m:ℝ) ≤ (H:ℝ) := by exact_mod_cast (show (m:ℤ)≤H by omega)
  have litt : |(x:ℝ)+θ*(y:ℝ)|≤1 := by
    apply (le_of_mul_le_mul_left _ pos)
    linarith
  have yb := (abs_sub ((x:ℝ)+θ*(y:ℝ)) (x:ℝ)).trans (add_le_add litt (show |(x:ℝ)|≤(C:ℝ) by exact_mod_cast bx))
  rw [add_sub_cancel_left,abs_mul] at yb
  have by' : |y| ≤ (C:ℤ)+1 := by
    have yy := mul_le_mul_of_nonneg_right one (abs_nonneg (y:ℝ))
    have rr : |(y:ℝ)|≤(C:ℝ)+1 := by linarith
    exact_mod_cast rr
  have hit : (x,y) ∈ pairs := by
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr <;> have h1 := abs_le.mp bx <;> have h2 := abs_le.mp by' <;> omega
  have fH : (f (x,y):ℤ) ≤ H := (Int.ofNat_le.mpr (Finset.le_sup hit)).trans (by omega)
  apply irr
  by_contra nz
  have hi := (le_div_iff₀ (abs_pos.mpr nz)).mpr e
  have lo := Nat.lt_floor_add_one (K/|(x:ℝ)+θ*(y:ℝ)|)
  have bf : (f (x,y):ℝ) ≤ (H:ℝ) := by exact_mod_cast fH
  dsimp only [f] at bf
  push_cast at bf
  linarith

theorem uniqueSites (K : ℝ) (C : ℕ) : ∃ N : ℕ, ∀ s a x y a' x' y' : ℤ,
    (N:ℤ)≤ s → legal s a x y → legal s a' x' y' → |bi s x y|≤C → |bi s x' y'|≤C →
    mag s a x y ≤ K → mag s a' x' y' ≤ K → x=x' ∧ y=y' := by
  let R := Real.sqrt 5209
  have ir : Irrational R := by dsimp [R]; norm_num
  have no (u v : ℤ) (e : (u:ℝ)+(4*R)*(v:ℝ)=0) : u=0 ∧ v=0 := by
    by_cases z : v=0
    · subst v; simpa using e
    · exfalso
      apply (irrational_iff_ne_rational _).mp (ir.natCast_mul (m:=4) (by decide)) (-u) v z
      apply (eq_div_iff (by exact_mod_cast z)).mpr
      push_cast; linarith
  have pos : 0≤R := Real.sqrt_nonneg _
  have sq : R^2=5209 := Real.sq_sqrt (by norm_num)
  obtain ⟨N,sep⟩ := separation (4*R) (2*K) (2*C)
    (by rw [abs_of_nonneg (by positivity)]; nlinarith) no
  refine ⟨N,?_⟩
  intro s a x y a' x' y' hs ok ok' hb hb' e e'
  let u := bi s x y - bi s x' y'
  let v := y-y'
  have bb : |u| ≤ (2*C:ℕ) := by
    have hh := (abs_sub (bi s x y) (bi s x' y')).trans (add_le_add hb hb')
    dsimp only [u]; push_cast; omega
  have s0 : (0:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 0≤ s by omega)
  have delta : (u:ℝ)+(4*R)*(v:ℝ)=trace s x y-trace s x' y' := by dsimp [trace,u,v,R]; push_cast; ring
  have tri := mul_le_mul_of_nonneg_left (abs_sub (trace s x y) (trace s x' y')) s0
  rw [mul_add] at tri
  have t1 := (traceBound ok).trans e
  have t2 := (traceBound ok').trans e'
  obtain ⟨eu,ev⟩ := sep s u v hs bb (by rw [delta]; linarith)
  dsimp [u,bi] at eu; dsimp [v] at ev
  constructor <;> omega

theorem uniqueCanonical (K : ℝ) (C : ℕ) : ∃ N : ℕ, ∀ s a x y a' x' y' : ℤ,
    (N:ℤ) ≤ s → legal s a x y → legal s a' x' y' → |bi s x y|≤C → |bi s x' y'|≤C →
    mag s a x y ≤ K → mag s a' x' y' ≤ K → |di s a y| ≤ 8 → |di s a' y'| ≤ 8 →
    ∀ r : ℝ, canonicalLoss r s a x y=canonicalLoss r s a' x' y' := by
  obtain ⟨N,sep⟩ := uniqueSites K C
  refine ⟨N,?_⟩
  intro s a x y a' x' y' big ok ok' hb hb' hm hm' dh dh' r
  obtain ⟨rfl,rfl⟩ := sep s a x y a' x' y' big ok ok' hb hb' hm hm'
  obtain ⟨v,hv⟩ := ok.2.1
  obtain ⟨v',hv'⟩ := ok'.2.1
  have same : di s a y=di s a' y ∨ di s a y= -(di s a' y) := by
    rw [abs_le] at dh dh'
    unfold di at *
    omega
  have ck : ki s a x y=ki s a' x y := by
    unfold ki
    rcases same with eq|eq <;> rw [eq] <;> ring
  unfold canonicalLoss
  rw [ck]





def oriented (s a x y : ℤ) : Prop := a<x ∧ 2*x<s+a ∧ 2*a<s ∧ s-a<y

noncomputable def publicBudget (S t z : ℕ) : ℕ :=
  if hb : 0<S-2 then Mesh.fixedBudget (S-2) hb t z else 0

theorem publicBudget_width {b : ℕ} (hb : 0<b) : publicBudget (b+2)=Mesh.fixedBudget b hb := by
  funext t z; simp only [publicBudget,Nat.add_sub_cancel,dif_pos hb]

theorem publicBudget_physical {b : ℕ} (hb : 0<b) : physicalQ b (publicBudget (b+2)) := by
  rw [publicBudget_width hb]; exact Mesh.gridPrice_physical b hb

noncomputable def trueLoss (b t z : ℕ) :=
  let s : ℝ := (b+2:ℕ)
  let r : ℝ := ((2*t+z-3:ℕ):ℝ)
  ((publicBudget (b+2) t z:ℝ)-4)/r-((s-1)^2-dens*s^2)

theorem allRealizedUpper {b t z : ℕ} (hb : 0<b) (ht : 2 ≤ t) {a x y : ℤ}
    (seed : legal (b+2:ℕ) a x y) (direction : oriented (b+2:ℕ) a x y)
    :
    trueLoss b t z  ≤  canonicalLoss ((2*t+z-3:ℕ):ℝ) (b+2:ℕ) a x y := by
  let s : ℤ := (b+2:ℕ)
  let r : ℝ := ((2*t+z-3:ℕ):ℝ)
  change legal s a x y at seed
  change oriented s a x y at direction
  obtain ⟨⟨s0,es⟩,⟨a0,ea⟩,⟨x0,ex⟩,⟨y0,ey⟩,ap,as',xp,xs,yp,ys⟩ := seed
  obtain ⟨ax,half,ah,lay⟩ := direction
  have idS : ((b+1+1:ℕ):ℤ)=s := rfl
  let p : AnaLayout (b+1+1) := {
    A := a, X := x, Y := y, U := (s+x)/2, V := s/2, M := (s+a)/2, L := y/2,
    horiz := by rw [idS]; omega
    vert := by rw [idS]; omega
    mixX := by rw [idS]; omega
    mixY := by omega }
  let E := canonicalLoss r s a x y
  have rr : 1  ≤  r := by dsimp [r]; exact_mod_cast (show 1 ≤ 2*t+z-3 by omega)
  have uval : (p.U:ℝ)=((s:ℝ)+(x:ℝ))/2 := by
    have h : 2*p.U=s+x := by change 2*((s+x)/2)=s+x; omega
    have o : (2:ℝ)*(p.U:ℝ)=(s:ℝ)+(x:ℝ) := by exact_mod_cast h
    linarith
  have vval : (p.V:ℝ)=(s:ℝ)/2 := by
    have h : 2*p.V=s := by change 2*(s/2)=s; omega
    have o : (2:ℝ)*(p.V:ℝ)=(s:ℝ) := by exact_mod_cast h
    linarith
  have diff : ((ki s a x y:ℤ):ℝ)= 64*(((x:ℝ)*y+((s:ℝ)-x)*s/4)-
      ((a:ℝ)*(s-a)+((s:ℝ)-x)*(s-y)+((s:ℝ)-a)*y/4)) := by
    dsimp only [ki,di]; push_cast; ring
  let P := (x:ℝ)*y+((s:ℝ)-x)*s/4
  let M := (a:ℝ)*(s-a)+((s:ℝ)-x)*(s-y)+((s:ℝ)-a)*y/4
  have dim : ((b+1:ℕ):ℝ)+1=(s:ℝ) := by dsimp [s]; push_cast; ring
  have pos : P ≤ (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧
      P ≤ (p.X:ℝ)*p.Y+(((b+1:ℕ):ℝ)+1-p.U)*(((b+1:ℕ):ℝ)+1-p.V) := by
    rw [uval,vval,dim]; dsimp only [p,P]; constructor <;> apply le_of_eq <;> ring
  have mix : M ≤ (p.A:ℝ)*(((b+1:ℕ):ℝ)+1-p.A)+(((b+1:ℕ):ℝ)+1-p.X)*(((b+1:ℕ):ℝ)+1-p.Y)+(((b+1:ℕ):ℝ)+1-p.A)*p.Y/4 := by
    rw [dim]
  have ok := Mesh.weightUpper (z:=z) hb ht p pos mix
  have jeq : (ki s a x y:ℝ)/64=P-M := by dsimp only [P,M]; linarith only [diff]
  have eform : E=dens*(s:ℝ)^2-P+max 0 (P-M-1/r) := by
    dsimp only [E,canonicalLoss]; rw [jeq]
  change (Mesh.fixedBudget b hb t z:ℝ) ≤ 4+r*((((b+2:ℕ):ℝ)-1)^2-P+max 0 (P-M-1/r)) at ok
  unfold trueLoss
  rw [publicBudget_width hb]
  change ((Mesh.fixedBudget b hb t z:ℝ)-4)/r-((((b+2:ℕ):ℝ)-1)^2-dens*(((b+2:ℕ):ℝ))^2)  ≤  E
  rw [eform,sub_le_iff_le_add]
  apply (div_le_iff₀ (by linarith : 0<r)).mpr
  rw [show (s:ℝ)=((b+2:ℕ):ℝ) by dsimp only [s]; norm_cast]
  linarith only [ok]

theorem eventualOrientation {s a x y : ℤ} (seed : legal s a x y)
    (wide : 100*(|(bi s x y:ℝ)|+|(di s a y:ℝ)|+mag s a x y+1)  ≤  (s:ℝ)) : oriented s a x y := by
  have tr := traceBound seed
  obtain ⟨_,_,_,_,_,_,_,_,py,ys⟩ := seed
  have sp : 1 ≤ (s:ℝ) := by exact_mod_cast (show (1:ℤ) ≤  s by omega)
  have w0 : 0  ≤  75*(s:ℝ)-4*(y:ℝ) := by exact_mod_cast (show (0:ℤ) ≤ 75*s-4*y by omega)
  have trB : |trace s x y|  ≤  mag s a x y := by
    linarith only [tr,mul_le_mul_of_nonneg_right sp (abs_nonneg (trace s x y))]
  have r0 := Real.sqrt_nonneg (5209:ℝ)
  have sq : (Real.sqrt 5209)^2=5209 := Real.sq_sqrt (by norm_num)
  have rl : 7217/100  ≤  Real.sqrt 5209 := by nlinarith
  have ru : Real.sqrt 5209  ≤  7218/100 := by nlinarith
  have ew := abs_le.mp trB
  dsimp only [trace] at ew
  have bnd := abs_le.mp (le_refl |(bi s x y:ℝ)|)
  have dnd := abs_le.mp (le_refl |(di s a y:ℝ)|)
  have bz : (bi s x y:ℝ)=384*(x:ℝ)+148*(y:ℝ)-304*(s:ℝ) := by dsimp [bi]; push_cast; rfl
  have dz : (di s a y:ℝ)=8*(a:ℝ)-4*(s:ℝ)+(y:ℝ) := by dsimp [di]; push_cast; rfl
  have pos := abs_nonneg (bi s x y:ℝ)
  have pos' := abs_nonneg (di s a y:ℝ)
  have posM : 0 ≤ mag s a x y := abs_nonneg _
  have lo := mul_le_mul_of_nonneg_right rl w0
  have hi := mul_le_mul_of_nonneg_right ru w0
  have lower : 69/100*(s:ℝ) < (y:ℝ) := by linarith
  have upper : (y:ℝ)<72/100*(s:ℝ) := by linarith
  have ar : 40/100*(s:ℝ)<(a:ℝ) ∧ (a:ℝ)<43/100*(s:ℝ) := by constructor <;> linarith
  have xr : 50/100*(s:ℝ)<(x:ℝ) ∧ (x:ℝ)<54/100*(s:ℝ) := by constructor <;> linarith
  unfold oriented
  exact ⟨by exact_mod_cast (show (a:ℝ)<(x:ℝ) by linarith),
    by exact_mod_cast (show 2*(x:ℝ)<(s:ℝ)+(a:ℝ) by linarith),
    by exact_mod_cast (show 2*(a:ℝ)<(s:ℝ) by linarith),
    by exact_mod_cast (show (s:ℝ)-(a:ℝ)<(y:ℝ) by linarith)⟩

theorem allRecurrentPhysicalUpper {s a x y : ℤ} (seed : legal s a x y)
    (t z : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hp : 0<δ) (N : ℕ) :
    ∃ b : ℕ, 0<b ∧ N ≤ b+2 ∧ trueLoss b t z <
       value ((2*t+z-3:ℕ):ℝ) (bi s x y) (di s a y) (ki s a x y)+δ := by
  let r : ℝ := ((2*t+z-3:ℕ):ℝ)
  let bound := boundK (bi s x y) (di s a y) (ki s a x y)
  let cut := 100*(|(bi s x y:ℝ)|+|(di s a y:ℝ)|+mag s a x y+1)
  obtain ⟨m,hm⟩ := exists_nat_gt (bound/δ)
  obtain ⟨q,hq⟩ := exists_nat_gt cut
  obtain ⟨S,A,X,Y,wide,good,bEq,dEq,kEq⟩ := unboundedOrbit seed (max (max N m) (max q 3))
  obtain ⟨_,_,_,_,ap,as',_,_,_,_⟩ := seed
  have eqmag : mag S A X Y=mag s a x y := by unfold mag; rw [bEq,kEq,dEq]
  have qS : (q:ℝ) ≤ (S:ℝ) := by exact_mod_cast (show (q:ℤ) ≤ S by omega)
  have dir := eventualOrientation good (by rw [bEq,dEq,eqmag]; exact hq.le.trans qS)
  have positive : (0:ℝ)<(S:ℝ) := by exact_mod_cast (show (0:ℤ)<S by omega)
  have bS : ∃ b : ℕ, 0<b ∧ N ≤ b+2 ∧ ((b+2:ℕ):ℤ)=S := by
    refine ⟨S.toNat-2,by omega,by omega,by omega⟩
  obtain ⟨b,bp,bn,bid⟩ := bS
  have uc := allRealizedUpper (b:=b) (z:=z) bp ht (bid.symm ▸ good) (bid.symm ▸ dir)
  rw [bid] at uc
  have est := lossBound good r
  rw [bEq,kEq,dEq] at est
  have mS : (m:ℝ)  ≤  (S:ℝ) := by exact_mod_cast (show (m:ℤ) ≤ S by omega)
  have bd := (div_lt_iff₀ hp).mp (hm.trans_le mS)
  have touch := lt_of_mul_lt_mul_left (est.trans_lt (by simpa only [mul_comm] using bd)) positive.le
  refine ⟨b,bp,bn,?_⟩
  change trueLoss b t z  ≤  canonicalLoss r S A X Y at uc
  change trueLoss b t z < value r (bi s x y) (di s a y) (ki s a x y)+δ
  linarith [(abs_lt.mp touch).2]




theorem normNonzero {s a x y : ℤ} (seed : legal s a x y) : 1 ≤ mag s a x y := by
  obtain ⟨_,_,_,_,_,_,hx,_,hy,sy⟩ := seed
  let W := 75*s-4*y
  let Z := 5209*s+bi s x y
  let m := (bi s x y)^2+83344*(ki s a x y-(di s a y)^2)
  have eqn : Z^2-5209*W^2=m := normId s a x y
  have wp : 0<W := by dsimp [W]; omega
  have zp : 0<Z := by dsimp [Z,bi]; omega
  have nz : m ≠ 0 := by
    intro z
    rw [z] at eqn
    have eqo : (Z:ℝ)^2-5209*(W:ℝ)^2=0 := by exact_mod_cast eqn
    have rr : (Real.sqrt 5209)^2=5209 := Real.sq_sqrt (by norm_num)
    have rr0 := Real.sqrt_nonneg (5209:ℝ)
    have wpos : 0<(W:ℝ) := by exact_mod_cast wp
    have zpos : 0<(Z:ℝ) := by exact_mod_cast zp
    have eq : (Z:ℝ)^2=(Real.sqrt 5209*(W:ℝ))^2 := by rw [mul_pow,rr]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with equal|neg
    · have irrational : Irrational (Real.sqrt 5209) := by norm_num
      exact (irrational_iff_ne_rational _).mp irrational Z W wp.ne' ((eq_div_iff (by exact_mod_cast wp.ne')).mpr equal.symm)
    · have p := mul_nonneg rr0 wpos.le
      linarith
  have eq : mag s a x y=|(m:ℝ)| := by dsimp [mag,m]; push_cast; rfl
  rw [eq]
  exact_mod_cast (show 1 ≤ |m| by rw [le_abs]; omega)

theorem indexCharges {s a x y : ℤ} (seed : legal s a x y) :
    mag s a x y ≤ boundK (bi s x y) (di s a y) (ki s a x y) ∧
    |(bi s x y:ℝ)| ≤ boundK (bi s x y) (di s a y) (ki s a x y) := by
  have n := normNonzero seed
  let m := mag s a x y
  let b := |(bi s x y:ℝ)|
  change m ≤ m*(m+4*b) ∧ b ≤ m*(m+4*b)
  have p : 0 ≤ b := abs_nonneg _
  have m1 : 1 ≤ m := n
  have e := mul_le_mul_of_nonneg_right m1 (show 0 ≤ m+4*b by linarith)
  constructor <;> linarith



def candidate (r u : ℝ) : Prop :=
  ∃ s a x y : ℤ, legal s a x y ∧ |(di s a y : ℝ)| ≤ 8 ∧
    u=value r (bi s x y) (di s a y) (ki s a x y)

def hits (loss : ℤ → ℝ) (u : ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∀ N : ℕ, ∃ S : ℤ, (N:ℤ)≤S ∧ |loss S-u|<δ

def lowerNormal (r : ℝ) (loss : ℤ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ K : ℝ, ∃ N : ℕ, ∀ S : ℤ, (N:ℤ)≤S → loss S≤B →
    ∃ a x y : ℤ, legal S a x y ∧ |(di S a y : ℝ)| ≤ 8 ∧
      boundK (bi S x y) (di S a y) (ki S a x y) ≤ K ∧ loss S=canonicalLoss r S a x y

def upperNormal (r : ℝ) (loss : ℤ → ℝ) : Prop :=
  ∀ s a x y : ℤ, legal s a x y → |(di s a y : ℝ)| ≤ 8 → ∃ N : ℕ, ∀ S A X Y : ℤ,
    (N:ℤ)≤S → legal S A X Y → bi S X Y=bi s x y → di S A Y=di s a y → ki S A X Y=ki s a x y →
      loss S=canonicalLoss r S A X Y

theorem recoverCandidates {r : ℝ} (hr : 1≤r) {loss : ℤ → ℝ}
    (lower : lowerNormal r loss) (upper : upperNormal r loss) (u : ℝ) :
    hits loss u ↔ candidate r u := by
  constructor
  · intro approached
    let vals := {v : ℝ | candidate r v ∧ v ≤ u+2}
    have fin : vals.Finite := by
      apply (finiteValues r (u+2) hr).subset
      rintro v ⟨⟨s,a,x,y,_,hd,eq⟩,cap⟩
      exact ⟨⟨_,_,_,hd,eq⟩,cap⟩
    suffices mem : u ∈ closure vals by
      rw [fin.isClosed.closure_eq] at mem
      exact mem.1
    apply Metric.mem_closure_iff.mpr
    intro ε he
    let δ := min (ε/3) 1
    have hp : 0<δ := lt_min (by positivity) (by norm_num)
    have hsmall : δ≤1 := min_le_right _ _
    have hε : δ≤ε/3 := min_le_left _ _
    obtain ⟨K,n,ok⟩ := lower (u+1)
    obtain ⟨m,hm⟩ := exists_nat_gt (K/δ)
    obtain ⟨S,wide,close⟩ := approached δ hp (max (max n m) 1)
    have size : (n:ℤ)≤S := by exact_mod_cast (show (n:ℤ)≤S by omega)
    obtain ⟨a,x,y,legal',hd,cost,eq⟩ := ok S size (by linarith [(abs_lt.mp close).2])
    let v := value r (bi S x y) (di S a y) (ki S a x y)
    have cnd : candidate r v := ⟨S,a,x,y,legal',hd,rfl⟩
    have raw := lossBound legal' r
    rw [←eq] at raw
    have error : |loss S-v|<δ := by
      have pos : (0:ℝ)<(S:ℝ) := by exact_mod_cast (show (0:ℤ)<S by omega)
      have big : (m:ℝ)≤(S:ℝ) := by exact_mod_cast (show (m:ℤ)≤S by omega)
      have ceiling := (div_lt_iff₀ hp).mp (hm.trans_le big)
      exact lt_of_mul_lt_mul_left ((raw.trans cost).trans_lt (by simpa only [mul_comm] using ceiling)) pos.le
    refine ⟨v,⟨cnd,?_⟩,?_⟩
    · linarith [(abs_lt.mp error).1,(abs_lt.mp close).2]
    · rw [Real.dist_eq]
      have h := abs_sub_le u (loss S) v
      rw [abs_sub_comm u (loss S)] at h
      linarith
  · rintro ⟨s,a,x,y,ok,hd,rfl⟩ δ hp N
    obtain ⟨n,eq⟩ := upper s a x y ok hd
    let K := boundK (bi s x y) (di s a y) (ki s a x y)
    obtain ⟨m,hm⟩ := exists_nat_gt (K/δ)
    obtain ⟨S,A,X,Y,wide,valid,hb,dev,hk⟩ := unboundedOrbit ok (max (max N n) m)
    obtain ⟨_,_,_,_,a0,sa,_,_,_,_⟩ := ok
    have exactLoss := eq S A X Y (by omega) valid hb dev hk
    have estimate := lossBound valid r
    rw [←exactLoss,hb,dev,hk] at estimate
    refine ⟨S,by omega,?_⟩
    have pos : (0:ℝ)<(S:ℝ) := by exact_mod_cast (show (0:ℤ)<S by omega)
    have big : (m:ℝ)≤(S:ℝ) := by exact_mod_cast (show (m:ℤ)≤S by omega)
    have ceiling := (div_lt_iff₀ hp).mp (hm.trans_le big)
    exact lt_of_mul_lt_mul_left (estimate.trans_lt (by simpa only [mul_comm] using ceiling)) pos.le

noncomputable def publicLoss (t z : ℕ) (S : ℤ) : ℝ :=
  let r : ℝ := ((2*t+z-3:ℕ):ℝ)
  ((publicBudget S.toNat t z:ℝ)-4)/r-(((S:ℝ)-1)^2-dens*(S:ℝ)^2)

theorem sufficientFromNecessary (t z : ℕ) (ht : 2 ≤ t) :
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    lowerNormal r (publicLoss t z) → upperNormal r (publicLoss t z) := by
  intro r lower s a x y seed hd
  let L := boundK (bi s x y) (di s a y) (ki s a x y)
  let v := value r (bi s x y) (di s a y) (ki s a x y)
  obtain ⟨G,m,form⟩ := lower (v+L+1)
  let M := max G L
  let C := ⌈M⌉₊
  let cut : ℝ := 100*(|(bi s x y:ℝ)|+|(di s a y:ℝ)|+mag s a x y+1)
  obtain ⟨k,hk⟩ := exists_nat_gt cut
  obtain ⟨n,unique⟩ := uniqueCanonical M C
  refine ⟨max (max m n) (max k 3),?_⟩
  intro S A X Y big ok hb hdev hidx
  have km : (k:ℝ) ≤ (S:ℝ) := by exact_mod_cast (show (k:ℤ) ≤ S by omega)
  have s1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ S by omega)
  have sameMag : mag S A X Y=mag s a x y := by unfold mag; rw [hb,hdev,hidx]
  have dir := eventualOrientation ok (by rw [hb,hdev,sameMag]; exact hk.le.trans km)
  let b := S.toNat-2
  have dim : ((b+2:ℕ):ℤ)=S := by dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  have bound := allRealizedUpper (z:=z) bp ht (dim.symm ▸ ok) (dim.symm ▸ dir)
  rw [dim] at bound
  have same : publicLoss t z ((b+2:ℕ):ℤ)=trueLoss b t z := by simp only [publicLoss,trueLoss,Int.toNat_natCast,Int.cast_natCast]
  rw [dim] at same
  rw [←same] at bound
  change publicLoss t z S ≤ canonicalLoss r S A X Y at bound
  have est := lossBound ok r
  rw [hb,hdev,hidx] at est
  change (S:ℝ)*|canonicalLoss r S A X Y-v| ≤ L at est
  have one := mul_le_mul_of_nonneg_right s1 (abs_nonneg (canonicalLoss r S A X Y-v))
  have near : |canonicalLoss r S A X Y-v| ≤ L := by linarith only [est,one]
  obtain ⟨a',x',y',ok',hd',charge',exact'⟩ := form S (by omega) (by linarith [(abs_le.mp near).2])
  have old := indexCharges ok
  have new := indexCharges ok'
  have stable : boundK (bi S X Y) (di S A Y) (ki S A X Y)=L := by rw [hb,hdev,hidx]
  have oldMag := old.1.trans (stable.le.trans (le_max_right G L))
  have newMag := new.1.trans (charge'.trans (le_max_left G L))
  have upC : M ≤ (C:ℝ) := Nat.le_ceil _
  have oldCost : |(bi S X Y:ℝ)| ≤ (C:ℝ) := old.2.trans (stable.le.trans ((le_max_right G L).trans upC))
  have newCost : |(bi S x' y':ℝ)| ≤ (C:ℝ) := new.2.trans (charge'.trans ((le_max_left G L).trans upC))
  have od : |(di S A Y:ℝ)| ≤ 8 := by rw [hdev]; exact hd
  have eq := unique S A X Y a' x' y' (by omega) ok ok' (by exact_mod_cast oldCost)
    (by exact_mod_cast newCost) oldMag newMag (by exact_mod_cast od) (by exact_mod_cast hd') r
  exact exact'.trans eq.symm


theorem naturalCandidate (r u : ℝ) :
    let root := Real.sqrt 5209
    let h := (75-root)/4
    candidate r u ↔ ∃ s A X Y : Nat, Even s ∧ Even A ∧ Even X ∧ Even Y ∧
     0 < A ∧ A < s ∧ 0 < X ∧ X < s ∧ 0 < Y ∧ Y < s ∧
     let v : ℝ := s
     let a : ℝ := A
     let x : ℝ := X
     let y : ℝ := Y
     let b := 384*x+148*y-304*v
     let d := 8*a-4*v+y
     let j := (48*v*x-64*v^2+56*v*y-y^2+d^2)/64
     |d| ≤ 8 ∧ u = b^2/(1024*root)+(h-1/4)*d^2/48-
       (4*h-1)*j/3+max 0 (j-1/r) := by
  intro root h
  constructor
  · rintro ⟨s,a,x,y,⟨es,ea,ex,ey,ha,has,hx,hxs,hy,hys⟩,hd,eq⟩
    lift s to ℕ using (by omega)
    lift a to ℕ using (by omega)
    lift x to ℕ using (by omega)
    lift y to ℕ using (by omega)
    refine ⟨s,a,x,y,by exact_mod_cast es,by exact_mod_cast ea,by exact_mod_cast ex,by exact_mod_cast ey,
      by exact_mod_cast ha,by exact_mod_cast has,by exact_mod_cast hx,by exact_mod_cast hxs,
      by exact_mod_cast hy,by exact_mod_cast hys,?_,?_⟩
    · simpa only [di,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using hd
    · simpa only [value,bi,di,ki,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow] using eq
  · rintro ⟨s,a,x,y,es,ea,ex,ey,ha,has,hx,hxs,hy,hys,hd,eq⟩
    refine ⟨s,a,x,y,⟨by exact_mod_cast es,by exact_mod_cast ea,by exact_mod_cast ex,by exact_mod_cast ey,
      by exact_mod_cast ha,by exact_mod_cast has,by exact_mod_cast hx,by exact_mod_cast hxs,
      by exact_mod_cast hy,by exact_mod_cast hys⟩,?_,?_⟩
    · simpa only [di,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using hd
    · simpa only [value,bi,di,ki,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow] using eq

theorem naturalHits (t z : ℕ) (u : ℝ) :
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    let loss := fun S : ℕ => ((publicBudget S t z:ℝ)-4)/r-(((S:ℝ)-1)^2-dens*(S:ℝ)^2)
    hits (publicLoss t z) u ↔ ∀ δ : ℝ, 0<δ → ∀ N : ℕ, ∃ S : ℕ, max 3 N ≤ S ∧ |loss S-u|<δ := by
  intro r loss
  constructor
  · intro occurs δ hp N
    obtain ⟨S,big,ok⟩ := occurs δ hp (max 3 N)
    lift S to ℕ using (by omega)
    refine ⟨S,by exact_mod_cast big,?_⟩
    simpa only [publicLoss,loss,r,Int.toNat_natCast,Int.cast_natCast] using ok
  · intro occurs δ hp N
    obtain ⟨S,big,ok⟩ := occurs δ hp N
    refine ⟨S,by exact_mod_cast (show N≤S by omega),?_⟩
    simpa only [publicLoss,loss,r,Int.toNat_natCast,Int.cast_natCast] using ok

theorem reduceStatement
    (hNormal : ∀ t z : ℕ, 2≤t →
      let r : ℝ := ((2*t+z-3:ℕ):ℝ)
      lowerNormal r (publicLoss t z)) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let density : ℝ := (5209*Real.sqrt 5209-375203)/1536
∃ Q : Nat → Nat → Nat → Nat,
 (∀ b : Nat, 0 < b →
  let s : Nat := 2
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let X := Nat × Nat
  ∃ a full : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     ∀ t z : Nat, 2 ≤ t →
       let h : Nat := 3
       let spent := fun (f : C) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (q : Nat) =>
         ∃ (P : List (Fin 3) → X) (B : List (Fin 3) → List X),
           let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
           let path := fun (f : C) (y : Fin h → Fin 3) => ∀ i : Fin h,
             let u := P ((List.ofFn y).take i.val)
             y i = f u.1 u.2
           let legal := fun (f : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
             let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
             ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
               spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
           (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
           (∀ f : C, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
           ∀ (f g : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
             fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
       ∀ q : Nat, works q ↔ Q (b+2) t z ≤ q)) ∧
 (∀ t z : Nat, 2 ≤ t →
   let r : ℝ := ((2*t+z-3 : Nat) : ℝ)
   let root := Real.sqrt 5209
   let h := (75-root)/4
   let loss := fun S : Nat => ((Q S t z : ℝ)-4)/r-(((S : ℝ)-1)^2-density*(S : ℝ)^2)
   let recurs := fun u : ℝ => ∀ δ : ℝ, 0 < δ → ∀ N : Nat,
     ∃ S : Nat, max 3 N ≤ S ∧ |loss S-u| < δ
   (∀ B : ℝ, {u : ℝ | recurs u ∧ u ≤ B}.Finite) ∧
   ∀ u : ℝ, recurs u ↔ ∃ s A X Y : Nat, Even s ∧ Even A ∧ Even X ∧ Even Y ∧
     0 < A ∧ A < s ∧ 0 < X ∧ X < s ∧ 0 < Y ∧ Y < s ∧
     let v : ℝ := s
     let a : ℝ := A
     let x : ℝ := X
     let y : ℝ := Y
     let b := 384*x+148*y-304*v
     let d := 8*a-4*v+y
     let j := (48*v*x-64*v^2+56*v*y-y^2+d^2)/64
     |d| ≤ 8 ∧ u = b^2/(1024*root)+(h-1/4)*d^2/48-
       (4*h-1)*j/3+max 0 (j-1/r))) := by
  refine ⟨publicBudget,fun _ hb => publicBudget_physical hb,?_⟩
  intro t z ht r root h loss recurs
  have hr : 1≤r := by dsimp only [r]; exact_mod_cast (show 1≤2*t+z-3 by omega)
  have lo := hNormal t z ht
  have hi := sufficientFromNecessary t z ht lo
  have rel (u : ℝ) : recurs u ↔ candidate r u :=
    (naturalHits t z u).symm.trans (recoverCandidates hr lo hi u)
  constructor
  · intro B
    apply (finiteValues r B hr).subset
    rintro u ⟨member,bu⟩
    obtain ⟨s,a,x,y,_,hd,eq⟩ := (rel u).mp member
    exact ⟨⟨_,_,_,hd,eq⟩,bu⟩
  · intro u
    exact (rel u).trans (naturalCandidate r u)

end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645_aux

namespace Leaf

theorem positiveSupport {h : ℕ} {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin h → Bool) :
    (yesSites site y).Nonempty ↔ ∃ i, y i = true := by simp [yesSites,Finset.Nonempty]

theorem negativeSupport {h : ℕ} {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin h → Bool) :
    (noSites site y).Nonempty ↔ ∃ i, y i = false := by simp [noSites,Finset.Nonempty]

theorem innerHistory {h : ℕ} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    {s t : List Bool → X} {y : Fin h → Bool}
    (pos : ∀ i, y i=true → query s y i ≤ query t y i)
    (neg : ∀ i, y i=false → query t y i ≤ query s y i) :
    (compatible t y → compatible s y) ∧ uncertain t y ⊆ uncertain s y ∧ tip t y ≤ tip s y := by
  classical
  have low : lower (yesSites s y) ⊆ lower (yesSites t y) := by
    intro x hx
    obtain ⟨p,hp,xp⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,query t y i,Finset.mem_image_of_mem _ hi,
      xp.trans (pos _ (Finset.mem_filter.mp hi).2)⟩
  have hi : upper (noSites t y) ⊆ upper (noSites s y) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨p,hp,px⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hx).2 ⟨query t y i,Finset.mem_image_of_mem _ hi,
      (neg _ (Finset.mem_filter.mp hi).2).trans px⟩
  have free : uncertain t y ⊆ uncertain s y := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hi (Finset.mem_sdiff.mp hx).1,fun m => (Finset.mem_sdiff.mp hx).2 (low m)⟩
  refine ⟨fun cc => low.trans (cc.trans hi),free,?_⟩
  simp only [tip,positiveSupport,negativeSupport]
  by_cases e : uncertain s y=∅
  · have f : uncertain t y=∅ := Finset.subset_empty.mp (e ▸ free)
    simp [e,f]
  · by_cases m : (∃ i, y i=true) ∧ (∃ i, y i=false)
    · simp [m]
    · simp only [e,m,or_false,ite_false]
      split <;> decide

def changeRoot {X : Type*} (s : List Bool → X) (p : X) : List Bool → X
  | [] => p
  | b :: bs => s (b :: bs)

theorem queryChangeRoot {h : ℕ} {X : Type*} (s : List Bool → X) (p : X) (y : Fin h → Bool) (i : Fin h) :
    query (changeRoot s p) y i = if i.val=0 then p else query s y i := by
  by_cases hi : i.val=0
  · simp [query,hi,changeRoot]
  · have hn : (List.ofFn y).take i.val ≠ [] := by
      intro e
      have len := congrArg List.length e
      simp only [List.length_take,List.length_ofFn,Nat.min_eq_left i.isLt.le,List.length_nil] at len
      exact hi len
    simp only [query,hi,ite_false]
    cases e : (List.ofFn y).take i.val with
    | nil => exact False.elim (hn e)
    | cons b bs => rfl

theorem liftFirstYes {h r B : ℕ} {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    {s : List Bool → X} {p : X} (up : s [] ≤ p)
    (budget : ∀ y : Fin (h+1) → Bool, compatible s y → h+1+r*(uncertain s y).card+tip s y ≤ B) :
    ∀ y : Fin (h+1) → Bool, y 0=true → compatible (changeRoot s p) y →
      h+1+r*(uncertain (changeRoot s p) y).card+tip (changeRoot s p) y ≤ B := by
  intro y yes compat
  have unchanged {i : Fin (h+1)} (n : i.val≠0) : query (changeRoot s p) y i=query s y i := by
    rw [queryChangeRoot,if_neg n]
  obtain ⟨old,free,tipB⟩ := innerHistory (s:=s) (t:=changeRoot s p) (y:=y) (by
    intro i _
    by_cases z : i.val=0
    · simpa [queryChangeRoot,query,z,changeRoot] using up
    · rw [unchanged z]) (by
    intro i no
    have n : i.val≠0 := by
      intro z
      have eq : i=0 := Fin.ext z
      simp only [eq,yes] at no
      contradiction
    rw [unchanged n])
  exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left r (Finset.card_le_card free)) _) tipB).trans
    (budget y (old compat))

end Leaf

end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645_aux
namespace Leaf

theorem axisFees {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    let f (l : List Bool) := (s l).swap
    (compatible f y ↔ compatible s y) ∧ (uncertain f y).card=(uncertain s y).card ∧ tip f y=tip s y := by
  classical
  let e : AnaGrid n ≃o AnaGrid n := OrderIso.prodComm
  let f (l : List Bool) := e (s l)
  change (compatible f y ↔ compatible s y) ∧ (uncertain f y).card=(uncertain s y).card ∧ tip f y=tip s y
  have low (x : AnaGrid n) : e x ∈ lower (yesSites f y) ↔ x ∈ lower (yesSites s y) := by
    simp [lower,yesSites,query,f]
  have high (x : AnaGrid n) : e x ∈ upper (noSites f y) ↔ x ∈ upper (noSites s y) := by
    simp [upper,noSites,query,f]
  have eq : uncertain f y = (uncertain s y).image e := by
    ext v
    obtain ⟨x,rfl⟩ := e.surjective v
    simp [uncertain,low,high,e.injective.eq_iff]
  constructor
  · constructor
    · intro C x hx
      exact (high x).mp (C ((low x).mpr hx))
    · intro C x hx
      obtain ⟨v,rfl⟩ := e.surjective x
      exact (high v).mpr (C ((low v).mp hx))
  · refine ⟨by rw [eq,Finset.card_image_of_injective _ e.injective],?_⟩
    simp [tip,eq,positiveSupport,negativeSupport]

theorem smallHalfToDiagonal {n k r B : ℕ} (s : List Bool → AnaGrid n)
    (small : (s []).1.val+(s []).2.val+2 ≤ n+1)
    (budget : ∀ y : Fin (k+1) → Bool, compatible s y → k+1+r*(uncertain s y).card+tip s y ≤ B) :
    ∃ (a : Fin n) (f : List Bool → AnaGrid n),
      2*(a.val+1) ≤ n+1 ∧ f []=(a,a.rev) ∧
      ∀ y : Fin (k+1) → Bool, y 0=true → compatible f y → k+1+r*(uncertain f y).card+tip f y ≤ B := by
  have ordered (S : List Bool → AnaGrid n) (ord : (S []).1 ≤ (S []).2)
      (lt : (S []).1.val+(S []).2.val+2 ≤ n+1)
      (bound : ∀ y : Fin (k+1) → Bool, compatible S y → k+1+r*(uncertain S y).card+tip S y ≤ B) :
      ∃ (a : Fin n) (f : List Bool → AnaGrid n), 2*(a.val+1) ≤ n+1 ∧ f []=(a,a.rev) ∧
        ∀ y : Fin (k+1) → Bool, y 0=true → compatible f y → k+1+r*(uncertain f y).card+tip f y ≤ B := by
    let a := (S []).1
    have less : (S []).1.val ≤ (S []).2.val := ord
    have up : S [] ≤ (a,a.rev) := by
      refine ⟨le_rfl,?_⟩
      change (S []).2.val ≤ n-((S []).1.val+1)
      omega
    exact ⟨a,changeRoot S (a,a.rev),by dsimp [a]; omega,rfl,liftFirstYes up bound⟩
  rcases le_total (s []).1 (s []).2 with ord|ord
  · exact ordered s ord small budget
  · let f (l : List Bool) := (s l).swap
    apply ordered f ord (by dsimp [f]; omega)
    intro y compat
    obtain ⟨cc,sz,tip⟩ := axisFees s y
    change compatible (fun l => (s l).swap) y at compat
    change k+1+r*(uncertain (fun l => (s l).swap) y).card+Leaf.tip (fun l => (s l).swap) y ≤ B
    rw [sz,tip]
    exact budget y (cc.mp compat)

end Leaf
end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645_aux

def revSite {n : ℕ} (s : List Bool → AnaGrid n) (hist : List Bool) : AnaGrid n :=
  anaDual (s (hist.map Bool.not))

theorem revSite_query {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) (i : Fin h) :
    Leaf.query (revSite s) y i = anaDual (Leaf.query s (fun j => !(y j)) i) := by
  simp [Leaf.query, revSite, List.map_take, List.map_ofFn, Function.comp_def]

theorem revSite_yes {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    Leaf.yesSites (revSite s) y = (Leaf.noSites s (fun j => !(y j))).image anaDual := by
  classical
  ext x
  simp [Leaf.yesSites, Leaf.noSites, Finset.image_image, Function.comp_def, revSite_query]

theorem revSite_no {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    Leaf.noSites (revSite s) y = (Leaf.yesSites s (fun j => !(y j))).image anaDual := by
  classical
  ext x
  simp [Leaf.yesSites, Leaf.noSites, Finset.image_image, Function.comp_def, revSite_query]

private theorem leaf_sep {n : ℕ} (yes no : Finset (AnaGrid n)) :
    Leaf.lower yes ⊆ Leaf.upper no ↔ ∀ a ∈ yes, ∀ b ∈ no, ¬ b ≤ a := by
  classical
  constructor
  · intro hs a ha b hb hba
    have aa : a ∈ Leaf.lower yes := by
      simpa only [Leaf.lower, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show ∃ z ∈ yes, a ≤ z from ⟨a,ha,le_rfl⟩)
    have sep := hs aa
    simp only [Leaf.upper, Finset.mem_filter, Finset.mem_univ, true_and] at sep
    exact sep ⟨b,hb,hba⟩
  · intro hs x hx
    simp only [Leaf.lower, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨a,ha,hxa⟩ := hx
    simp only [Leaf.upper, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨b,hb,hbx⟩
    exact hs _ ha _ hb (hbx.trans hxa)

theorem revSite_compatible {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    Leaf.compatible (revSite s) y ↔ Leaf.compatible s (fun j => !(y j)) := by
  classical
  simp only [Leaf.compatible, revSite_yes, revSite_no, leaf_sep]
  constructor
  · intro hv a ha b hb hba
    exact hv _ (Finset.mem_image_of_mem _ hb) _ (Finset.mem_image_of_mem _ ha)
      ((anaDualLe _ _).mpr hba)
  · intro hv a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    intro h
    exact hv _ hz _ hx ((anaDualLe _ _).mp h)

theorem revSite_uncertain_card {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    (Leaf.uncertain (revSite s) y).card = (Leaf.uncertain s (fun j => !(y j))).card := by
  change (anaFree (Leaf.yesSites (revSite s) y) (Leaf.noSites (revSite s) y)).card = _
  rw [revSite_yes,revSite_no]
  exact anaDualCard _ _

theorem revSite_tip {n h : ℕ} (s : List Bool → AnaGrid n) (y : Fin h → Bool) :
    Leaf.tip (revSite s) y = Leaf.tip s (fun j => !(y j)) := by
  classical
  simp only [Leaf.tip, ← Finset.card_eq_zero, revSite_uncertain_card, revSite_yes, revSite_no,
    Finset.image_nonempty]
  simp only [and_comm]

namespace Leaf

theorem weightedRoot {n k r B : ℕ} (s : List Bool → AnaGrid n)
    (budget : ∀ y : Fin (k+1) → Bool, compatible s y → k+1+r*(uncertain s y).card+tip s y ≤ B) :
    ∃ (a : Fin n) (f : List Bool → AnaGrid n),
      2*(a.val+1) ≤ n+1 ∧ f []=(a,a.rev) ∧
      ∀ y : Fin (k+1) → Bool, y 0=true → compatible f y → k+1+r*(uncertain f y).card+tip f y ≤ B := by
  by_cases light : (s []).1.val + (s []).2.val+2 ≤ n+1
  · exact smallHalfToDiagonal s light budget
  · apply smallHalfToDiagonal (revSite s)
    · change n-((s []).2.val+1)+(n-((s []).1.val+1))+2 ≤ n+1
      have one := (s []).1.isLt
      have two := (s []).2.isLt
      omega
    · intro y compatible
      rw [revSite_uncertain_card,revSite_tip]
      exact budget _ ((revSite_compatible s y).mp compatible)

end Leaf

namespace Mesh

theorem physicalOptimalHalf {b t z : ℕ} (hb : 0<b) (ht : 2≤t) :
    ∃ (a : Fin (b+1)) (f : List Bool → AnaGrid (b+1)), 2*(a.val+1) ≤ b+1+1 ∧ f []=(a,a.rev) ∧
      ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
        3+(2*t+z-3)*(Leaf.uncertain f y).card+Leaf.tip f y ≤ fixedBudget b hb t z := by
  obtain ⟨P,ok⟩ := (fixedBudget_spec b hb t z (fixedBudget b hb t z) ht).mpr le_rfl
  have works := ((meshFixed b 3 P t z (fixedBudget b hb t z)).mp ok).2
  have bound := ((Leaf.fixedExact (small b) (large b) smallest largest bAt fAt sepAt t z _ ht
    (by decide : 0<3) (decodeSite b P)).mp works).2
  exact Leaf.weightedRoot (k:=2) (decodeSite b P) bound

end Mesh
end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645.Geometry
noncomputable def polCubic (y : ℝ) := -1/12+13*y/8-75*y^2/64+y^3/48
noncomputable def polSecond (y : ℝ) := 4/3-7*y/6+y^2/48
noncomputable def polBalance (a y : ℝ) := 1+4*a/3-4*a^2/3-y-a*y/3
noncomputable def polYY (x y : ℝ) := x*y+(1-x)/4
noncomputable def polYN (a x y : ℝ) := a*(1-a)+(1-x)*(1-y)+(1-a)*y/4

theorem polPointwise (h y : ℝ) (hh : 2*h^2-75*h+52=0) (h₁ : h ≤ 1) (hy : y ≤ 1) :
    polCubic y ≤ polCubic h := by
  have Δ : polCubic h - polCubic y = (y-h)^2 * (75/64-(y+2*h)/48) := by
    unfold polCubic
    linear_combination (h-y)/32 * hh
  have pos : 0 ≤ 75/64-(y+2*h)/48 := by linarith
  linarith [mul_nonneg (sq_nonneg (y-h)) pos]

theorem polOpening (a x y : ℝ) (hy : 1/4 ≤ y) (hy' : y ≤ 1) :
    min (polYY x y) (polYN a x y) ≤ polCubic y := by
  have bal : polYY (polBalance a y) y = polYN a (polBalance a y) y := by
    unfold polYY polYN polBalance
    ring
  have upper : min (polYY x y) (polYN a x y) ≤ polYY (polBalance a y) y := by
    rcases le_total x (polBalance a y) with le | le
    · apply (min_le_left _ _).trans
      unfold polYY
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hy)]
    · apply (min_le_right _ _).trans
      rw [bal]
      unfold polYN
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hy')]
  have opt : polBalance a y ≤ polSecond y := by
    unfold polBalance polSecond
    nlinarith [sq_nonneg (a-(1/2-y/8))]
  have eval : polYY (polSecond y) y = polCubic y := by unfold polYY polSecond polCubic; ring
  rw [← eval]
  apply upper.trans
  unfold polYY
  nlinarith [mul_nonneg (sub_nonneg.mpr opt) (sub_nonneg.mpr hy)]

theorem polAttains (y : ℝ) :
    polYY (polSecond y) y = polCubic y ∧ polYN (1/2-y/8) (polSecond y) y = polCubic y := by
  unfold polYY polYN polSecond polCubic
  constructor <;> ring

def polCell (A B C x y : ℝ) := x*y + A*x + B*y + C

theorem polCellAxis (A B C D E F x y : ℝ)
    (pos : 0 ≤ x+B) (neg : x+E ≤ 0) :
    (B-E) * min (polCell A B C x y) (polCell D E F x y) ≤
      (D-A)*x^2 + (B*D-E*A+F-C)*x + B*F-E*C := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (polCell A B C x y) (polCell D E F x y))
    (show 0 ≤ -(x+E) by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (polCell A B C x y) (polCell D E F x y)) pos
  calc
    _ = (-(x+E))*min (polCell A B C x y) (polCell D E F x y) +
        (x+B)*min (polCell A B C x y) (polCell D E F x y) := by ring
    _ ≤ (-(x+E))*polCell A B C x y + (x+B)*polCell D E F x y := add_le_add h₁ h₂
    _ = _ := by unfold polCell; ring

theorem polQuadraticPeak (L J K x : ℝ) :
    4*L*(-L*x^2+J*x+K) ≤ J^2+4*L*K := by nlinarith [sq_nonneg (2*L*x-J)]

theorem polQuadraticLeft (L J K lo x : ℝ) (hL : 0 ≤ L) (hlo : lo ≤ x)
    (sl : J ≤ 2*L*lo) : -L*x^2+J*x+K ≤ -L*lo^2+J*lo+K := by
  have h := mul_nonneg hL (sub_nonneg.mpr hlo)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0≤L*(x+lo)-J by nlinarith)]

theorem polQuadraticRight (L J K hi x : ℝ) (hL : 0 ≤ L) (hhi : x ≤ hi)
    (sl : 2*L*hi ≤ J) : -L*x^2+J*x+K ≤ -L*hi^2+J*hi+K := by
  have h := mul_nonneg hL (sub_nonneg.mpr hhi)
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0≤J-L*(x+hi) by nlinarith)]

theorem polWindow (a b x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a) (hy : 0 ≤ y) (hy' : y ≤ b) :
    min (x*y) ((a-x)*(b-y)) ≤ a*b/4 := by
  have ha : 0 ≤ a := hx.trans hx'
  have hb : 0 ≤ b := hy.trans hy'
  have h : x*(a-x) ≤ a^2/4 := by nlinarith [sq_nonneg (a-2*x)]
  have h' : y*(b-y) ≤ b^2/4 := by nlinarith [sq_nonneg (b-2*y)]
  have prod := mul_le_mul h h' (mul_nonneg hy (sub_nonneg.mpr hy')) (by positivity)
  by_contra! bad
  have p : a*b/4 < x*y := bad.trans_le (min_le_left _ _)
  have q : a*b/4 < (a-x)*(b-y) := bad.trans_le (min_le_right _ _)
  have nonneg : 0 ≤ a*b/4 := by positivity
  have strict : (a*b/4)*(a*b/4) < (x*y)*((a-x)*(b-y)) :=
    (mul_le_mul_of_nonneg_right p.le nonneg).trans_lt (mul_lt_mul_of_pos_left q (nonneg.trans_lt p))
  nlinarith

theorem polCut (h : ℝ) (hh : 2*h^2-75*h+52=0) (h₁ : h ≤ 1) :
    974279/2000000 < polCubic h :=
  lt_of_lt_of_le (by norm_num [polCubic] : (974279/2000000:ℝ) < polCubic (53/75))
    (polPointwise h (53/75) hh h₁ (by norm_num))
structure CellBox where
  xl : ℚ
  xh : ℚ
  yl : ℚ
  yh : ℚ

def CellBox.Has (r : CellBox) (x y : ℚ) := r.xl ≤ x ∧ x ≤ r.xh ∧ r.yl ≤ y ∧ y ≤ r.yh

structure CellPoly where
  xy : ℚ
  xcoef : ℚ
  ycoef : ℚ
  c : ℚ

def CellPoly.eval (p : CellPoly) (x y : ℚ) := p.xy*x*y + p.xcoef*x + p.ycoef*y + p.c

def CellPoly.swap (p : CellPoly) : CellPoly := ⟨p.xy,p.ycoef,p.xcoef,p.c⟩

theorem cellSwapEval (p : CellPoly) (x y : ℚ) : p.swap.eval y x = p.eval x y := by
  unfold CellPoly.eval CellPoly.swap
  ring

theorem cellLinearCap {m b l u x t : ℚ} (hl : l ≤ x) (hu : x ≤ u)
    (left : m*l+b ≤ t) (right : m*u+b ≤ t) : m*x+b ≤ t := by
  rcases le_total m 0 with h | h
  · linarith only [mul_le_mul_of_nonpos_left hl h, left]
  · linarith only [mul_le_mul_of_nonneg_left hu h, right]

def cellCorners (r : CellBox) (p : CellPoly) (t : ℚ) : Bool :=
  decide (p.eval r.xl r.yl ≤ t ∧ p.eval r.xl r.yh ≤ t ∧
    p.eval r.xh r.yl ≤ t ∧ p.eval r.xh r.yh ≤ t)

theorem cellCornerSound {r : CellBox} {p : CellPoly} {t x y : ℚ}
    (inside : r.Has x y) (h : cellCorners r p t = true) : p.eval x y ≤ t := by
  obtain ⟨xl,xh,yl,yh⟩ := inside
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  have vertical {z : ℚ} (u : p.eval z r.yl ≤ t) (v : p.eval z r.yh ≤ t) :
      p.eval z y ≤ t := by
    unfold CellPoly.eval at *
    convert cellLinearCap (t := t) (m := p.xy*z+p.ycoef) (b := p.xcoef*z+p.c) yl yh
      (by linarith only [u]) (by linarith only [v]) using 1 <;> ring
  have left := vertical a b
  have right := vertical c d
  unfold CellPoly.eval at *
  convert cellLinearCap (t := t) (m := p.xy*y+p.xcoef) (b := p.ycoef*y+p.c) xl xh
    (by linarith only [left]) (by linarith only [right]) using 1 <;> ring

def cellAxis (l u : ℚ) (f g : CellPoly) (t : ℚ) : Bool :=
  let w := f.ycoef - g.ycoef
  let L := f.xcoef-g.xcoef
  let J := f.ycoef*g.xcoef-g.ycoef*f.xcoef+g.c-f.c
  let K := f.ycoef*g.c-g.ycoef*f.c
  decide (f.xy=1 ∧ g.xy=1 ∧ 0 < w ∧ 0 ≤ L ∧ 0 ≤ l+f.ycoef ∧ u+g.ycoef ≤ 0 ∧
    ((J ≤ 2*L*l ∧ -L*l^2+J*l+K ≤ w*t) ∨
     (2*L*u ≤ J ∧ -L*u^2+J*u+K ≤ w*t) ∨
     (0 < L ∧ J^2+4*L*K ≤ 4*L*w*t)))

theorem cellAxisSound {l u x y t : ℚ} {f g : CellPoly} (lo : l ≤ x) (hi : x ≤ u)
    (h : cellAxis l u f g t = true) : min (f.eval x y) (g.eval x y) ≤ t := by
  let L := f.xcoef-g.xcoef
  let J := f.ycoef*g.xcoef-g.ycoef*f.xcoef+g.c-f.c
  let K := f.ycoef*g.c-g.ycoef*f.c
  let w := f.ycoef-g.ycoef
  obtain ⟨fh,gh,hw,hL,hl,hr,checks⟩ := of_decide_eq_true h
  change 0 < w at hw
  change 0 ≤ L at hL
  have plus : 0 ≤ x+f.ycoef := by linarith
  have minus : 0 ≤ -(x+g.ycoef) := by linarith
  have comb : w*min (f.eval x y) (g.eval x y) ≤ -L*x^2+J*x+K := by
    have p := mul_le_mul_of_nonneg_left (min_le_left (f.eval x y) (g.eval x y)) minus
    have q := mul_le_mul_of_nonneg_left (min_le_right (f.eval x y) (g.eval x y)) plus
    calc
      _ = (-(x+g.ycoef))*min (f.eval x y) (g.eval x y) +
          (x+f.ycoef)*min (f.eval x y) (g.eval x y) := by dsimp [w]; ring
      _ ≤ (-(x+g.ycoef))*f.eval x y + (x+f.ycoef)*g.eval x y := add_le_add p q
      _ = _ := by simp only [CellPoly.eval,fh,gh,L,J,K]; ring
  apply le_of_mul_le_mul_left _ hw
  apply comb.trans
  change ((J ≤ 2*L*l ∧ -L*l^2+J*l+K ≤ w*t) ∨
     (2*L*u ≤ J ∧ -L*u^2+J*u+K ≤ w*t) ∨ (0 < L ∧ J^2+4*L*K ≤ 4*L*w*t)) at checks
  rcases checks with ⟨sl,h⟩ | ⟨sl,h⟩ | ⟨strict,h⟩
  · have nonneg := mul_nonneg hL (sub_nonneg.mpr lo)
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤L*(x+l)-J by nlinarith)]
  · have nonneg := mul_nonneg hL (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤J-L*(x+u) by nlinarith)]
  · apply le_of_mul_le_mul_left _ (show 0<4*L by linarith)
    nlinarith [sq_nonneg (2*L*x-J)]

def cellPasses (r : CellBox) (f g : CellPoly) (t : ℚ) :=
  cellCorners r f t || cellCorners r g t || cellAxis r.xl r.xh f g t || cellAxis r.yl r.yh f.swap g.swap t

theorem cellPassesSound {r : CellBox} {f g : CellPoly} {x y t : ℚ}
    (inside : r.Has x y) (ok : cellPasses r f g t = true) : min (f.eval x y) (g.eval x y) ≤ t := by
  simp only [cellPasses,Bool.or_eq_true] at ok
  rcases ok with ((p|q)|a)|b
  · exact (min_le_left _ _).trans (cellCornerSound inside p)
  · exact (min_le_right _ _).trans (cellCornerSound inside q)
  · exact cellAxisSound inside.1 inside.2.1 a
  · simpa only [cellSwapEval] using cellAxisSound (y := x) inside.2.2.1 inside.2.2.2 b
abbrev PolPt := ℚ × ℚ

def polUnit (p : PolPt) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1
def polRef (p : PolPt) : PolPt := (1-p.1,1-p.2)
def polMeet (a b : PolPt) : PolPt := (min a.1 b.1,min a.2 b.2)
def polRect (p : PolPt) := p.1*p.2
def polPair (a b : PolPt) := polRect a + polRect b - polRect (polMeet a b)
def polTriple (a b c : PolPt) :=
  polPair a b + polRect c - polRect (polMeet a c) - polRect (polMeet b c) + polRect (polMeet (polMeet a b) c)
def polYesYes (r q t : PolPt) := min (polTriple r q t) (polPair r q + polRect (polRef t))
def polYesNo (r q t : PolPt) :=
  min (polPair r t + polRect (polRef q)) (polRect r + polPair (polRef q) (polRef t))

structure TraceAx where
  a : ℚ
  b : ℚ
def traceAx (back : Bool) (lo hi cap : ℚ) : TraceAx :=
  if back then if 1-lo ≤ cap then ⟨-1,1⟩ else ⟨0,cap⟩
  else if hi ≤ cap then ⟨1,0⟩ else ⟨0,cap⟩
def traceAxOK (back : Bool) (lo hi cap : ℚ) : Bool :=
  if back then decide (1-lo ≤ cap ∨ cap ≤ 1-hi) else decide (hi ≤ cap ∨ cap ≤ lo)
theorem traceAxEq (back : Bool) {lo hi cap x : ℚ} (l : lo ≤ x) (h : x ≤ hi)
    (ok : traceAxOK back lo hi cap = true) :
    (traceAx back lo hi cap).a*x+(traceAx back lo hi cap).b = min cap (if back then 1-x else x) := by
  cases back
  · change decide (hi ≤ cap ∨ cap ≤ lo) = true at ok
    by_cases hc : hi ≤ cap
    · simp [traceAx,hc,min_eq_right (h.trans hc)]
    · have := ((of_decide_eq_true ok).resolve_left hc).trans l
      simp [traceAx,hc,min_eq_left this]
  · change decide (1-lo ≤ cap ∨ cap ≤ 1-hi) = true at ok
    by_cases hc : 1-lo ≤ cap
    · simp [traceAx,hc,min_eq_right (by linarith : 1-x ≤ cap)]; ring
    · have hu := (of_decide_eq_true ok).resolve_left hc
      simp [traceAx,hc,min_eq_left (by linarith : cap ≤ 1-x)]

def traceTerm (back : Bool) (d : CellBox) (cap : PolPt) : CellPoly :=
  let p := traceAx back d.xl d.xh cap.1
  let q := traceAx back d.yl d.yh cap.2
  ⟨p.a*q.a, p.a*q.b, p.b*q.a, p.b*q.b⟩
def traceTermOK (back : Bool) (d : CellBox) (cap : PolPt) :=
  traceAxOK back d.xl d.xh cap.1 && traceAxOK back d.yl d.yh cap.2

theorem traceTermEq (back : Bool) {d : CellBox} (cap p : PolPt) (inside : d.Has p.1 p.2)
    (ok : traceTermOK back d cap = true) :
    (traceTerm back d cap).eval p.1 p.2 = polRect (polMeet cap (if back then polRef p else p)) := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  have hx := traceAxEq back inside.1 inside.2.1 u
  have hy := traceAxEq back inside.2.2.1 inside.2.2.2 v
  unfold traceTerm CellPoly.eval
  calc
    _ = ((traceAx back d.xl d.xh cap.1).a*p.1+(traceAx back d.xl d.xh cap.1).b) *
        ((traceAx back d.yl d.yh cap.2).a*p.2+(traceAx back d.yl d.yh cap.2).b) := by ring
    _ = _ := by rw [hx,hy]; cases back <;> rfl

def CellPoly.lin (p q : CellPoly) (s : ℚ) : CellPoly :=
  ⟨p.xy+s*q.xy,p.xcoef+s*q.xcoef,p.ycoef+s*q.ycoef,p.c+s*q.c⟩
theorem cellLinEval (p q : CellPoly) (s x y : ℚ) :
    (p.lin q s).eval x y = p.eval x y+s*q.eval x y := by unfold CellPoly.lin CellPoly.eval; ring

structure TraceBody where
  base : ℚ
  back : Bool
  terms : List (ℚ × PolPt)
def traceSum (back : Bool) (ts : List (ℚ × PolPt)) (z : PolPt) :=
  (ts.map fun s => s.1 * polRect (polMeet s.2 (if back then polRef z else z))).sum
def TraceBody.area (r : TraceBody) (z : PolPt) := r.base + traceSum r.back r.terms z
def traceSumPoly (back : Bool) (d : CellBox) : List (ℚ × PolPt) → CellPoly
  | [] => ⟨0,0,0,0⟩
  | (v,p)::ts => (traceSumPoly back d ts).lin (traceTerm back d p) v
def TraceBody.poly (r : TraceBody) (d : CellBox) : CellPoly :=
  (traceSumPoly r.back d r.terms).lin ⟨0,0,0,r.base⟩ 1
def TraceBody.ok (r : TraceBody) (d : CellBox) := r.terms.all fun t => traceTermOK r.back d t.2

theorem traceSumEq {back : Bool} {d : CellBox} (ts : List (ℚ × PolPt)) {z : PolPt}
    (inside : d.Has z.1 z.2) (ok : ts.all (fun t => traceTermOK back d t.2) = true) :
    (traceSumPoly back d ts).eval z.1 z.2 = traceSum back ts z := by
  induction ts with
  | nil => simp [traceSumPoly,CellPoly.eval,traceSum]
  | cons t ts ih =>
    rcases t with ⟨v,p⟩
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using ok)
    rw [traceSumPoly,cellLinEval,ih tl,traceTermEq back p z inside hd]
    simp [traceSum,add_comm]

theorem traceBodyEq {r : TraceBody} {d : CellBox} {z : PolPt}
    (inside : d.Has z.1 z.2) (ok : r.ok d = true) :
    (r.poly d).eval z.1 z.2 = r.area z := by
  rw [TraceBody.poly,cellLinEval,traceSumEq r.terms inside ok]
  simp [TraceBody.area,CellPoly.eval,add_comm]

def tracePlus (two : Bool) (r q : PolPt) : TraceBody :=
  if two then ⟨polPair r q,false,[(1,(1,1)),(-1,r),(-1,q),(1,polMeet r q)]⟩
  else ⟨polRect r+polRect (polRef q),false,[(1,(1,1)),(-1,r)]⟩
def traceMinus (two : Bool) (r q : PolPt) : TraceBody :=
  if two then ⟨polPair r q,true,[(1,(1,1))]⟩
  else ⟨polRect r+polRect (polRef q),true,[(1,(1,1)),(-1,polRef q)]⟩

theorem traceFormulas (two : Bool) (r q z : PolPt) (hz : polUnit z) :
    min ((tracePlus two r q).area z) ((traceMinus two r q).area z) =
      if two then polYesYes r q z else polYesNo r q z := by
  have cap : polMeet (1,1) z = z := Prod.ext (min_eq_right hz.2.1) (min_eq_right hz.2.2.2)
  have back : polMeet (1,1) (polRef z) = polRef z := by
    apply Prod.ext <;> apply min_eq_right <;> dsimp [polRef] <;> obtain ⟨_,_,_,_⟩ := hz <;> linarith
  cases two <;> simp [tracePlus, traceMinus, TraceBody.area, traceSum, cap, back, polYesYes,
    polYesNo, polTriple, polPair] <;> congr 1 <;> ring
section
open MeasureTheory

private def polRegion (p : PolPt) : Set (ℝ×ℝ) :=
  (Set.Icc 0 (p.1:ℝ)) ×ˢ (Set.Icc 0 (p.2:ℝ))

private theorem polRegionCompact (p : PolPt) : IsCompact (polRegion p) :=
  isCompact_Icc.prod isCompact_Icc

private theorem polMeetUnit {p q : PolPt} (hp : polUnit p) (hq : polUnit q) : polUnit (polMeet p q) := by
  rcases hp with ⟨a,b,c,d⟩
  rcases hq with ⟨e,f,g,h⟩
  exact ⟨le_min a e,(min_le_left ..).trans b,le_min c g,(min_le_left ..).trans d⟩

private theorem polRefUnit {p : PolPt} (hp : polUnit p) : polUnit (polRef p) := by
  rcases hp with ⟨a,b,c,d⟩
  dsimp [polUnit,polRef]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem polRegionInter (p q : PolPt) :
    polRegion p ∩ polRegion q = polRegion (polMeet p q) := by
  ext z
  simp only [polRegion,polMeet,Set.mem_inter_iff,Set.mem_prod,Set.mem_Icc,Rat.cast_min,le_min_iff]
  tauto

private theorem polRegionSub {p q : PolPt} (h : p ≤ q) : polRegion p ⊆ polRegion q := by
  refine Set.prod_mono (Set.Icc_subset_Icc_right ?_) (Set.Icc_subset_Icc_right ?_)
  · exact_mod_cast h.1
  · exact_mod_cast h.2

private theorem polRegionArea {p : PolPt} (h : polUnit p) : volume.real (polRegion p) = (polRect p:ℝ) := by
  have x : (0:ℝ) ≤ p.1 := by exact_mod_cast h.1
  have y : (0:ℝ) ≤ p.2 := by exact_mod_cast h.2.2.1
  simp only [polRegion,MeasureTheory.Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le x,Real.volume_real_Icc_of_le y,sub_zero,polRect,Rat.cast_mul]

private theorem polUnionArea {s t : Set (ℝ×ℝ)} (hs : IsCompact s) (ht : IsCompact t) :
    volume.real (s ∪ t) = volume.real s + volume.real t-volume.real (s ∩ t) := by
  have h := measureReal_union_add_inter (μ:=volume) (s:=s) ht.isClosed.measurableSet hs.measure_ne_top ht.measure_ne_top
  linarith only [h]

private theorem polPairArea {p q : PolPt} (hp : polUnit p) (hq : polUnit q) :
    volume.real (polRegion p ∪ polRegion q) = (polPair p q:ℝ) := by
  rw [polUnionArea (polRegionCompact p) (polRegionCompact q),polRegionInter,
    polRegionArea hp,polRegionArea hq,polRegionArea (polMeetUnit hp hq)]
  simp [polPair]

private theorem polTripleArea {p q z : PolPt} (hp : polUnit p) (hq : polUnit q) (hz : polUnit z) :
    volume.real ((polRegion p ∪ polRegion q) ∪ polRegion z) = (polTriple p q z:ℝ) := by
  rw [polUnionArea ((polRegionCompact p).union (polRegionCompact q)) (polRegionCompact z),
    Set.union_inter_distrib_right,polRegionInter,polRegionInter,polPairArea hp hq,polRegionArea hz,
    polPairArea (polMeetUnit hp hz) (polMeetUnit hq hz)]
  have eq : polMeet (polMeet p z) (polMeet q z)=polMeet (polMeet p q) z := by
    apply Prod.ext <;> simp [polMeet,min_left_comm,min_comm]
  simp only [polTriple,polPair,Rat.cast_add,Rat.cast_sub,eq]
  ring

private theorem polPairMono {p q p' q' : PolPt} (h : p ≤ p') (k : q ≤ q')
    (hp : polUnit p) (hq : polUnit q) (hp' : polUnit p') (hq' : polUnit q') :
    polPair p q ≤ polPair p' q' := by
  have a := measureReal_mono (μ:=volume) (Set.union_subset_union (polRegionSub h) (polRegionSub k))
    ((polRegionCompact p').union (polRegionCompact q')).measure_ne_top
  rw [polPairArea hp hq,polPairArea hp' hq'] at a
  exact_mod_cast a

private theorem polRectMono {p q : PolPt} (h : p ≤ q) (hp : polUnit p) (hq : polUnit q) :
    polRect p ≤ polRect q := mul_le_mul h.1 h.2 hp.2.2.1 hq.1

private theorem polRefAnti {p q : PolPt} (h : p ≤ q) : polRef q ≤ polRef p :=
  ⟨sub_le_sub_left h.1 _,sub_le_sub_left h.2 _⟩

theorem polYYMono {r r' q q' z : PolPt} (hr : r ≤ r') (hq : q ≤ q')
    (ur : polUnit r) (ur' : polUnit r') (uq : polUnit q) (uq' : polUnit q') (uz : polUnit z) :
    polYesYes r q z ≤ polYesYes r' q' z := by
  have s := Set.union_subset_union (Set.union_subset_union (polRegionSub hr) (polRegionSub hq))
    (Set.Subset.refl (polRegion z))
  have a := measureReal_mono (μ:=volume) s (((polRegionCompact r').union
    (polRegionCompact q')).union (polRegionCompact z)).measure_ne_top
  rw [polTripleArea ur uq uz,polTripleArea ur' uq' uz] at a
  exact min_le_min (by exact_mod_cast a) (add_le_add_left (polPairMono hr hq ur uq ur' uq') _)

theorem polYNMono {r r' q q' z : PolPt} (hr : r ≤ r') (hq : q' ≤ q)
    (ur : polUnit r) (ur' : polUnit r') (uq : polUnit q) (uq' : polUnit q') (uz : polUnit z) :
    polYesNo r q z ≤ polYesNo r' q' z := by
  exact min_le_min
    (add_le_add (polPairMono hr le_rfl ur uz ur' uz)
      (polRectMono (polRefAnti hq) (polRefUnit uq) (polRefUnit uq')))
    (add_le_add (polRectMono hr ur ur')
      (polPairMono (polRefAnti hq) le_rfl (polRefUnit uq) (polRefUnit uz) (polRefUnit uq') (polRefUnit uz)))

end
def traceCut : ℚ := 974279/2000000
def traceCell (f g : TraceBody) (d : CellBox) : Bool :=
  f.ok d && g.ok d && cellPasses d (f.poly d) (g.poly d) traceCut

theorem traceCellSound {f g : TraceBody} {d : CellBox} {z : PolPt} (hz : d.Has z.1 z.2)
    (yes : traceCell f g d = true) : min (f.area z) (g.area z) ≤ traceCut := by
  obtain ⟨⟨hf,hg⟩,hc⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
  rw [← traceBodyEq hz hf, ← traceBodyEq hz hg]
  exact cellPassesSound hz hc

def traceSweep (f g : TraceBody) : List (Bool × ℚ) → CellBox → Bool
  | [], d => traceCell f g d
  | (ax,k)::cuts, d =>
    if ax then
      if d.xl < k ∧ k < d.xh then
        traceSweep f g cuts {d with xh := k} && traceSweep f g cuts {d with xl := k}
      else traceSweep f g cuts d
    else
      if d.yl < k ∧ k < d.yh then
        traceSweep f g cuts {d with yh := k} && traceSweep f g cuts {d with yl := k}
      else traceSweep f g cuts d

theorem traceSweepSound {f g : TraceBody} (cuts : List (Bool × ℚ)) {d : CellBox} {z : PolPt}
    (inside : d.Has z.1 z.2) (yes : traceSweep f g cuts d = true) :
    min (f.area z) (g.area z) ≤ traceCut := by
  induction cuts generalizing d with
  | nil => exact traceCellSound inside yes
  | cons c cuts ih =>
    obtain ⟨ax,k⟩ := c
    obtain ⟨xl,xh,yl,yh⟩ := inside
    cases ax
    · by_cases cut : d.yl<k ∧ k<d.yh
      · simp [traceSweep, cut] at yes
        rcases le_total z.2 k with l | r
        · exact ih (d := {d with yh := k}) ⟨xl,xh,yl,l⟩ yes.1
        · exact ih (d := {d with yl := k}) ⟨xl,xh,r,yh⟩ yes.2
      · exact ih ⟨xl,xh,yl,yh⟩ (by simpa [traceSweep,cut] using yes)
    · by_cases cut : d.xl<k ∧ k<d.xh
      · simp [traceSweep, cut] at yes
        rcases le_total z.1 k with l | r
        · exact ih (d := {d with xh := k}) ⟨xl,l,yl,yh⟩ yes.1
        · exact ih (d := {d with xl := k}) ⟨r,xh,yl,yh⟩ yes.2
      · exact ih ⟨xl,xh,yl,yh⟩ (by simpa [traceSweep,cut] using yes)

def traceLast (two : Bool) (r q : PolPt) (d : CellBox) : Bool :=
  traceSweep (tracePlus two r q) (traceMinus two r q)
    [(true,r.1),(true,q.1),(false,r.2),(false,q.2)] d

theorem traceLastSound {two : Bool} {r q z : PolPt} {d : CellBox} (uz : polUnit z) (inz : d.Has z.1 z.2)
    (ok : traceLast two r q d = true) :
    (if two then polYesYes r q z else polYesNo r q z) ≤ traceCut := by
  rw [← traceFormulas two r q z uz]
  exact traceSweepSound _ inz ok
theorem polSmallWindow (a b x y : ℚ) (hx : 0 ≤ x) (hx' : x ≤ a) (hy : 0 ≤ y) (hy' : y ≤ b) :
    min (x*y) ((a-x)*(b-y)) ≤ a*b/4 := by
  exact_mod_cast polWindow (a:ℝ) (b:ℝ) (x:ℝ) (y:ℝ) (by exact_mod_cast hx)
    (by exact_mod_cast hx') (by exact_mod_cast hy) (by exact_mod_cast hy')

theorem polSharpYes {r q z : PolPt} (rz : r ≤ q) (qz : q.1 ≤ z.1) (zq : z.2 ≤ q.2)
    (uz : polUnit z) : polYesYes r q z ≤ q.1*q.2+(1-q.1)/4 := by
  have a := rz.1.trans qz
  have win := polSmallWindow (1-q.1) 1 (z.1-q.1) z.2 (sub_nonneg.mpr qz)
    (by linarith only [uz.2.1]) uz.2.2.1 uz.2.2.2
  have x : polTriple r q z = q.1*q.2+(z.1-q.1)*z.2 := by
    simp only [polTriple,polPair,polMeet,polRect,min_eq_left rz.1,min_eq_left rz.2,min_eq_left a,
      min_eq_left qz,min_eq_right zq]
    ring
  have y : polPair r q + polRect (polRef z) = q.1*q.2+(1-z.1)*(1-z.2) := by
    simp only [polPair,polMeet,polRect,polRef,min_eq_left rz.1,min_eq_left rz.2]
    ring
  rw [polYesYes,x,y,min_add_add_left]
  apply add_le_add_right
  convert win using 1 <;> ring_nf

theorem polSharpNo {r q z : PolPt} (rq : r ≤ q) (qz : q.1 ≤ z.1) (zr : z.2 ≤ r.2)
    (ur : polUnit r) (uz : polUnit z) :
    polYesNo r q z ≤ r.1*r.2+(1-q.1)*(1-q.2)+(1-r.1)*q.2/4 := by
  have rx := rq.1.trans qz
  have yq := zr.trans rq.2
  have c₁ : 1-z.1 ≤ 1-q.1 := by linarith
  have c₂ : 1-q.2 ≤ 1-z.2 := by linarith
  have win := polSmallWindow (1-r.1) q.2 (z.1-r.1) z.2 (sub_nonneg.mpr rx)
    (by linarith only [uz.2.1]) uz.2.2.1 yq
  have x : polPair r z + polRect (polRef q) =
      r.1*r.2+(1-q.1)*(1-q.2)+(z.1-r.1)*z.2 := by
    simp only [polPair,polRect,polMeet,polRef,min_eq_left rx,min_eq_right zr]
    ring
  have y : polRect r + polPair (polRef q) (polRef z) =
      r.1*r.2+(1-q.1)*(1-q.2)+(1-z.1)*(q.2-z.2) := by
    simp only [polPair,polRect,polMeet,polRef,min_eq_left c₂,min_eq_right c₁]
    ring
  rw [polYesNo,x,y,min_add_add_left]
  apply add_le_add_right
  convert win using 1 <;> ring_nf
structure PolBox where
  al : ℚ
  ah : ℚ
  xl : ℚ
  xh : ℚ
  yl : ℚ
  yh : ℚ

def polInitial : PolBox := ⟨0,1/2,0,1,0,1⟩
def PolBox.In (d : PolBox) (a : ℚ) (q : PolPt) :=
  d.al ≤ a ∧ a ≤ d.ah ∧ d.xl ≤ q.1 ∧ q.1 ≤ d.xh ∧ d.yl ≤ q.2 ∧ q.2 ≤ d.yh
def PolBox.Unit (d : PolBox) :=
  0 ≤ d.al ∧ d.al ≤ d.ah ∧ d.ah ≤ 1/2 ∧
  0 ≤ d.xl ∧ d.xl ≤ d.xh ∧ d.xh ≤ 1 ∧ 0 ≤ d.yl ∧ d.yl ≤ d.yh ∧ d.yh ≤ 1
def polCutBox (d : PolBox) : PolBox × PolBox :=
  if d.xh-d.xl ≤ d.ah-d.al ∧ d.yh-d.yl ≤ d.ah-d.al then
    let m := (d.al+d.ah)/2
    ({d with ah := m},{d with al := m})
  else if d.yh-d.yl ≤ d.xh-d.xl then
    let m := (d.xl+d.xh)/2
    ({d with xh := m},{d with xl := m})
  else
    let m := (d.yl+d.yh)/2
    ({d with yh := m},{d with yl := m})

def polTip (mode : Nat) (d : PolBox) : Bool :=
  let r : PolPt := (d.ah,1-d.al)
  let q : PolPt := (d.xh,d.yh)
  let p : PolPt := (d.xl,d.yl)
  match mode with
  | 0 => traceLast true r q ⟨0,1,0,1⟩
  | 1 => traceLast false r p ⟨0,1,0,1⟩
  | _ => decide (d.ah ≤ d.xl ∧ 1-d.al ≤ d.yl ∧ d.xh ≤ d.yl) &&
    traceLast true r q ⟨0,d.xh,0,1⟩ &&
    traceLast true r q ⟨0,1,d.yl,1⟩ &&
    traceLast false r p ⟨0,d.xh,0,1⟩ &&
    traceLast false r p ⟨0,1,1-d.ah,1⟩

inductive PolPlan where
  | tip (mode : Nat)
  | fork (left right : PolPlan)

def polRun : PolPlan → PolBox → Bool
  | .tip mode, d => polTip mode d
  | .fork l r, d => polRun l (polCutBox d).1 && polRun r (polCutBox d).2
theorem polCutUnit {d : PolBox} (u : d.Unit) :
    (polCutBox d).1.Unit ∧ (polCutBox d).2.Unit := by
  obtain ⟨a,ab,b,x,xy,y,z,zt,t⟩ := u
  unfold polCutBox
  split_ifs <;> dsimp only [PolBox.Unit] <;> (repeat' apply And.intro) <;> linarith

theorem polCutCover {d : PolBox} {a : ℚ} {q : PolPt} (mem : d.In a q) :
    (polCutBox d).1.In a q ∨ (polCutBox d).2.In a q := by
  obtain ⟨a₀,a₁,x₀,x₁,y₀,y₁⟩ := mem
  unfold polCutBox
  split_ifs
  · rcases le_total a ((d.al+d.ah)/2) with l | r
    · exact Or.inl ⟨a₀,l,x₀,x₁,y₀,y₁⟩
    · exact Or.inr ⟨r,a₁,x₀,x₁,y₀,y₁⟩
  · rcases le_total q.1 ((d.xl+d.xh)/2) with l | r
    · exact Or.inl ⟨a₀,a₁,x₀,l,y₀,y₁⟩
    · exact Or.inr ⟨a₀,a₁,r,x₁,y₀,y₁⟩
  · rcases le_total q.2 ((d.yl+d.yh)/2) with l | r
    · exact Or.inl ⟨a₀,a₁,x₀,x₁,y₀,l⟩
    · exact Or.inr ⟨a₀,a₁,x₀,x₁,r,y₁⟩

def polLoc (a : ℚ) (q s t : PolPt) : Prop :=
  (a,1-a) ≤ q ∧ q.1 ≤ q.2 ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧
  q.1 ≤ t.1 ∧ t.2 ≤ 1-a

def polBoxBound (d : PolBox) : Prop :=
  ∀ {a : ℚ} {q s t : PolPt}, d.In a q → polUnit s → polUnit t →
    48714/100000 ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) → polLoc a q s t

theorem polTipSound {d : PolBox} (mode : Nat) (u : d.Unit) (ok : polTip mode d = true) : polBoxBound d := by
  intro a q s t mem us ut high
  obtain ⟨al,ah,xl,xh,yl,yh⟩ := mem
  obtain ⟨a₀,_,a₁,x₀,_,x₁,y₀,_,y₁⟩ := u
  let r : PolPt := (a,1-a)
  let R : PolPt := (d.ah,1-d.al)
  let Q : PolPt := (d.xh,d.yh)
  let P : PolPt := (d.xl,d.yl)
  have apos : 0 ≤ a := a₀.trans al
  have acap : a ≤ 1/2 := ah.trans a₁
  have ur : polUnit r := ⟨apos,by dsimp [r]; linarith,by dsimp [r]; linarith,by dsimp [r]; linarith⟩
  have uR : polUnit R := ⟨by dsimp [R]; linarith,by dsimp [R]; linarith,
    by dsimp [R]; linarith,by dsimp [R]; linarith⟩
  have uq : polUnit q := ⟨x₀.trans xl,xh.trans x₁,y₀.trans yl,yh.trans y₁⟩
  have uQ : polUnit Q := ⟨uq.1.trans xh,x₁,uq.2.2.1.trans yh,y₁⟩
  have uP : polUnit P := ⟨x₀,xl.trans uq.2.1,y₀,yl.trans uq.2.2.2⟩
  have rR : r ≤ R := ⟨ah,sub_le_sub_left al _⟩
  let bound := polLoc a q s t
  change bound
  have cert (low : min (polYesYes r q s) (polYesNo r q t) ≤ traceCut) : bound := by
    have smaller : traceCut < 48714/100000 := by norm_num [traceCut]
    exact False.elim (not_lt_of_ge high (low.trans_lt smaller))
  have py {b : CellBox} (cover : traceLast true R Q b = true) (inside : b.Has s.1 s.2) : bound := by
    apply cert
    apply (min_le_left _ _).trans
    apply (polYYMono rR ⟨xh,yh⟩ ur uR uq uQ us).trans
    exact traceLastSound us inside cover
  have pn {b : CellBox} (cover : traceLast false R P b = true) (inside : b.Has t.1 t.2) : bound := by
    apply cert
    apply (min_le_right _ _).trans
    apply (polYNMono rR ⟨xl,yl⟩ ur uR uq uP ut).trans
    exact traceLastSound ut inside cover
  cases mode with
  | zero => exact py ok us
  | succ mode => cases mode with
    | zero => exact pn ok ut
    | succ mode =>
      simp only [polTip,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨ox,oy,oxy⟩,ys₁⟩,ys₂⟩,nt₁⟩,nt₂⟩ := ok
      by_cases c₁ : s.1 ≤ d.xh
      · exact py ys₁ ⟨us.1,c₁,us.2.2.1,us.2.2.2⟩
      by_cases c₂ : d.yl ≤ s.2
      · exact py ys₂ ⟨us.1,us.2.1,c₂,us.2.2.2⟩
      by_cases c₃ : t.1 ≤ d.xh
      · exact pn nt₁ ⟨ut.1,c₃,ut.2.2.1,ut.2.2.2⟩
      by_cases c₄ : 1-d.ah ≤ t.2
      · exact pn nt₂ ⟨ut.1,ut.2.1,c₄,ut.2.2.2⟩
      have above : (a,1-a) ≤ q := ⟨ah.trans (ox.trans xl), by dsimp; linarith⟩
      exact ⟨above,xh.trans (oxy.trans yl),by linarith,by linarith,by linarith,by linarith⟩


def narrowBox : PolBox := ⟨41166/100000,41167/100000,51931/100000,51932/100000,70664/100000,70665/100000⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem narrowCertificate : polTip 2 narrowBox=true := by decide +kernel

theorem lastRegions : polBoxBound narrowBox :=
  polTipSound 2 (by norm_num [narrowBox,PolBox.Unit]) narrowCertificate

theorem terminalAreas {a : ℚ} {q s t : PolPt} (coords : narrowBox.In a q)
    (us : polUnit s) (ut : polUnit t)
    (competitive : 48714/100000 ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t)) :
    polYesYes (a,1-a) q s = q.1*q.2+min ((s.1-q.1)*s.2) ((1-s.1)*(1-s.2)) ∧
    polYesNo (a,1-a) q t = a*(1-a)+(1-q.1)*(1-q.2)+min ((t.1-a)*t.2) ((1-t.1)*(q.2-t.2)) := by
  obtain ⟨rq,_,qs,sq,qt,tr⟩ := lastRegions coords us ut competitive
  let r : PolPt := (a,1-a)
  change r ≤ q at rq
  change t.2 ≤ r.2 at tr
  constructor
  · have h := rq.1.trans qs
    have plus : polTriple r q s=q.1*q.2+(s.1-q.1)*s.2 := by
      simp only [polTriple,polPair,polMeet,polRect,min_eq_left rq.1,min_eq_left rq.2,min_eq_left h,
        min_eq_left qs,min_eq_right sq]
      ring
    have minus : polPair r q + polRect (polRef s) = q.1*q.2+(1-s.1)*(1-s.2) := by
      simp only [polPair,polMeet,polRect,polRef,min_eq_left rq.1,min_eq_left rq.2]; ring
    change polYesYes r q s = _
    rw [polYesYes,plus,minus,min_add_add_left]
  · have rx := rq.1.trans qt
    have yq := tr.trans rq.2
    have c₁ : 1-t.1 ≤ 1-q.1 := by linarith
    have c₂ : 1-q.2 ≤ 1-t.2 := by linarith
    have plus : polPair r t+polRect (polRef q)=r.1*r.2+(1-q.1)*(1-q.2)+(t.1-r.1)*t.2 := by
      simp only [polPair,polRect,polMeet,polRef,min_eq_left rx,min_eq_right tr]; ring
    have minus : polRect r+polPair (polRef q) (polRef t)=r.1*r.2+(1-q.1)*(1-q.2)+(1-t.1)*(q.2-t.2) := by
      simp only [polPair,polRect,polMeet,polRef,min_eq_left c₂,min_eq_right c₁]; ring
    change polYesNo r q t = _
    rw [polYesNo,plus,minus,min_add_add_left]

end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Geometry
namespace Grid
abbrev Cell (n : Nat) := Fin n × Fin n

def down {n : Nat} (q : Cell n) : Finset (Cell n) := Finset.Iic q.1 ×ˢ Finset.Iic q.2
def up {n : Nat} (q : Cell n) : Finset (Cell n) := Finset.Ici q.1 ×ˢ Finset.Ici q.2

theorem memDown {n : Nat} {x q : Cell n} : x ∈ down q ↔ x ≤ q := by simp [down,Prod.le_def]
theorem memUp {n : Nat} {x q : Cell n} : x ∈ up q ↔ q ≤ x := by simp [up,Prod.le_def]

theorem downInter {n : Nat} (p q : Cell n) : down p ∩ down q = down (p ⊓ q) := by
  ext u
  simp only [Finset.mem_inter,memDown,le_inf_iff]

theorem upInter {n : Nat} (p q : Cell n) : up p ∩ up q = up (p ⊔ q) := by
  ext u
  simp only [Finset.mem_inter,memUp,sup_le_iff]

def unitPos {n : Nat} (q : Fin n) : ℚ := (q.val+1 : ℚ)/(n+1 : ℚ)
def coords {n : Nat} (q : Cell n) : ℚ×ℚ := (unitPos q.1,unitPos q.2)
def square (n : Nat) : ℚ := (n+1 : ℚ)^2

theorem unitPosBounds {n : Nat} (x : Fin n) : 0 ≤ unitPos x ∧ unitPos x ≤ 1 := by
  have d : 0 < (n+1 : ℚ) := by positivity
  refine ⟨by unfold unitPos; positivity,?_⟩
  apply (div_le_one d).mpr
  exact_mod_cast (show x.val+1 ≤ n+1 by omega)

theorem unitPosMono {n : Nat} {x y : Fin n} (h : x ≤ y) : unitPos x ≤ unitPos y := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h' : x.val ≤ y.val := h
  exact_mod_cast (show x.val+1 ≤ y.val+1 by omega)

theorem unitPosMin {n : Nat} (x y : Fin n) : unitPos (min x y) = min (unitPos x) (unitPos y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (unitPosMono h)]
  · rw [min_eq_right h,min_eq_right (unitPosMono h)]

theorem unitPosMax {n : Nat} (x y : Fin n) : unitPos (max x y) = max (unitPos x) (unitPos y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (unitPosMono h)]
  · rw [max_eq_left h,max_eq_left (unitPosMono h)]

theorem areaDown {n : Nat} (q : Cell n) : ((down q).card : ℚ) = square n * (unitPos q.1 * unitPos q.2) := by
  have d : (n+1 : ℚ) ≠ 0 := by positivity
  simp only [down, Finset.card_product, Fin.card_Iic, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  dsimp [square,unitPos]
  field_simp

theorem areaUp {n : Nat} (q : Cell n) : ((up q).card : ℚ) = square n * ((1-unitPos q.1)*(1-unitPos q.2)) := by
  have d : (n+1 : ℚ) ≠ 0 := by positivity
  simp only [up,Finset.card_product,Fin.card_Ici,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt q.1.isLt),Nat.cast_sub (Nat.le_of_lt q.2.isLt)]
  dsimp [square,unitPos]
  field_simp
  ring

theorem cardTwo {X : Type*} [DecidableEq X] (A B : Finset X) :
    ((A ∪ B).card : ℚ) = A.card+B.card-((A ∩ B).card : ℚ) := by
  have h : (((A ∪ B).card + (A ∩ B).card : Nat) : ℚ) = ((A.card+B.card : Nat) : ℚ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  push_cast at h
  linarith

theorem cardThree {X : Type*} [DecidableEq X] (A B C : Finset X) :
    (((A ∪ B) ∪ C).card : ℚ) = A.card+B.card+C.card-((A ∩ B).card : ℚ)-((A ∩ C).card : ℚ)-((B ∩ C).card : ℚ)+(((A ∩ B) ∩ C).card : ℚ) := by
  rw [cardTwo,cardTwo,Finset.union_inter_distrib_right,cardTwo]
  have eq : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by ext v; simp only [Finset.mem_inter]; tauto
  rw [eq]
  ring

end Grid
namespace Grid

theorem glbCoords {n : Nat} (r q : Cell n) :
    coords (r ⊓ q) = polMeet (coords r) (coords q) := by
  apply Prod.ext <;> apply unitPosMin

theorem minNeg (x y : ℚ) : min (1-x) (1-y) = 1-max x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (by linarith)]
  · rw [max_eq_left h,min_eq_left (by linarith)]

theorem lubCoords {n : Nat} (r q : Cell n) :
    polRef (coords (r ⊔ q)) = polMeet (polRef (coords r)) (polRef (coords q)) := by
  apply Prod.ext
  · change 1-unitPos (max r.1 q.1)=min (1-unitPos r.1) (1-unitPos q.1)
    rw [unitPosMax,minNeg]
  · change 1-unitPos (max r.2 q.2)=min (1-unitPos r.2) (1-unitPos q.2)
    rw [unitPosMax,minNeg]

theorem rectD {n : Nat} (r : Cell n) : ((down r).card : ℚ) = square n * polRect (coords r) := areaDown r
theorem rectU {n : Nat} (r : Cell n) : ((up r).card : ℚ) = square n * polRect (polRef (coords r)) := areaUp r

theorem pairD {n : Nat} (r q : Cell n) :
    (((down r ∪ down q).card : Nat) : ℚ) = square n * polPair (coords r) (coords q) := by
  rw [cardTwo,downInter,rectD,rectD,rectD,glbCoords]
  unfold polPair; ring

theorem pairU {n : Nat} (r q : Cell n) :
    (((up r ∪ up q).card : Nat) : ℚ) = square n * polPair (polRef (coords r)) (polRef (coords q)) := by
  rw [cardTwo,upInter,rectU,rectU,rectU,lubCoords]
  unfold polPair; ring

theorem tripleD {n : Nat} (r q s : Cell n) :
    (((down r ∪ down q ∪ down s).card : Nat) : ℚ) = square n * polTriple (coords r) (coords q) (coords s) := by
  rw [cardThree]
  simp only [downInter,rectD,glbCoords,polTriple,polPair]; ring

theorem minScale (n : Nat) (a b : ℚ) : min (square n*a) (square n*b)=square n*min a b := by
  have pos : 0 ≤ square n := by unfold square; positivity
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h pos)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h pos)]

end Grid
namespace Geom

open Grid
abbrev T := Nat × Nat
def board (n : Nat) := (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)
def ideal (n : Nat) (I : Finset T) : Prop := I ⊆ board n ∧
  ∀ v ∈ board n, ∀ w ∈ I, v.1 ≤ w.1 → v.2 ≤ w.2 → v ∈ I
def hist (q : T) (L : Bool → T) (I : Finset T) :=
  (decide (q∈I),decide (L (decide (q∈I)) ∈ I))
open scoped Classical in
noncomputable def forced (n : Nat) (p q : T) (L : Bool → T) (I : Finset T) :=
  ((board n).filter (fun v => ∀ J : Finset T, ideal n J → p∈J →
    hist q L J=hist q L I → (v∈I ↔ v∈J))).card

def embed {n} (v : Cell n) : T := (v.1.val+1,v.2.val+1)
def cell {n} (x : T) (hx : x∈board n) : Cell n :=
  let u := Finset.mem_product.mp hx
  (⟨x.1-1,by have := Finset.mem_Icc.mp u.1; omega⟩,
   ⟨x.2-1,by have := Finset.mem_Icc.mp u.2; omega⟩)

theorem embed_cell {n x} (hx : x∈board n) : embed (cell x hx) = x := by
  have u := Finset.mem_product.mp hx
  have l := Finset.mem_Icc.mp u.1
  have r := Finset.mem_Icc.mp u.2
  exact Prod.ext (by dsimp [cell,embed]; omega) (by dsimp [cell,embed]; omega)

theorem embed_inj {n} : Function.Injective (embed (n:=n)) := by
  intro x y e
  apply Prod.ext <;> apply Fin.ext
  · have e := congrArg Prod.fst e; dsimp [embed] at e; omega
  · have e := congrArg Prod.snd e; dsimp [embed] at e; omega

theorem embed_in {n} (x : Cell n) : embed x ∈ board n := by
  have u := x.1.isLt; have v := x.2.isLt
  simp [board,embed]

def lower {n} (d : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → y∈d → x∈d
def upper {n} (u : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → x∈u → y∈u

theorem pushIdeal {n} {D : Finset (Cell n)} (hD : lower D) : ideal n (D.image embed) := by
  constructor
  · intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    exact embed_in x
  · intro v hv w hw cx cy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    let y := cell v hv
    have eq : embed y = v := embed_cell hv
    rw [← eq] at cx cy ⊢
    apply Finset.mem_image_of_mem
    apply hD _ hx
    exact ⟨by change y.1.val+1≤x.1.val+1 at cx; exact Nat.le_of_succ_le_succ cx,
      by change y.2.val+1≤x.2.val+1 at cy; exact Nat.le_of_succ_le_succ cy⟩

def obs {n} (q : Cell n) (L : Bool → Cell n) (I : Finset (Cell n)) :=
  (decide (q∈I),decide (L (decide (q∈I)) ∈ I))

theorem hist_push {n} (q : Cell n) (L : Bool → Cell n) (I : Finset (Cell n)) :
    hist (embed q) (fun b => embed (L b)) (I.image embed) = obs q L I := by
  simp only [hist,obs,Finset.mem_image,embed_inj.eq_iff,exists_eq_right]

theorem boundPush {n B} (p q : Cell n) (L : Bool → Cell n)
    (bound : ∀ I, ideal n I → embed p ∈ I → B ≤ forced n (embed p) (embed q) (fun b => embed (L b)) I)
    (D U : Finset (Cell n)) (hd : lower D) (hu : upper U) (dis : Disjoint D U) (hp : p∈D)
    (same : obs q L D = obs q L Uᶜ) : B ≤ D.card+U.card := by
  classical
  have sub : D ⊆ Uᶜ := fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis hx)
  have hc : lower Uᶜ := fun x y xy hy => Finset.mem_compl.mpr
    (fun h => (Finset.mem_compl.mp hy) (hu xy h))
  have bp := bound (D.image embed) (pushIdeal hd) (Finset.mem_image_of_mem _ hp)
  apply bp.trans
  apply le_trans _ (Finset.card_union_le D U)
  rw [← Finset.card_image_of_injective (D∪U) embed_inj]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨vb,known⟩ := Finset.mem_filter.mp hv
  let x := cell v vb
  have eq : embed x = v := embed_cell vb
  rw [← eq]
  apply Finset.mem_image_of_mem
  by_contra miss
  have nd : x ∉ D := fun h => miss (Finset.mem_union_left _ h)
  have nu : x ∉ U := fun h => miss (Finset.mem_union_right _ h)
  have fields := known (Uᶜ.image embed) (pushIdeal hc)
    (Finset.mem_image_of_mem _ (sub hp)) (by rw [hist_push,hist_push,same])
  rw [← eq] at fields
  have vD := fields.mpr (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr nu))
  obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp vD
  exact nd (embed_inj ew ▸ hw)

end Geom
namespace Geom
open Grid

def score {n} (d u : Finset (Cell n)) (v : Cell n) :=
  min ((d ∪ down v).card+u.card) (d.card+(u ∪ up v).card)

theorem score_mono {n} {d u D U : Finset (Cell n)} (hd : d⊆D) (hu : u⊆U) (v : Cell n) :
    score d u v ≤ score D U v :=
  min_le_min (Nat.add_le_add (Finset.card_le_card (Finset.union_subset_union_left hd)) (Finset.card_le_card hu))
    (Nat.add_le_add (Finset.card_le_card hd) (Finset.card_le_card (Finset.union_subset_union_left hu)))

theorem lowerAdd {n} {d : Finset (Cell n)} (hd : lower d) (v : Cell n) : lower (d ∪ down v) := by
  intro x y xy hy
  rcases Finset.mem_union.mp hy with h|h
  · exact Finset.mem_union_left _ (hd xy h)
  · exact Finset.mem_union_right _ (memDown.mpr (xy.trans (memDown.mp h)))

theorem upperAdd {n} {u : Finset (Cell n)} (hu : upper u) (v : Cell n) : upper (u ∪ up v) := by
  intro x y xy hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_union_left _ (hu xy h)
  · exact Finset.mem_union_right _ (memUp.mpr ((memUp.mp h).trans xy))

theorem addYesDis {n} {d u : Finset (Cell n)} {v : Cell n} (hu : upper u) (dis : Disjoint d u) (ok : v∉u) :
    Disjoint (d ∪ down v) u := by
  apply Finset.disjoint_left.mpr
  intro x hx xu
  rcases Finset.mem_union.mp hx with e|e
  · exact Finset.disjoint_left.mp dis e xu
  · exact ok (hu (memDown.mp e) xu)

theorem addNoDis {n} {d u : Finset (Cell n)} {v : Cell n} (hd : lower d) (dis : Disjoint d u) (ok : v∉d) :
    Disjoint d (u ∪ up v) := by
  apply Finset.disjoint_left.mpr
  intro x xd xu
  rcases Finset.mem_union.mp xu with e|e
  · exact Finset.disjoint_left.mp dis xd e
  · exact ok (hd (memUp.mp e) xd)

def marked {n} (q : Cell n) (b : Bool) (d u : Finset (Cell n)) := if b then q∈d else q∈u

theorem marked_mono {n} {q : Cell n} {b : Bool} {d u D U : Finset (Cell n)}
    (h : marked q b d u) (dd : d⊆D) (uu : u⊆U) : marked q b D U := by
  cases b
  · exact uu h
  · exact dd h

theorem marked_read {n} {q : Cell n} {b : Bool} {d u I : Finset (Cell n)}
    (h : marked q b d u) (inc : d⊆I) (dis : Disjoint I u) : decide (q∈I) = b := by
  cases b
  · have out : q∉I := fun m => Finset.disjoint_left.mp dis m h
    simp [out]
  · have ins : q∈I := inc h
    simp [ins]

theorem lastScore {n B} (p q : Cell n) (L : Bool → Cell n)
    (bound : ∀ D U : Finset (Cell n), lower D → upper U → Disjoint D U → p∈D →
      obs q L D = obs q L Uᶜ → B ≤ D.card+U.card)
    (d u : Finset (Cell n)) (hd : lower d) (hu : upper u) (dis : Disjoint d u) (hp : p∈d)
    (b : Bool) (h : marked q b d u) : B ≤ score d u (L b) := by
  let t := L b
  have leaf (D U : Finset (Cell n)) (low : lower D) (high : upper U) (du : Disjoint D U)
      (pD : p∈D) (qa : marked q b D U) (c : Bool) (tc : marked t c D U) : B≤D.card+U.card := by
    apply bound D U low high du pD
    have same (I : Finset (Cell n)) (di : D ⊆ I) (iu : Disjoint I U) : obs q L I = (b,c) := by
      simp only [obs,marked_read qa di iu]
      exact congrArg (Prod.mk b) (marked_read tc di iu)
    rw [same D Finset.Subset.rfl du,same Uᶜ
      (fun _ m => Finset.mem_compl.mpr (Finset.disjoint_left.mp du m))
      (Finset.disjoint_left.mpr (fun _ m => Finset.mem_compl.mp m))]
  have yes (ok : t∉u) : B ≤ (d ∪ down t).card+u.card :=
    leaf _ _ (lowerAdd hd t) hu (addYesDis hu dis ok) (Finset.mem_union_left _ hp)
      (marked_mono h Finset.subset_union_left Finset.Subset.rfl) true
      (Finset.mem_union_right _ (memDown.mpr le_rfl))
  have no (ok : t∉d) : B ≤ d.card+(u ∪ up t).card :=
    leaf _ _ hd (upperAdd hu t) (addNoDis hd dis ok) hp
      (marked_mono h Finset.Subset.rfl Finset.subset_union_left) false
      (Finset.mem_union_right _ (memUp.mpr le_rfl))
  change B ≤ min ((d∪down t).card+u.card) (d.card+(u∪up t).card)
  by_cases td : t∈d
  · have a := yes (Finset.disjoint_left.mp dis td)
    have e : d ∪ down t = d := Finset.union_eq_left.mpr (fun _ hx => hd (memDown.mp hx) td)
    rw [e] at a ⊢
    exact le_min a (a.trans (Nat.add_le_add_left (Finset.card_le_card Finset.subset_union_left) _))
  by_cases tu : t∈u
  · have a := no td
    have e : u ∪ up t = u := Finset.union_eq_left.mpr (fun _ hx => hu (memUp.mp hx) tu)
    rw [e] at a ⊢
    exact le_min (a.trans (Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _)) a
  exact le_min (yes tu) (no td)

theorem finiteScores {n B} (p q : Cell n) (L : Bool → Cell n)
    (bound : ∀ I, ideal n I → embed p ∈ I → B ≤ forced n (embed p) (embed q) (fun b => embed (L b)) I) :
    ∃ t : Cell n, B ≤ score (down p ∪ down q) ∅ (L true) ∧ B ≤ score (down p) (up q) t := by
  let D := down p
  have pd : p∈D := memDown.mpr le_rfl
  have hd : lower D := fun _ _ xy m => memDown.mpr (xy.trans (memDown.mp m))
  have hu : upper (∅ : Finset (Cell n)) := fun _ _ _ m => (Finset.notMem_empty _ m).elim
  have noUp : upper (up q) := fun _ _ xy m => memUp.mpr ((memUp.mp m).trans xy)
  have yes := lastScore p q L (boundPush p q L bound) (D∪down q) ∅ (lowerAdd hd q) hu
    (by simp) (Finset.mem_union_left _ pd) true (Finset.mem_union_right _ (memDown.mpr le_rfl))
  by_cases fq : q∈D
  · refine ⟨L true,yes,?_⟩
    have same : D ∪ down q = D := Finset.union_eq_left.mpr (fun _ m => hd (memDown.mp m) fq)
    rw [same] at yes
    exact yes.trans (score_mono Finset.Subset.rfl (Finset.empty_subset _) _)
  · refine ⟨L false,yes,?_⟩
    have du : Disjoint D (up q) := Finset.disjoint_left.mpr (fun _ m e => fq (hd (memUp.mp e) m))
    exact lastScore p q L (boundPush p q L bound) D (up q) hd noUp du pd false (memUp.mpr le_rfl)

end Geom
namespace Geom
open Grid

def pos (n : Nat) (v : T) : PolPt := ((v.1:ℚ)/(n+1:ℚ),(v.2:ℚ)/(n+1:ℚ))

theorem coordCell {n} (v : T) (hv : v∈board n) : coords (cell v hv) = pos n v := by
  have e : pos n (embed (cell v hv)) = pos n v := congrArg (pos n) (embed_cell hv)
  simpa [coords,pos,embed,unitPos] using e

theorem coordsUnit {n} (p : Cell n) : polUnit (coords p) :=
  ⟨(unitPosBounds p.1).1,(unitPosBounds p.1).2,(unitPosBounds p.2).1,(unitPosBounds p.2).2⟩

theorem boardBound {n a B : Nat} (hn : 0<n) (ha : 1≤a) (half : 2*a≤n+1)
    (q : T) (hq : q∈board n) (L : Bool → T) (hL : ∀ b, L b ∈ board n)
    (bound : ∀ I, ideal n I → (a,n+1-a) ∈ I → B ≤ forced n (a,n+1-a) q L I) :
    let S := (n:ℚ)+1
    ∃ s t : PolPt, polUnit s ∧ polUnit t ∧
      (B:ℚ)/S^2 ≤ min (polYesYes (a/S,1-a/S) (pos n q) s) (polYesNo (a/S,1-a/S) (pos n q) t) := by
  let p : T := (a,n+1-a)
  have pin : p ∈ board n := by simp [board,p]; omega
  let P := cell p pin
  let Q := cell q hq
  let l := fun b => cell (L b) (hL b)
  have bp : embed P = p := embed_cell _
  have bq : embed Q = q := embed_cell _
  have bl : (fun b => embed (l b)) = L := funext fun b => embed_cell (hL b)
  obtain ⟨t,aa,bb⟩ := finiteScores P Q l (by simpa only [bp,bq,bl] using bound)
  have Ay : (score (down P ∪ down Q) ∅ (l true) : ℚ) =
      square n * polYesYes (coords P) (coords Q) (coords (l true)) := by
    simp only [score,Finset.card_empty,Nat.add_zero,Finset.empty_union,Nat.cast_min,Nat.cast_add,
      tripleD,pairD,rectU,←mul_add,minScale,polYesYes]
  have An : (score (down P) (up Q) t : ℚ) =
      square n * polYesNo (coords P) (coords Q) (coords t) := by
    simp only [score,Nat.cast_min,Nat.cast_add,pairD,pairU,rectD,rectU,←mul_add,minScale,polYesNo]
  have ens (h : ℚ) {K : Nat} (val : (K:ℚ) = square n*h) (hB : B≤K) :
      (B:ℚ)/(n+1:ℚ)^2 ≤ h := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold square at val
    rw [mul_comm,←val]
    exact_mod_cast hB
  have cp : coords P = ((a:ℚ)/(n+1:ℚ),1-(a:ℚ)/(n+1:ℚ)) := by
    rw [coordCell]
    have an : a ≤ n+1 := by omega
    apply Prod.ext
    · rfl
    · change (((n+1-a : Nat):ℚ)/(n+1:ℚ)) = _
      rw [Nat.cast_sub an,Nat.cast_add,Nat.cast_one]
      field_simp
  have cq : coords Q = pos n q := coordCell q hq
  refine ⟨coords (l true),coords t,coordsUnit _,coordsUnit _,?_⟩
  rw [←cp,←cq]
  exact le_min (ens _ Ay aa) (ens _ An bb)

end Geom

end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom
open Grid PEqualNP.Outside.L_lib_2645_aux

theorem intervalFromHistories {n B : ℕ} (f : List Bool → Cell n)
    (histories : ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
      B+(Leaf.uncertain f y).card ≤ n^2) :
    let p := f []
    let q := f [true]
    let L := fun b => f [true,b]
    ∀ D U : Finset (Cell n), lower D → upper U → Disjoint D U → p∈D →
      obs q L D = obs q L Uᶜ → B ≤ D.card+U.card := by
  classical
  intro p q L D U hd hu dis pD same
  have sub : D ⊆ Uᶜ := fun i m => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis m)
  let w := obs q L D
  let y : Fin 3 → Bool := ![true,w.1,w.2]
  have trace (I : Finset (Cell n)) (pi : p∈I) (observed : w=obs q L I) :
      Leaf.sameTrace (Leaf.yesSites f y) (Leaf.noSites f y) I := by
    apply (Leaf.siteTrace _ _ _).mpr
    intro i
    have fst := congrArg Prod.fst observed
    have snd := congrArg Prod.snd observed
    change w.1=decide (q∈I) at fst
    change w.2=decide (L (decide (q∈I))∈I) at snd
    fin_cases i
    · change true=decide (p∈I); simp [pi]
    · exact fst
    · change w.2=decide (L w.1∈I)
      rw [fst]; exact snd
  have comp : Leaf.ideal Uᶜ := fun _ _ ij j => Finset.mem_compl.mpr (fun i => (Finset.mem_compl.mp j) (hu ij i))
  have fitD := (Leaf.fits_iff _ _ D).mpr ⟨hd,trace D pD rfl⟩
  have fitU := (Leaf.fits_iff _ _ Uᶜ).mpr ⟨comp,trace Uᶜ (sub pD) same⟩
  have valid : Leaf.compatible f y := fitD.2.1.trans fitD.2.2
  have inside : (D∪U)ᶜ ⊆ Leaf.uncertain f y := by
    intro x hx
    have neither := Finset.mem_compl.mp hx
    exact Finset.mem_sdiff.mpr ⟨fitU.2.2 (Finset.mem_compl.mpr (fun m => neither (Finset.mem_union_right _ m))),
      fun m => neither (Finset.mem_union_left _ (fitD.2.1 m))⟩
  have card := Finset.card_le_card inside
  rw [Finset.card_compl,Finset.card_union_of_disjoint dis] at card
  rw [Fintype.card_prod,Fintype.card_fin,←pow_two] at card
  have bd := histories y rfl valid
  omega

theorem finiteScoresOfIntervals {n B} (p q : Cell n) (L : Bool → Cell n)
    (bound : ∀ D U : Finset (Cell n), lower D → upper U → Disjoint D U → p∈D → obs q L D = obs q L Uᶜ → B ≤ D.card+U.card) :
    ∃ t : Cell n, B ≤ score (down p ∪ down q) ∅ (L true) ∧ B ≤ score (down p) (up q) t ∧ (q ∉ down p → t=L false) := by
  let D := down p
  have pd : p∈D := memDown.mpr le_rfl
  have hd : lower D := fun _ _ xy m => memDown.mpr (xy.trans (memDown.mp m))
  have hu : upper (∅ : Finset (Cell n)) := fun _ _ _ m => (Finset.notMem_empty _ m).elim
  have noUp : upper (up q) := fun _ _ xy m => memUp.mpr ((memUp.mp m).trans xy)
  have yes := lastScore p q L bound (D∪down q) ∅ (lowerAdd hd q) hu
    (by simp) (Finset.mem_union_left _ pd) true (Finset.mem_union_right _ (memDown.mpr le_rfl))
  by_cases fq : q∈D
  · refine ⟨L true,yes,?_,fun h => (h fq).elim⟩
    have same : D ∪ down q = D := Finset.union_eq_left.mpr (fun _ m => hd (memDown.mp m) fq)
    rw [same] at yes
    exact yes.trans (score_mono Finset.Subset.rfl (Finset.empty_subset _) _)
  · refine ⟨L false,yes,?_,fun _ => rfl⟩
    have du : Disjoint D (up q) := Finset.disjoint_left.mpr (fun _ m e => fq (hd (memUp.mp e) m))
    exact lastScore p q L bound D (up q) hd noUp du pd false (memUp.mpr le_rfl)

theorem tracesToArea {n B : ℕ} (f : List Bool → Cell n)
    (histories : ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y → B+(Leaf.uncertain f y).card≤n^2) :
    ∃ t : Cell n, (B:ℚ)/square n ≤ min
      (polYesYes (coords (f [])) (coords (f [true])) (coords (f [true,true])))
      (polYesNo (coords (f [])) (coords (f [true])) (coords t)) ∧
      (f [true] ∉ down (f []) → t=f [true,false]) := by
  let p := f []
  let q := f [true]
  let L (b : Bool) := f [true,b]
  obtain ⟨t,aa,bb,realized⟩ := finiteScoresOfIntervals p q L (intervalFromHistories f histories)
  have Ay : (score (down p ∪ down q) ∅ (L true) : ℚ) = square n * polYesYes (coords p) (coords q) (coords (L true)) := by
    simp only [score,Finset.card_empty,Nat.add_zero,Finset.empty_union,Nat.cast_min,Nat.cast_add,
      tripleD,pairD,rectU,←mul_add,minScale,polYesYes]
  have An : (score (down p) (up q) t : ℚ) = square n * polYesNo (coords p) (coords q) (coords t) := by
    simp only [score,Nat.cast_min,Nat.cast_add,pairD,pairU,rectD,rectU,←mul_add,minScale,polYesNo]
  have ens (h : ℚ) {K : ℕ} (val : (K:ℚ)=square n*h) (hB : B≤K) : (B:ℚ)/square n≤h := by
    apply (div_le_iff₀ (show 0<square n by unfold square; positivity)).mpr
    rw [mul_comm,←val]; exact_mod_cast hB
  exact ⟨t,le_min (ens _ Ay aa) (ens _ An bb),realized⟩

end PEqualNP.Outside.L_lib_2645.Geometry.Geom

namespace PEqualNP.Outside.L_lib_2645.Geometry
open PEqualNP.Outside.L_lib_2645_aux

namespace Geom
open Grid

def residualFloor (n r Q : ℕ) := n^2-(Q-3)/r

theorem forcedFromBudget {n r Q : ℕ} (hr : 0<r) (f : List Bool → Cell n)
    (budget : ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
      3+r*(Leaf.uncertain f y).card+Leaf.tip f y≤Q) :
    ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y → residualFloor n r Q+(Leaf.uncertain f y).card≤n^2 := by
  intro y first compatible
  have c := budget y first compatible
  have div : (Leaf.uncertain f y).card ≤ (Q-3)/r :=
    (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)
  have cap := Finset.card_le_univ (Leaf.uncertain f y)
  rw [Fintype.card_prod,Fintype.card_fin,←pow_two] at cap
  unfold residualFloor; omega

theorem residualNear {n r Q : ℕ} {δ L : ℝ} (hr : 0<r) (hq : 3≤Q)
    (bound : ((Q:ℝ)-4)/(r:ℝ)-((n:ℝ)^2-δ*((n:ℝ)+1)^2)≤L) :
    δ*((n:ℝ)+1)^2-(L+1) ≤ (residualFloor n r Q:ℝ) := by
  have mul := Nat.div_mul_le_self (Q-3) r
  have cast : (((Q-3)/r:ℕ):ℝ)*(r:ℝ) ≤ (Q:ℝ)-3 := by
    have q : ((Q-3:ℕ):ℝ)=(Q:ℝ)-3 := Nat.cast_sub hq
    rw [←q]; exact_mod_cast mul
  have sp : 0<(r:ℝ) := by exact_mod_cast hr
  have big : 1≤(r:ℝ) := by exact_mod_cast hr
  have Braw : n^2 ≤ residualFloor n r Q+(Q-3)/r := by unfold residualFloor; omega
  have asR : (n:ℝ)^2 ≤ (residualFloor n r Q:ℝ)+(((Q-3)/r:ℕ):ℝ) := by exact_mod_cast Braw
  have q' : (Q:ℝ)-4 ≤ (L+((n:ℝ)^2-δ*((n:ℝ)+1)^2))*(r:ℝ) := (div_le_iff₀ sp).mp (by linarith only [bound])
  have upper : (((Q-3)/r:ℕ):ℝ) ≤ L+((n:ℝ)^2-δ*((n:ℝ)+1)^2)+1 := by
    apply (le_of_mul_le_mul_right _ sp : _)
    linarith only [cast,q',big,show (L+((n:ℝ)^2-δ*((n:ℝ)+1)^2)+1)*(r:ℝ)=(L+((n:ℝ)^2-δ*((n:ℝ)+1)^2))*(r:ℝ)+(r:ℝ) by ring]
  linarith only [upper,asR]

theorem physicalScores {b t z : ℕ} (hb : 0<b) (ht : 2≤t) {L : ℝ} (loss : trueLoss b t z≤L) :
    let n := b+1
    let r := 2*t+z-3
    let B := residualFloor n r (Mesh.fixedBudget b hb t z)
    ∃ (a : Fin n) (f : List Bool → Cell n) (v : Cell n),
      2*(a.val+1)≤n+1 ∧ f []=(a,a.rev) ∧ (dens*((n:ℝ)+1)^2-(L+1)≤(B:ℝ)) ∧
      (B:ℚ)/square n ≤ min (polYesYes (coords (f [])) (coords (f [true])) (coords (f [true,true])))
        (polYesNo (coords (f [])) (coords (f [true])) (coords v)) ∧
      (f [true] ∉ down (f []) → v=f [true,false]) ∧
      ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
        3+r*(Leaf.uncertain f y).card+Leaf.tip f y≤Mesh.fixedBudget b hb t z := by
  intro n r B
  obtain ⟨a,f,small,root,all⟩ := Mesh.physicalOptimalHalf hb ht (z:=z)
  have pos : 0<r := by dsimp [r]; omega
  obtain ⟨v,geom,actual⟩ := tracesToArea f (forcedFromBudget pos f all)
  refine ⟨a,f,v,small,root,?_,geom,actual,all⟩
  apply residualNear pos (by unfold Mesh.fixedBudget; omega)
  unfold trueLoss at loss
  rw [publicBudget_width hb] at loss
  convert loss using 1 <;> dsimp [n,r] <;> push_cast <;> ring

end Geom
end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Certificates
open PEqualNP.Outside.L_lib_2645.Geometry
def polLoc (a : ℚ) (q s t : PolPt) : Prop :=
  (a,1-a) ≤ q ∧ q.1 ≤ q.2 ∧
  polYesYes (a,1-a) q s ≤ q.1*q.2+(1-q.1)/4 ∧
  polYesNo (a,1-a) q t ≤ a*(1-a)+(1-q.1)*(1-q.2)+(1-a)*q.2/4

def polBoxBound (d : PolBox) : Prop :=
  ∀ {a : ℚ} {q s t : PolPt}, d.In a q → polUnit s → polUnit t →
    48714/100000 ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) → polLoc a q s t

theorem polTipSound {d : PolBox} (mode : Nat) (u : d.Unit) (ok : polTip mode d = true) : polBoxBound d := by
  intro a q s t mem us ut high
  obtain ⟨al,ah,xl,xh,yl,yh⟩ := mem
  obtain ⟨a₀,_,a₁,x₀,_,x₁,y₀,_,y₁⟩ := u
  let r : PolPt := (a,1-a)
  let R : PolPt := (d.ah,1-d.al)
  let Q : PolPt := (d.xh,d.yh)
  let P : PolPt := (d.xl,d.yl)
  have apos : 0 ≤ a := a₀.trans al
  have acap : a ≤ 1/2 := ah.trans a₁
  have ur : polUnit r := ⟨apos,by dsimp [r]; linarith,by dsimp [r]; linarith,by dsimp [r]; linarith⟩
  have uR : polUnit R := ⟨by dsimp [R]; linarith,by dsimp [R]; linarith,
    by dsimp [R]; linarith,by dsimp [R]; linarith⟩
  have uq : polUnit q := ⟨x₀.trans xl,xh.trans x₁,y₀.trans yl,yh.trans y₁⟩
  have uQ : polUnit Q := ⟨uq.1.trans xh,x₁,uq.2.2.1.trans yh,y₁⟩
  have uP : polUnit P := ⟨x₀,xl.trans uq.2.1,y₀,yl.trans uq.2.2.2⟩
  have rR : r ≤ R := ⟨ah,sub_le_sub_left al _⟩
  let bound := polLoc a q s t
  change bound
  have cert (low : min (polYesYes r q s) (polYesNo r q t) ≤ traceCut) : bound := by
    have smaller : traceCut < 48714/100000 := by norm_num [traceCut]
    exact False.elim (not_lt_of_ge high (low.trans_lt smaller))
  have py {b : CellBox} (cover : traceLast true R Q b = true) (inside : b.Has s.1 s.2) : bound := by
    apply cert
    apply (min_le_left _ _).trans
    apply (polYYMono rR ⟨xh,yh⟩ ur uR uq uQ us).trans
    exact traceLastSound us inside cover
  have pn {b : CellBox} (cover : traceLast false R P b = true) (inside : b.Has t.1 t.2) : bound := by
    apply cert
    apply (min_le_right _ _).trans
    apply (polYNMono rR ⟨xl,yl⟩ ur uR uq uP ut).trans
    exact traceLastSound ut inside cover
  cases mode with
  | zero => exact py ok us
  | succ mode => cases mode with
    | zero => exact pn ok ut
    | succ mode =>
      simp only [polTip,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨ox,oy,oxy⟩,ys₁⟩,ys₂⟩,nt₁⟩,nt₂⟩ := ok
      by_cases c₁ : s.1 ≤ d.xh
      · exact py ys₁ ⟨us.1,c₁,us.2.2.1,us.2.2.2⟩
      by_cases c₂ : d.yl ≤ s.2
      · exact py ys₂ ⟨us.1,us.2.1,c₂,us.2.2.2⟩
      by_cases c₃ : t.1 ≤ d.xh
      · exact pn nt₁ ⟨ut.1,c₃,ut.2.2.1,ut.2.2.2⟩
      by_cases c₄ : 1-d.ah ≤ t.2
      · exact pn nt₂ ⟨ut.1,ut.2.1,c₄,ut.2.2.2⟩
      have above : (a,1-a) ≤ q := ⟨ah.trans (ox.trans xl), by dsimp; linarith⟩
      exact ⟨above,xh.trans (oxy.trans yl),polSharpYes above (by linarith) (by linarith) us,
        polSharpNo above (by linarith) (by dsimp; linarith) ur ut⟩

theorem polRunSound (plan : PolPlan) {d : PolBox} (u : d.Unit)
    (ok : polRun plan d = true) : polBoxBound d := by
  induction plan generalizing d with
  | tip m => exact polTipSound m u ok
  | fork l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ul,ur⟩ := polCutUnit u
    intro a q s t mem us ut high
    rcases polCutCover mem with m | m
    · exact il ul hl m us ut high
    · exact ir ur hr m us ut high

theorem polLocalOf (plan : PolPlan) (checked : polRun plan polInitial = true)
    {a : ℚ} {q s t : PolPt} (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (uq : polUnit q) (us : polUnit s) (ut : polUnit t)
    (high : 48714/100000 ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t)) :
    (a,1-a) ≤ q ∧ q.1 ≤ q.2 ∧
      polYesYes (a,1-a) q s ≤ q.1*q.2+(1-q.1)/4 ∧
      polYesNo (a,1-a) q t ≤ a*(1-a)+(1-q.1)*(1-q.2)+(1-a)*q.2/4 := by
  have u : polInitial.Unit := by norm_num [polInitial,PolBox.Unit]
  exact polRunSound plan u checked ⟨a0,a1,uq.1,uq.2.1,uq.2.2.1,uq.2.2.2⟩ us ut high
theorem locStability {u x y v h : ℝ} (ym : 1/2 ≤ y) (y1 : y ≤ 1)
    (h1 : h ≤ 1) (he : 2*h^2-75*h+52=0)
    (yy : v ≤ x*y+(1-x)/4) (yn : v ≤ u*(1-u)+(1-x)*(1-y)+(1-u)*y/4) :
    v+(71/64)*(y-h)^2+(1/3)*(u-(1/2-y/8))^2 ≤ polCubic h := by
  have bal : polYY (polBalance u y) y = polYN u (polBalance u y) y := by
    unfold polYY polYN polBalance
    ring
  have bound : v ≤ polYY (polBalance u y) y := by
    rcases le_total x (polBalance u y) with le | le
    · unfold polYY
      nlinarith only [yy,mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ y-1/4 by linarith only [ym])]
    · rw [bal]
      unfold polYN
      nlinarith only [yn,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr y1)]
  have gain : polYY (polBalance u y) y + (4/3)*(y-1/4)*(u-(1/2-y/8))^2 = polCubic y := by
    unfold polYY polBalance polCubic
    ring
  have penalty : polCubic h - polCubic y = (y-h)^2 * (75/64-(y+2*h)/48) := by
    unfold polCubic
    linear_combination (h-y)/32 * he
  have a := mul_nonneg (show 0 ≤ y-1/2 by linarith only [ym]) (sq_nonneg (u-(1/2-y/8)))
  have b := mul_nonneg (sq_nonneg (y-h)) (show 0 ≤ 3-y-2*h by linarith only [y1,h1])
  nlinarith only [bound,gain,penalty,a,b]
theorem locCombine (loc : polBoxBound polInitial)
    (n a X Y B : Nat) (ha : 2*a ≤ n+1) (hx : X ≤ n) (hy : Y ≤ n)
    (budget : 48714*(n+1)^2 ≤ 100000*B)
    (bridge : ∃ s t : PolPt, polUnit s ∧ polUnit t ∧
      (B:ℚ)/((n:ℚ)+1)^2 ≤ min
        (polYesYes ((a:ℚ)/((n:ℚ)+1),1-(a:ℚ)/((n:ℚ)+1)) ((X:ℚ)/((n:ℚ)+1),(Y:ℚ)/((n:ℚ)+1)) s)
        (polYesNo ((a:ℚ)/((n:ℚ)+1),1-(a:ℚ)/((n:ℚ)+1)) ((X:ℚ)/((n:ℚ)+1),(Y:ℚ)/((n:ℚ)+1)) t)) :
    let S : ℝ := (n:ℝ)+1
    let u : ℝ := a/S
    let x : ℝ := X/S
    let y : ℝ := Y/S
    let v : ℝ := B/S^2
    let h : ℝ := (75-Real.sqrt 5209)/4
    u ≤ x ∧ 1-u ≤ y ∧ x ≤ y ∧ v ≤ x*y+(1-x)/4 ∧
      v ≤ u*(1-u)+(1-x)*(1-y)+(1-u)*y/4 ∧
      v+(71/64)*(y-h)^2+(1/3)*(u-(1/2-y/8))^2 ≤ polCubic h := by
  obtain ⟨s,t,us,ut,bl⟩ := bridge
  let S : ℚ := (n:ℚ)+1
  let a' : ℚ := a/S
  let q : PolPt := ((X:ℚ)/S,(Y:ℚ)/S)
  let v : ℚ := (B:ℚ)/S^2
  have pos : 0<S := by dsimp [S]; positivity
  have a0 : 0 ≤ a' := div_nonneg (Nat.cast_nonneg _) pos.le
  have half : a' ≤ 1/2 := by
    apply (div_le_iff₀ pos).mpr
    have h : (2:ℚ)*a ≤ (n:ℚ)+1 := by exact_mod_cast ha
    dsimp [S]; linarith
  have qu : polUnit q := by
    have Xb : (X:ℚ) ≤ n := by exact_mod_cast hx
    have Yb : (Y:ℚ) ≤ n := by exact_mod_cast hy
    refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr ?_,
      div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_iff₀ pos).mpr ?_⟩ <;> dsimp [S] <;> linarith
  have thresh : 48714/100000 ≤ v := by
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    have lifted : (48714:ℚ)*((n:ℚ)+1)^2 ≤ 100000*(B:ℚ) := by exact_mod_cast budget
    dsimp [S]; linarith only [lifted]
  have lb : v ≤ min (polYesYes (a',1-a') q s) (polYesNo (a',1-a') q t) := bl
  obtain ⟨rq,xy,yy,yn⟩ := loc ⟨a0,half,qu.1,qu.2.1,qu.2.2.1,qu.2.2.2⟩ us ut (thresh.trans lb)
  have rx : a' ≤ q.1 := rq.1
  have ry : 1-a' ≤ q.2 := rq.2
  have byy := (lb.trans (min_le_left _ _)).trans yy
  have byn := (lb.trans (min_le_right _ _)).trans yn
  have yr : 1/2 ≤ q.2 := by linarith only [ry,half]
  have yr1 := qu.2.2.2
  let h : ℝ := (75-Real.sqrt 5209)/4
  have he : 2*h^2-75*h+52=0 := by
    dsimp [h]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)]
  have h1 : h ≤ 1 := by
    dsimp [h]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209),Real.sqrt_nonneg (5209:ℝ)]
  dsimp only
  dsimp only [v,a',q,S] at rx ry xy byy byn yr yr1
  have Rrx := (Rat.cast_le (K:=ℝ)).mpr rx
  have Rry := (Rat.cast_le (K:=ℝ)).mpr ry
  have Rxy := (Rat.cast_le (K:=ℝ)).mpr xy
  have Rbyy := (Rat.cast_le (K:=ℝ)).mpr byy
  have Rbyn := (Rat.cast_le (K:=ℝ)).mpr byn
  have Ryr := (Rat.cast_le (K:=ℝ)).mpr yr
  have Ryr1 := (Rat.cast_le (K:=ℝ)).mpr yr1
  push_cast at Rrx Rry Rxy Rbyy Rbyn Ryr Ryr1
  refine ⟨Rrx,Rry,Rxy,Rbyy,Rbyn,?_⟩
  exact locStability Ryr Ryr1 h1 he Rbyy Rbyn
noncomputable def locHeight : ℝ := (75-Real.sqrt 5209)/4

theorem peakDensity : polCubic locHeight = (5209*Real.sqrt 5209-375203)/1536 := by
  unfold polCubic locHeight
  linear_combination -(Real.sqrt 5209)/3072 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)

private theorem locShape : locHeight ≤ 23/32 ∧ 2*locHeight^2-75*locHeight+52=0 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
  have pos := Real.sqrt_nonneg (5209:ℝ)
  unfold locHeight
  constructor
  · by_contra! bad
    have a : 0 < (577/8-Real.sqrt 5209)*(577/8+Real.sqrt 5209) :=
      mul_pos (by linarith only [bad]) (by linarith only [pos])
    nlinarith only [sq,a]
  · nlinarith only [sq]

private theorem locateUnit {e u x y v : ℝ} (tiny : e ≤ 1/1024) (mid : 1/2 ≤ y)
    (near : polCubic locHeight-e ≤ v)
    (yy : v ≤ x*y+(1-x)/4) (yn : v ≤ u*(1-u)+(1-x)*(1-y)+(1-u)*y/4)
    (st : v+(71/64)*(y-locHeight)^2+(1/3)*(u-(1/2-y/8))^2 ≤ polCubic locHeight) :
    (y-locHeight)^2 ≤ e ∧ |x-polSecond y| ≤ 4*e := by
  obtain ⟨hheight,eqh⟩ := locShape
  have dy : (y-locHeight)^2 ≤ e := by
    nlinarith only [near,st,sq_nonneg (y-locHeight),sq_nonneg (u-(1/2-y/8))]
  have ceiling : y ≤ 3/4 := by
    by_contra! bad
    have positive : 0 < (y-locHeight-1/32)*(y-locHeight+1/32) :=
      mul_pos (by linarith only [bad,hheight]) (by linarith only [bad,hheight])
    nlinarith only [positive,dy,tiny]
  have peak := polPointwise locHeight y eqh (by linarith only [hheight]) (by linarith only [ceiling])
  have ay : polSecond y*y+(1-polSecond y)/4 = polCubic y := by unfold polSecond polCubic; ring
  have an : u*(1-u)+(1-polSecond y)*(1-y)+(1-u)*y/4+(u-(1/2-y/8))^2 = polCubic y := by
    unfold polSecond polCubic
    ring
  refine ⟨dy,?_⟩
  rcases le_total x (polSecond y) with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    nlinarith only [yy,ay,peak,near,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr mid)]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    nlinarith only [yn,an,peak,near,sq_nonneg (u-(1/2-y/8)),
      mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ceiling)]

theorem locateGrid {S E u v X Y : ℝ} (hS : 0<S) (tiny : E/S^2 ≤ 1/1024)
    (mid : 1/2 ≤ Y/S) (near : (5209*Real.sqrt 5209-375203)/1536-E/S^2 ≤ v)
    (yy : v ≤ (X/S)*(Y/S)+(1-X/S)/4)
    (yn : v ≤ u*(1-u)+(1-X/S)*(1-Y/S)+(1-u)*(Y/S)/4)
    (st : v+(71/64)*(Y/S-locHeight)^2+(1/3)*(u-(1/2-(Y/S)/8))^2 ≤ polCubic locHeight) :
    (Y-locHeight*S)^2 ≤ E ∧ |X-S*polSecond (Y/S)| ≤ 4*E/S := by
  rw [←peakDensity] at near
  obtain ⟨dy,dx⟩ := locateUnit tiny mid near yy yn st
  have sqe : (Y-locHeight*S)^2 = (Y/S-locHeight)^2*S^2 := by
    field_simp
  have scale : X-S*polSecond (Y/S) = (X/S-polSecond (Y/S))*S := by
    field_simp
  refine ⟨sqe ▸ (le_div_iff₀ (sq_pos_of_pos hS)).mp dy,?_⟩
  rw [scale,abs_mul,abs_of_pos hS]
  calc
    _ ≤ 4*(E/S^2)*S := mul_le_mul_of_nonneg_right dx hS.le
    _ = 4*E/S := by field_simp

end PEqualNP.Outside.L_lib_2645.Certificates

namespace PEqualNP.Outside.L_lib_2645.Certificates
open PEqualNP.Outside.L_lib_2645.Geometry
def sidePoly0 (a y : ℚ) := 12*(1-y)*traceCut -
  (3-4*y)*(1-y+a*(1-a-y))^2 -16*(1-y)*y*(a*(1-a)+1-y-a/4)
def sidePoly1 (a y : ℚ) := 64*y^2*(1-a)*(traceCut-a*(1-a))-
  (4*y*(1-a+(1-y))-4*(1-y)*traceCut+(1-y+a*(1-a-y))^2)^2

private theorem sidePoly0b0 (a y : ℚ) (a0 : (1/4) ≤ a) (a1 : a ≤ (5/16))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (11/32)) : 0 < sidePoly0 a y := by
  let la := a - (1/4)
  let ha := (5/16) - a
  let ly := y - (1/4)
  let hy := (11/32) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(191264867745792*hy^3+384408093720576*ly*hy^2+269671184203776*ly^2*hy+69788758228992*ly^3)+
      la*ha^3*(679862670983168*hy^3+1304160374882304*ly*hy^2+862492736815104*ly^2*hy+211670232915968*ly^3)+
      la^2*ha^2*(912888406474752*hy^3+1667856562323456*ly*hy^2+1030142305222656*ly^2*hy+236045749373952*ly^3)+
      la^3*ha*(551453070983168*hy^3+961363574882304*ly*hy^2+551889536815104*ly^2*hy+116339832915968*ly^3)+
      la^4*(127136867745792*hy^3+213187293720576*ly*hy^2+114501584203776*ly^2*hy+22154758228992*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b1 (a y : ℚ) (a0 : (1/4) ≤ a) (a1 : a ≤ (5/16))
    (y0 : (11/32) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly0 a y := by
  let la := a - (1/4)
  let ha := (5/16) - a
  let ly := y - (11/32)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(69788758228992*hy^3+149061365170176*ly*hy^2+143188455653376*ly^2*hy+57176648712192*ly^3)+
      la*ha^3*(211670232915968*hy^3+407528660680704*ly*hy^2+394232222613504*ly^2*hy+171848994848768*ly^3)+
      la^2*ha^2*(236045749373952*hy^3+386132191021056*ly*hy^2+379836333920256*ly^2*hy+190621492273152*ly^3)+
      la^3*ha*(116339832915968*hy^3+146149460680704*ly*hy^2+149883422613504*ly^2*hy+94434594848768*ly^3)+
      la^4*(22154758228992*hy^3+18426965170176*ly*hy^2+21038055653376*ly^2*hy+18469448712192*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b2 (a y : ℚ) (a0 : (5/16) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (11/32)) : 0 < sidePoly0 a y := by
  let la := a - (5/16)
  let ha := (3/8) - a
  let ly := y - (1/4)
  let hy := (11/32) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(127136867745792*hy^3+213187293720576*ly*hy^2+114501584203776*ly^2*hy+22154758228992*ly^3)+
      la*ha^3*(465641870983168*hy^3+744134774882304*ly*hy^2+364123136815104*ly^2*hy+60898232915968*ly^3)+
      la^2*ha^2*(655454806474752*hy^3+1016170162323456*ly*hy^2+466843105222656*ly^2*hy+69720949373952*ly^3)+
      la^3*ha*(422633870983168*hy^3+652896374882304*ly*hy^2+299452736815104*ly^2*hy+45387032915968*ly^3)+
      la^4*(105658467745792*hy^3+167601693720576*ly*hy^2+82163984203776*ly^2*hy+14388758228992*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b3 (a y : ℚ) (a0 : (5/16) ≤ a) (a1 : a ≤ (11/32))
    (y0 : (11/32) ≤ y) (y1 : y ≤ (25/64)) : 0 < sidePoly0 a y := by
  let la := a - (5/16)
  let ha := (11/32) - a
  let ly := y - (11/32)
  let hy := (25/64) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(2835809053310976*hy^3+5433039350857728*ly*hy^2+3979400341782528*ly^2*hy+1281427644235776*ly^3)+
      la*ha^3*(9569105013243904*hy^3+16752829403430912*ly*hy^2+11217172567130112*ly^2*hy+3634107376943104*ly^3)+
      la^2*ha^2*(12331014319865856*hy^3+19550012105146368*ly*hy^2+11637275650695168*ly^2*hy+3824753065414656*ly^3)+
      la^3*ha*(7298282613243904*hy^3+10574154203430912*ly*hy^2+5540615767130112*ly^2*hy+1872747376943104*ly^3)+
      la^4*(1700397853310976*hy^3+2343452150857728*ly*hy^2+1140651541782528*ly^2*hy+400526844235776*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b4 (a y : ℚ) (a0 : (5/16) ≤ a) (a1 : a ≤ (11/32))
    (y0 : (25/64) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly0 a y := by
  let la := a - (5/16)
  let ha := (11/32) - a
  let ly := y - (25/64)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(1281427644235776*hy^3+3709165523632128*ly*hy^2+4892569714556928*ly^2*hy+2364089435160576*ly^3)+
      la*ha^3*(3634107376943104*hy^3+10587471694528512*ly*hy^2+15493427658227712*ly^2*hy+8140722540642304*ly^3)+
      la^2*ha^2*(3824753065414656*hy^3+11311242741792768*ly*hy^2+18897946287341568*ly^2*hy+10817931810963456*ly^3)+
      la^3*ha*(1872747376943104*hy^3+5695868494528512*ly*hy^2+10884659658227712*ly^2*hy+6669541740642304*ly^3)+
      la^4*(400526844235776*hy^3+1262509523632128*ly*hy^2+2587168114556928*ly^2*hy+1628115035160576*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b5 (a y : ℚ) (a0 : (11/32) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (11/32) ≤ y) (y1 : y ≤ (25/64)) : 0 < sidePoly0 a y := by
  let la := a - (11/32)
  let ha := (3/8) - a
  let ly := y - (11/32)
  let hy := (25/64) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(1700397853310976*hy^3+2343452150857728*ly*hy^2+1140651541782528*ly^2*hy+400526844235776*ly^3)+
      la*ha^3*(6304900213243904*hy^3+8173463003430912*ly*hy^2+3584596567130112*ly^2*hy+1331467376943104*ly^3)+
      la^2*ha^2*(9350867119865856*hy^3+12347938505146368*ly*hy^2+5769218050695168*ly^2*hy+2200913065414656*ly^3)+
      la^3*ha*(6588292213243904*hy^3+9547837403430912*ly*hy^2+5345390167130112*ly^2*hy+2008795376943104*ly^3)+
      la^4*(1841761053310976*hy^3+3029429750857728*ly*hy^2+2019656341782528*ly^2*hy+738675644235776*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b6 (a y : ℚ) (a0 : (11/32) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (25/64) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly0 a y := by
  let la := a - (11/32)
  let ha := (3/8) - a
  let ly := y - (25/64)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(400526844235776*hy^3+1262509523632128*ly*hy^2+2587168114556928*ly^2*hy+1628115035160576*ly^3)+
      la*ha^3*(1331467376943104*hy^3+4404207694528512*ly*hy^2+9812685258227712*ly^2*hy+6355378540642304*ly^3)+
      la^2*ha^2*(2200913065414656*hy^3+7436260341792768*ly*hy^2+15682023087341568*ly^2*hy+9875442210963456*ly^3)+
      la^3*ha*(2008795376943104*hy^3+6707382094528512*ly*hy^2+12271821258227712*ly^2*hy+7196184940642304*ly^3)+
      la^4*(738675644235776*hy^3+2412397523632128*ly*hy^2+3814912114556928*ly^2*hy+2047878235160576*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b7 (a y : ℚ) (a0 : (1/4) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (7/16) ≤ y) (y1 : y ≤ (5/8)) : 0 < sidePoly0 a y := by
  let la := a - (1/4)
  let ha := (3/8) - a
  let ly := y - (7/16)
  let hy := (5/8) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(446692568064*hy^3+1782913492992*ly*hy^2+3294949281792*ly^2*hy+1537528356864*ly^3)+
      la*ha^3*(898370272256*hy^3+4714853971968*ly*hy^2+10870997127168*ly^2*hy+5423713427456*ly^3)+
      la^2*ha^2*(581655408384*hy^3+5030480957952*ly*hy^2+14282095690752*ly^2*hy+7470770141184*ly^3)+
      la^3*ha*(256970272256*hy^3+3046853971968*ly*hy^2+9126197127168*ly^2*hy+4818913427456*ly^3)+
      la^4*(124992568064*hy^3+943513492992*ly*hy^2+2416549281792*ly^2*hy+1233528356864*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b8 (a y : ℚ) (a0 : (3/8) ≤ a) (a1 : a ≤ (7/16))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (11/32)) : 0 < sidePoly0 a y := by
  let la := a - (3/8)
  let ha := (7/16) - a
  let ly := y - (1/4)
  let hy := (11/32) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(105658467745792*hy^3+167601693720576*ly*hy^2+82163984203776*ly^2*hy+14388758228992*ly^3)+
      la*ha^3*(422633870983168*hy^3+687917174882304*ly*hy^2+357859136815104*ly^2*hy+69723032915968*ly^3)+
      la^2*ha^2*(655454806474752*hy^3+1121232562323456*ly*hy^2+642062305222656*ly^2*hy+142728949373952*ly^3)+
      la^3*ha*(465641870983168*hy^3+849043574882304*ly*hy^2+539063936815104*ly^2*hy+133781432915968*ly^3)+
      la^4*(127136867745792*hy^3+248054493720576*ly*hy^2+172629584203776*ly^2*hy+46365958228992*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b9 (a y : ℚ) (a0 : (3/8) ≤ a) (a1 : a ≤ (7/16))
    (y0 : (11/32) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly0 a y := by
  let la := a - (3/8)
  let ha := (7/16) - a
  let ly := y - (11/32)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(14388758228992*hy^3+4168565170176*ly*hy^2+11610855653376*ly^2*hy+15999048712192*ly^3)+
      la*ha^3*(69723032915968*hy^3+60479060680704*ly*hy^2+93157022613504*ly^2*hy+79548194848768*ly^3)+
      la^2*ha^2*(142728949373952*hy^3+214311391021056*ly*hy^2+265730733920256*ly^2*hy+160592692273152*ly^3)+
      la^3*ha*(133781432915968*hy^3+263624660680704*ly*hy^2+298165022613504*ly^2*hy+146440994848768*ly^3)+
      la^4*(46365958228992*hy^3+105566165170176*ly*hy^2+113927655653376*ly^2*hy+49381448712192*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b10 (a y : ℚ) (a0 : (7/16) ≤ a) (a1 : a ≤ (1/2))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly0 a y := by
  let la := a - (7/16)
  let ha := (1/2) - a
  let ly := y - (1/4)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(15892108468224*hy^3+14337298025472*ly*hy^2+9963870646272*ly^2*hy+6172681089024*ly^3)+
      la*ha^3*(68931633872896*hy^3+77053192101888*ly*hy^2+60085082585088*ly^2*hy+31076324356096*ly^3)+
      la^2*ha^2*(114111050809344*hy^3+152736588152832*ly*hy^2+127588023877632*ly^2*hy+58387686534144*ly^3)+
      la^3*ha*(84982833872896*hy^3+131609992101888*ly*hy^2+114716282585088*ly^2*hy+48217124356096*ly^3)+
      la^4*(23908108468224*hy^3+41580898025472*ly*hy^2+37242270646272*ly^2*hy+14731081089024*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly0b11 (a y : ℚ) (a0 : (3/8) ≤ a) (a1 : a ≤ (1/2))
    (y0 : (7/16) ≤ y) (y1 : y ≤ (5/8)) : 0 < sidePoly0 a y := by
  let la := a - (3/8)
  let ha := (1/2) - a
  let ly := y - (7/16)
  let hy := (5/8) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly0 a y-(1/100000000))*10546875 =
      ha^4*(124992568064*hy^3+943513492992*ly*hy^2+2416549281792*ly^2*hy+1233528356864*ly^3)+
      la*ha^3*(742970272256*hy^3+4501253971968*ly*hy^2+10206197127168*ly^2*hy+5049313427456*ly^3)+
      la^2*ha^2*(2039655408384*hy^3+9393680957952*ly*hy^2+17522095690752*ly^2*hy+8161970141184*ly^3)+
      la^3*ha*(2344370272256*hy^3+9037253971968*ly*hy^2+14072597127168*ly^2*hy+6105313427456*ly^3)+
      la^4*(920692568064*hy^3+3196513492992*ly*hy^2+4336549281792*ly^2*hy+1758328356864*ly^3) := by
    unfold sidePoly0
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly0 a y-(1/100000000))*10546875 := by rw [e]; positivity
  linarith only [nn]

theorem sidePoly0Pos (a y : ℚ) (a0 : 1/4 ≤ a) (a1 : a ≤ 1/2) (y0 : 1/4 ≤ y) (y1 : y ≤ 5/8) : 0 < sidePoly0 a y := by
  by_cases cut0 : a ≤ (3/8)
  · by_cases cut1 : y ≤ (7/16)
    · by_cases cut2 : a ≤ (5/16)
      · by_cases cut3 : y ≤ (11/32)
        · apply sidePoly0b0 <;> linarith
        · apply sidePoly0b1 <;> linarith
      · by_cases cut3 : y ≤ (11/32)
        · apply sidePoly0b2 <;> linarith
        · by_cases cut4 : a ≤ (11/32)
          · by_cases cut5 : y ≤ (25/64)
            · apply sidePoly0b3 <;> linarith
            · apply sidePoly0b4 <;> linarith
          · by_cases cut5 : y ≤ (25/64)
            · apply sidePoly0b5 <;> linarith
            · apply sidePoly0b6 <;> linarith
    · apply sidePoly0b7 <;> linarith
  · by_cases cut1 : y ≤ (7/16)
    · by_cases cut2 : a ≤ (7/16)
      · by_cases cut3 : y ≤ (11/32)
        · apply sidePoly0b8 <;> linarith
        · apply sidePoly0b9 <;> linarith
      · apply sidePoly0b10 <;> linarith
    · apply sidePoly0b11 <;> linarith
private theorem sidePoly1b0 (a y : ℚ) (a0 : (1/4) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly1 a y := by
  let la := a - (1/4)
  let ha := (3/8) - a
  let ly := y - (1/4)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly1 a y-(1/100000000))*19775390625 =
      ha^8*(67691475067557904384*hy^4+247291240734307385344*ly*hy^3+294536559759565258752*ly^2*hy^2+159035021840647979008*ly^3*hy+42127011747832201216*ly^4)+
      la*ha^7*(481340998489391235072*hy^4+1699952361665307082752*ly*hy^3+1895001552029290070016*ly^2*hy^2+931928473790527832064*ly^3*hy+240273996937153609728*ly^4)+
      la^2*ha^6*(1505054270605861322752*hy^4+5135550234710750789632*ly*hy^3+5313891106928243245056*ly^2*hy^2+2307213118958815412224*ly^3*hy+572154880135461634048*ly^4)+
      la^3*ha^5*(2710216414958666645504*hy^4+8947040105866685579264*ly*hy^3+8550743567658214490112*ly^2*hy^2+3151579720477118824448*ly^3*hy+737839979726923268096*ly^4)+
      la^4*ha^4*(3083470811150685306880*hy^4+9888492475977516974080*ly*hy^3+8750693039212576112640*ly^2*hy^2+2633319588724782530560*ly^3*hy+567230293339038085120*ly^4)+
      la^5*ha^3*(2276587555787850645504*hy^4+7144564954293693579264*ly*hy^3+5942219612343526490112*ly^2*hy^2+1450281681712062824448*ly^3*hy+283166487874379268096*ly^4)+
      la^6*ha^2*(1068090757343781322752*hy^4+3314744815432414789632*ly*hy^3+2669596425760883245056*ly^2*hy^2+576056487239391412224*ly^3*hy+108394505567141634048*ly^4)+
      la^7*ha*(291690579883311235072*hy^4+906529361042203082752*ly*hy^3+736217068491370070016*ly^2*hy^2+168707477800511832064*ly^3*hy+35038250468033609728*ly^4)+
      la^8*(35528218951333904384*hy^4+112007952012899385344*ly*hy^3+95464572861133258752*ly^2*hy^2+26873073016583979008*ly^3*hy+6412008217016201216*ly^4) := by
    unfold sidePoly1
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly1 a y-(1/100000000))*19775390625 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly1b1 (a y : ℚ) (a0 : (1/4) ≤ a) (a1 : a ≤ (3/8))
    (y0 : (7/16) ≤ y) (y1 : y ≤ (5/8)) : 0 < sidePoly1 a y := by
  let la := a - (1/4)
  let ha := (3/8) - a
  let ly := y - (7/16)
  let hy := (5/8) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly1 a y-(1/100000000))*19775390625 =
      ha^8*(42127011747832201216*hy^4+177981072142009630720*ly*hy^3+351374710663650213888*ly^2*hy^2+370499112146808340480*ly^3*hy+153007245877335556096*ly^4)+
      la*ha^7*(240273996937153609728*hy^4+990263501706701045760*ly*hy^3+2070006635777809711104*ly^2*hy^2+2385680062954434723840*ly^3*hy+1050398643946172448768*ly^4)+
      la^2*ha^6*(572154880135461634048*hy^4+2270025922124877660160*ly*hy^3+5202329516426429988864*ly^2*hy^2+6742412929831209533440*ly^3*hy+3186291359394195570688*ly^4)+
      la^3*ha^5*(737839979726923268096*hy^4+2751140117338267320320*ly*hy^3+7349424758241659977728*ly^2*hy^2+11047856870302291066880*ly^3*hy+5611912385671975141376*ly^4)+
      la^4*ha^4*(567230293339038085120*hy^4+1904522757987522150400*ly*hy^3+6564302547000794972160*ly^2*hy^2+11665814003024615833600*ly^3*hy+6318385999672304926720*ly^4)+
      la^5*ha^3*(283166487874379268096*hy^4+815050221282971320320*ly*hy^3+4036525231056251977728*ly^2*hy^2+8282260926515795066880*ly^3*hy+4684746448868135141376*ly^4)+
      la^6*ha^2*(108394505567141634048*hy^4+291099557297741660160*ly*hy^3+1814725635935933988864*ly^2*hy^2+3919587218886953533440*ly^3*hy+2242847020681619570688*ly^4)+
      la^7*ha*(35038250468033609728*hy^4+111598525943757045760*ly*hy^3+564890212921105711104*ly^2*hy^2+1135073194294210723840*ly^3*hy+634452316848828448768*ly^4)+
      la^8*(6412008217016201216*hy^4+24422992719545630720*ly*hy^3+88114331970018213888*ly^2*hy^2+152557726177144340480*ly^3*hy+80978153709655556096*ly^4) := by
    unfold sidePoly1
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly1 a y-(1/100000000))*19775390625 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly1b2 (a y : ℚ) (a0 : (3/8) ≤ a) (a1 : a ≤ (1/2))
    (y0 : (1/4) ≤ y) (y1 : y ≤ (7/16)) : 0 < sidePoly1 a y := by
  let la := a - (3/8)
  let ha := (1/2) - a
  let ly := y - (1/4)
  let hy := (7/16) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly1 a y-(1/100000000))*19775390625 =
      ha^8*(35528218951333904384*hy^4+112007952012899385344*ly*hy^3+95464572861133258752*ly^2*hy^2+26873073016583979008*ly^3*hy+6412008217016201216*ly^4)+
      la*ha^7*(276760923338031235072*hy^4+885597871164187082752*ly*hy^3+791216097286762070016*ly^2*hy^2+261261690464831832064*ly^3*hy+67553881004225609728*ly^4)+
      la^2*ha^6*(963583161526821322752*hy^4+3168224386286302789632*ly*hy^3+3054589627328627245056*ly^2*hy^2+1223935975889631412224*ly^3*hy+336003919320485634048*ly^4)+
      la^3*ha^5*(1955134912336970645504*hy^4+6663469005129149579264*ly*hy^3+7018832385299686490112*ly^2*hy^2+3330104741347262824448*ly^3*hy+946934220839755268096*ly^4)+
      la^4*ha^4*(2521283552065885306880*hy^4+8948217021615916974080*ly*hy^3+10283824888315936112640*ly^2*hy^2+5553640000398382530560*ly^3*hy+1609974820632478085120*ly^4)+
      la^5*ha^3*(2108412643873866645504*hy^4+7799279822874045579264*ly*hy^3+9692400586026214490112*ly^2*hy^2+5753106956573118824448*ly^3*hy+1685362205547083268096*ly^4)+
      la^6*ha^2*(1112331227154981322752*hy^4+4281207770010334789632*ly*hy^3+5686280378160755245056*ly^2*hy^2+3613549089754335412224*ly^3*hy+1064618758448933634048*ly^4)+
      la^7*ha*(337282426672431235072*hy^4+1346323871888155082752*ly*hy^3+1889238002861674070016*ly^2*hy^2+1261581922863167832064*ly^3*hy+372821397217217609728*ly^4)+
      la^8*(44864730522277904384*hy^4+185013377130083385344*ly*hy^3+271527508807885258752*ly^2*hy^2+188057108189447979008*ly^3*hy+55662181989368201216*ly^4) := by
    unfold sidePoly1
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly1 a y-(1/100000000))*19775390625 := by rw [e]; positivity
  linarith only [nn]

private theorem sidePoly1b3 (a y : ℚ) (a0 : (3/8) ≤ a) (a1 : a ≤ (1/2))
    (y0 : (7/16) ≤ y) (y1 : y ≤ (5/8)) : 0 < sidePoly1 a y := by
  let la := a - (3/8)
  let ha := (1/2) - a
  let ly := y - (7/16)
  let hy := (5/8) - y
  have p₀ : 0 ≤ la := sub_nonneg.mpr a0
  have p₁ : 0 ≤ ha := sub_nonneg.mpr a1
  have p₂ : 0 ≤ ly := sub_nonneg.mpr y0
  have p₃ : 0 ≤ hy := sub_nonneg.mpr y1
  have e : (sidePoly1 a y-(1/100000000))*19775390625 =
      ha^8*(6412008217016201216*hy^4+24422992719545630720*ly*hy^3+88114331970018213888*ly^2*hy^2+152557726177144340480*ly^3*hy+80978153709655556096*ly^4)+
      la*ha^7*(67553881004225609728*hy^4+279169357568973045760*ly*hy^3+844939098599185711104*ly^2*hy^2+1305850424540098723840*ly^3*hy+661198142505660448768*ly^4)+
      la^2*ha^6*(336003919320485634048*hy^4+1464095378674253660160*ly*hy^3+3775067835682493988864*ly^2*hy^2+5115027830608169533440*ly^3*hy+2430067800279443570688*ly^4)+
      la^3*ha^5*(946934220839755268096*hy^4+4245369025370779320320*ly*hy^3+9764625237370235977728*ly^2*hy^2+11752498706774611066880*ly^3*hy+5213636045935399141376*ly^4)+
      la^4*ha^4*(1609974820632478085120*hy^4+7326158564661442150400*ly*hy^3+15601380581105114972160*ly^2*hy^2+17062596787106535833600*ly^3*hy+7090626189030384926720*ly^4)+
      la^5*ha^3*(1685362205547083268096*hy^4+7729790687803547320320*ly*hy^3+15622451779717499977728*ly^2*hy^2+15864629619860051066880*ly^3*hy+6220394978399015141376*ly^4)+
      la^6*ha^2*(1064618758448933634048*hy^4+4903400977837133660160*ly*hy^3+9555836042409149988864*ly^2*hy^2+9169124935946537533440*ly^3*hy+3420544616925587570688*ly^4)+
      la^7*ha*(372821397217217609728*hy^4+1720989254874573045760*ly*hy^3+3267459998895889711104*ly^2*hy^2+3001929776151490723840*ly^3*hy+1074073666912956448768*ly^4)+
      la^8*(55662181989368201216*hy^4+257240347725497630720*ly*hy^3+479077227416034213888*ly^2*hy^2+425601183487864340480*ly^3*hy+147086057807959556096*ly^4) := by
    unfold sidePoly1
    dsimp [la,ha,ly,hy,traceCut]
    ring
  have nn : 0 ≤ (sidePoly1 a y-(1/100000000))*19775390625 := by rw [e]; positivity
  linarith only [nn]

theorem sidePoly1Pos (a y : ℚ) (a0 : 1/4 ≤ a) (a1 : a ≤ 1/2) (y0 : 1/4 ≤ y) (y1 : y ≤ 5/8) : 0 < sidePoly1 a y := by
  by_cases cut0 : a ≤ (3/8)
  · by_cases cut1 : y ≤ (7/16)
    · apply sidePoly1b0 <;> linarith
    · apply sidePoly1b1 <;> linarith
  · by_cases cut1 : y ≤ (7/16)
    · apply sidePoly1b2 <;> linarith
    · apply sidePoly1b3 <;> linarith


def sideA (a x y : ℚ) :=
  x*y+(1-y+a*(1-a-y))^2/(4*(1-y))
def sideB (a x y : ℚ) :=
  a*(1-a)+(1-x)*(1-y)+(x-a)/4

theorem sideYes {a x y : ℚ} {z : PolPt}
    (ay : y ≤ 1-a) (ax : a ≤ z.1) (zx : z.1 ≤ x) (zy : 1-a ≤ z.2)
    (yr : y < 1) (nz : 0 ≤ z.1) (zp : z.1 ≤ 1) :
    polYesYes (a,1-a) (x,y) z ≤ sideA a x y := by
  have az := ax.trans zx
  have yz := ay.trans zy
  have p : polTriple (a,1-a) (x,y) z = x*y+(z.2-y)*z.1 := by
    simp only [polTriple,polPair,polMeet,polRect,min_eq_left ax,min_eq_right zx,
      min_eq_left az,min_eq_right ay,min_eq_left zy,min_eq_left yz]
    ring
  have n : polPair (a,1-a) (x,y) + polRect (polRef z) =
      x*y+a*(1-a-y)+(1-z.1)*(1-z.2) := by
    simp only [polPair,polMeet,polRect,polRef,min_eq_left az,min_eq_right ay]
    ring
  rw [polYesYes,p,n]
  let b := 1+a*(1-a-y)-(1-y)*z.1
  have peak : x*y+(b-y)*z.1 ≤ sideA a x y := by
    unfold sideA b
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ (by linarith : 0 < 4*(1-y))).mpr
    nlinarith only [sq_nonneg (2*(1-y)*z.1-(1-y+a*(1-a-y)))]
  rcases le_total z.2 b with le|le
  · apply (min_le_left _ _).trans (le_trans _ peak)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right le _) nz) _
  · apply (min_le_right _ _).trans (le_trans _ peak)
    have m := mul_le_mul_of_nonneg_left (sub_le_sub_left le 1) (sub_nonneg.mpr zp)
    dsimp [b] at m ⊢
    linarith only [m]

theorem sideNo {a x y : ℚ} {z : PolPt}
    (ax : a ≤ z.1) (zx : z.1 ≤ x) (yz : y ≤ z.2) (zy : z.2 ≤ 1-a)
    (uz : polUnit z) : polYesNo (a,1-a) (x,y) z ≤ sideB a x y := by
  have c₁ : 1-x ≤ 1-z.1 := by linarith
  have c₂ : 1-z.2 ≤ 1-y := by linarith
  have u : polPair (a,1-a) z + polRect (polRef (x,y)) =
      a*(1-a)+(1-x)*(1-y)+(z.1-a)*z.2 := by
    simp only [polPair,polMeet,polRect,polRef,min_eq_left ax,min_eq_right zy]
    ring
  have v : polRect (a,1-a)+polPair (polRef (x,y)) (polRef z) =
      a*(1-a)+(1-x)*(1-y)+(x-z.1)*(1-z.2) := by
    simp only [polPair,polMeet,polRect,polRef,min_eq_left c₁,min_eq_right c₂]
    ring
  have win := polSmallWindow (x-a) 1 (z.1-a) z.2 (by linarith) (by linarith) uz.2.2.1 uz.2.2.2
  rw [polYesNo,u,v,min_add_add_left]
  unfold sideB
  apply add_le_add_right
  convert win using 1 <;> ring

def sideB2 (a x y : ℚ) := a*(1-a)+(1-a+(1-x)*(1-y))^2/(4*(1-a))

theorem sideNoLow {a x y : ℚ} {z : PolPt} (a1 : a < 1)
    (ax : a ≤ z.1) (zx : z.1 ≤ x) (zy : z.2 ≤ y) (yr : y ≤ 1-a)
    (uz : polUnit z) : polYesNo (a,1-a) (x,y) z ≤ sideB2 a x y := by
  let M := (1-x)*(1-y)
  have c₁ : 1-x ≤ 1-z.1 := by linarith
  have c₂ : 1-y ≤ 1-z.2 := by linarith
  have u : polPair (a,1-a) z + polRect (polRef (x,y)) = a*(1-a)+M+(z.1-a)*z.2 := by
    simp only [M,polPair,polMeet,polRect,polRef,min_eq_left ax,min_eq_right (zy.trans yr)]
    ring
  have v : polRect (a,1-a)+polPair (polRef (x,y)) (polRef z) = a*(1-a)+(1-z.1)*(1-z.2) := by
    simp only [polPair,polMeet,polRect,polRef,min_eq_left c₁,min_eq_left c₂]
    ring
  let b := (1-z.1-M)/(1-a)
  have bal : M+(z.1-a)*b=(1-z.1)*(1-b) := by dsimp [b]; field_simp [show 1-a ≠ 0 by linarith]; ring
  have peak : a*(1-a)+ (M+(z.1-a)*b) ≤ sideB2 a x y := by
    unfold sideB2
    apply add_le_add_right
    change M+(z.1-a)*((1-z.1-M)/(1-a)) ≤ (1-a+M)^2/(4*(1-a))
    field_simp [show (0:ℚ)<1-a by linarith]
    nlinarith only [sq_nonneg (2*z.1-a-1+M)]
  rw [polYesNo,u,v]
  rcases le_total z.2 b with le|le
  · apply (min_le_left _ _).trans (le_trans _ peak)
    linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ax)]
  · apply (min_le_right _ _).trans (le_trans _ peak)
    rw [bal]
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (sub_nonneg.mpr uz.2.1)

theorem sideExclude2 {a x y : ℚ} (a0 : 1/4 ≤ a) (ah : a ≤ 1/2)
    (yl : 1/4 ≤ y) (yh : y ≤ 5/8) (ux : x ≤ 1) (hiA : traceCut ≤ sideA a x y) :
    sideB a x y < traceCut ∧ sideB2 a x y < traceCut := by
  have eA : (traceCut-x*y)*(4*(1-y)) ≤ (1-y+a*(1-a-y))^2 := by
    apply (le_div_iff₀ (by linarith : 0 < 4*(1-y))).mp
    unfold sideA at hiA
    linarith only [hiA]
  constructor
  · by_contra! h
    unfold sideB at h
    have aa := mul_le_mul_of_nonneg_left eA (show 0 ≤ 3-4*y by linarith)
    have hyN : 0 ≤ y := by linarith
    have htN : 0 ≤ 1-y := by linarith
    have bb := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*(1-y)*y by positivity)
    have bad := sidePoly0Pos a y a0 ah yl yh
    unfold sidePoly0 at bad
    nlinarith only [aa,bb,bad]
  · by_contra! h
    have hB : 4*(1-a)*(traceCut-a*(1-a)) ≤ (1-a+(1-x)*(1-y))^2 := by
      rw [mul_comm]
      apply (le_div_iff₀ (by linarith : 0 < 4*(1-a))).mp
      unfold sideB2 at h
      linarith only [h]
    have order : 4*y*(1-a+(1-x)*(1-y)) ≤
      4*y*(1-a+(1-y))-4*(1-y)*traceCut+(1-y+a*(1-a-y))^2 := by linarith only [eA]
    have zero : 0 ≤ 4*y*(1-a+(1-x)*(1-y)) := by
      have aN : 0 ≤ 1-a := by linarith
      have yN : 0 ≤ 1-y := by linarith
      have xN : 0 ≤ 1-x := by linarith
      have : 0 ≤ y := by linarith
      positivity
    have zz := mul_self_le_mul_self zero order
    have hb := mul_le_mul_of_nonneg_left hB (show 0 ≤ 16*y^2 by positivity)
    have bad := sidePoly1Pos a y a0 ah yl yh
    unfold sidePoly1 at bad
    nlinarith only [zz,hb,bad]


def sideTip (d : PolBox) : Bool :=
  let R : PolPt := (d.ah,1-d.al)
  let Q : PolPt := (d.xh,d.yh)
  let P : PolPt := (d.xl,d.yl)
  decide (1/4 ≤ d.al ∧ d.ah ≤ 1/2 ∧ 1/4 ≤ d.yl ∧ d.yh ≤ 5/8 ∧ d.ah ≤ d.xl ∧ d.yh ≤ 1-d.ah) &&
  traceLast true R Q ⟨0,d.ah,0,1⟩ && traceLast true R Q ⟨d.xl,1,0,1⟩ && traceLast true R Q ⟨0,1,0,1-d.al⟩ &&
  traceLast false R P ⟨0,d.ah,0,1⟩ && traceLast false R P ⟨d.xl,1,0,1⟩ && traceLast false R P ⟨0,1,1-d.ah,1⟩

theorem sideTipBound {d : PolBox} (u : d.Unit) (ok : sideTip d = true) : polBoxBound d := by
  intro a q s t mem us ut high
  obtain ⟨al,ah,xl,xh,yl,yh⟩ := mem
  obtain ⟨a₀,_,a₁,x₀,_,x₁,y₀,_,y₁⟩ := u
  let r : PolPt := (a,1-a)
  let R : PolPt := (d.ah,1-d.al)
  let Q : PolPt := (d.xh,d.yh)
  let P : PolPt := (d.xl,d.yl)
  have apos : 0 ≤ a := a₀.trans al
  have acap : a ≤ 1/2 := ah.trans a₁
  have ur : polUnit r := ⟨apos,by dsimp [r]; linarith,by dsimp [r]; linarith,by dsimp [r]; linarith⟩
  have uR : polUnit R := ⟨by dsimp [R]; linarith,by dsimp [R]; linarith,
    by dsimp [R]; linarith,by dsimp [R]; linarith⟩
  have uq : polUnit q := ⟨x₀.trans xl,xh.trans x₁,y₀.trans yl,yh.trans y₁⟩
  have uQ : polUnit Q := ⟨uq.1.trans xh,x₁,uq.2.2.1.trans yh,y₁⟩
  have uP : polUnit P := ⟨x₀,xl.trans uq.2.1,y₀,yl.trans uq.2.2.2⟩
  have rR : r ≤ R := ⟨ah,sub_le_sub_left al _⟩
  let bound := polLoc a q s t
  change bound
  have cert (low : min (polYesYes r q s) (polYesNo r q t) ≤ traceCut) : bound := by
    have smaller : traceCut < 48714/100000 := by norm_num [traceCut]
    exact False.elim (not_lt_of_ge high (low.trans_lt smaller))
  have py {b : CellBox} (cover : traceLast true R Q b = true) (inside : b.Has s.1 s.2) : bound := by
    apply cert
    apply (min_le_left _ _).trans
    apply (polYYMono rR ⟨xh,yh⟩ ur uR uq uQ us).trans
    exact traceLastSound us inside cover
  have pn {b : CellBox} (cover : traceLast false R P b = true) (inside : b.Has t.1 t.2) : bound := by
    apply cert
    apply (min_le_right _ _).trans
    apply (polYNMono rR ⟨xl,yl⟩ ur uR uq uP ut).trans
    exact traceLastSound ut inside cover
  simp only [sideTip,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨g,c₁⟩,c₂⟩,c₃⟩,c₄⟩,c₅⟩,c₆⟩ := ok
  obtain ⟨aL,aH,yL,yH,xA,yA⟩ := g
  by_cases b₁ : s.1 ≤ d.ah
  · exact py c₁ ⟨us.1,b₁,us.2.2.1,us.2.2.2⟩
  by_cases b₂ : d.xl ≤ s.1
  · exact py c₂ ⟨b₂,us.2.1,us.2.2.1,us.2.2.2⟩
  by_cases b₃ : s.2 ≤ 1-d.al
  · exact py c₃ ⟨us.1,us.2.1,us.2.2.1,b₃⟩
  by_cases b₄ : t.1 ≤ d.ah
  · exact pn c₄ ⟨ut.1,b₄,ut.2.2.1,ut.2.2.2⟩
  by_cases b₅ : d.xl ≤ t.1
  · exact pn c₅ ⟨b₅,ut.2.1,ut.2.2.1,ut.2.2.2⟩
  by_cases b₆ : 1-d.ah ≤ t.2
  · exact pn c₆ ⟨ut.1,ut.2.1,b₆,ut.2.2.2⟩
  have ya : q.2 ≤ 1-a := by linarith
  have Y := sideYes ya (by linarith : a ≤ s.1) (by linarith : s.1 ≤ q.1)
    (by linarith : 1-a ≤ s.2) (by linarith) us.1 us.2.1
  have high' : traceCut ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) :=
    (by norm_num [traceCut] : traceCut ≤ 48714/100000).trans high
  obtain ⟨B₁,B₂⟩ := sideExclude2 (aL.trans al) (ah.trans aH) (yL.trans yl) (yh.trans yH)
    uq.2.1 ((high'.trans (min_le_left _ _)).trans Y)
  have N := high'.trans (min_le_right _ _)
  rcases le_total q.2 t.2 with ge|le
  · have E := sideNo (by linarith : a ≤ t.1) (by linarith : t.1 ≤ q.1) ge
      (by linarith : t.2 ≤ 1-a) ut
    exact False.elim (not_lt_of_ge (N.trans E) B₁)
  · have E := sideNoLow (by linarith : a < 1) (by linarith : a ≤ t.1)
      (by linarith : t.1 ≤ q.1) le ya ut
    exact False.elim (not_lt_of_ge (N.trans E) B₂)


structure ICellBox where
  xl : Int
  xh : Int
  yl : Int
  yh : Int
structure ICellPoly where
  xy : Int
  xcoef : Int
  ycoef : Int
  c : Int
def ICellBox.toQ (r : ICellBox) : CellBox :=
  ⟨(r.xl:ℚ)/2048,(r.xh:ℚ)/2048,(r.yl:ℚ)/2048,(r.yh:ℚ)/2048⟩
def ICellPoly.toQ (p : ICellPoly) : CellPoly :=
  ⟨(p.xy:ℚ),(p.xcoef:ℚ)/2048,(p.ycoef:ℚ)/2048,(p.c:ℚ)/4194304⟩
def ICellPoly.eval (p : ICellPoly) (x y : Int) := (p.xy*x+p.ycoef)*y+(p.xcoef*x+p.c)
def ICellPoly.swap (p : ICellPoly) : ICellPoly := ⟨p.xy,p.ycoef,p.xcoef,p.c⟩
def iCut (w v : Int) := decide (v*2000000 ≤ w*4086422306816)
def iCutOne (v : Int) : Bool := decide (v ≤ 2043211)
def iCorners (r : ICellBox) (p : ICellPoly) (rising : Bool) :=
  let xl := p.xy*r.xl+p.ycoef
  let xh := p.xy*r.xh+p.ycoef
  let cl := p.xcoef*r.xl+p.c
  let ch := p.xcoef*r.xh+p.c
  let lo := iCutOne (xl*r.yl+cl)
  let hi := iCutOne (xh*r.yh+ch)
  (if rising then hi && lo else lo && hi) &&
    iCutOne (xl*r.yh+cl) && iCutOne (xh*r.yl+ch)
def iAxis (l u : Int) (f g : ICellPoly) : Bool :=
  let w := f.ycoef-g.ycoef
  let L := f.xcoef-g.xcoef
  let J := f.ycoef*g.xcoef-g.ycoef*f.xcoef+g.c-f.c
  let K := f.ycoef*g.c-g.ycoef*f.c
  f.xy == 1 && g.xy == 1 && decide (0 < w) && decide (0 ≤ L) &&
  decide (0 ≤ l+f.ycoef) && decide (u+g.ycoef ≤ 0) &&
    (if J ≤ 2*L*l then iCut w (-L*l*l+J*l+K)
     else if 2*L*u ≤ J then iCut w (-L*u*u+J*u+K)
     else decide (0<L) && iCut (4*L*w) (J*J+4*L*K))
def iCellPasses (r : ICellBox) (f g : ICellPoly) :=
  iCorners r f true || iCorners r g false || iAxis r.xl r.xh f g || iAxis r.yl r.yh f.swap g.swap

theorem iCutRat {w v : Int} (h : iCut w v = true) :
    (v : ℚ) ≤ (w : ℚ)*traceCut*4194304 := by
  have e : v*2000000 ≤ w*4086422306816 := of_decide_eq_true h
  have rat : (v : ℚ)*2000000 ≤ (w : ℚ)*4086422306816 := by exact_mod_cast e
  unfold traceCut
  linarith only [rat]

theorem iEvalRat (p : ICellPoly) (x y : Int) :
    p.toQ.eval ((x : ℚ)/2048) ((y : ℚ)/2048) = (p.eval x y : ℚ)/4194304 := by
  unfold CellPoly.eval ICellPoly.toQ ICellPoly.eval
  push_cast
  ring

theorem iCutOneSound {v : Int} (h : iCutOne v = true) : iCut 1 v = true := by
  simp only [iCutOne,decide_eq_true_eq] at h
  simp only [iCut,decide_eq_true_eq]
  omega

theorem iCornerSound {r : ICellBox} {p : ICellPoly} {rising : Bool}
    (h : iCorners r p rising = true) : cellCorners r.toQ p.toQ traceCut = true := by
  have four : (((iCutOne (p.eval r.xl r.yl) = true ∧ iCutOne (p.eval r.xh r.yh) = true) ∧
      iCutOne (p.eval r.xl r.yh) = true) ∧ iCutOne (p.eval r.xh r.yl) = true) := by
    cases rising <;> simpa only [iCorners,ICellPoly.eval,Bool.false_eq_true,
      ite_false,ite_true,Bool.and_eq_true_iff,and_comm] using h
  obtain ⟨⟨⟨a,d⟩,b⟩,c⟩ := four
  have one {x y : Int} (cut : iCut 1 (p.eval x y) = true) :
      p.toQ.eval ((x : ℚ)/2048) ((y : ℚ)/2048) ≤ traceCut := by
    rw [iEvalRat]
    have cap := iCutRat cut
    norm_num only [Int.cast_one,one_mul] at cap
    linarith only [cap]
  exact decide_eq_true ⟨one (iCutOneSound a), one (iCutOneSound b), one (iCutOneSound c), one (iCutOneSound d)⟩

theorem iAxisSound {l u : Int} {f g : ICellPoly} (yes : iAxis l u f g = true) :
    cellAxis ((l : ℚ)/2048) ((u : ℚ)/2048) f.toQ g.toQ traceCut = true := by
  let w := f.ycoef-g.ycoef
  let L := f.xcoef-g.xcoef
  let J := f.ycoef*g.xcoef-g.ycoef*f.xcoef+g.c-f.c
  let K := f.ycoef*g.c-g.ycoef*f.c
  change ((((((f.xy == 1 && g.xy == 1) && decide (0 < w)) && decide (0 ≤ L)) &&
      decide (0 ≤ l+f.ycoef)) && decide (u+g.ycoef ≤ 0)) &&
      (if J ≤ 2*L*l then iCut w (-L*l*l+J*l+K) else if 2*L*u ≤ J then iCut w (-L*u*u+J*u+K)
       else decide (0 < L) && iCut (4*L*w) (J*J+4*L*K))) = true at yes
  simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨⟨fx,gx⟩,hw⟩,hL⟩,lo⟩,hi⟩,tail⟩ := yes
  have cw : f.toQ.ycoef-g.toQ.ycoef = (w:ℚ)/2048 := by dsimp [ICellPoly.toQ,w]; push_cast; ring
  have cl : f.toQ.xcoef-g.toQ.xcoef = (L:ℚ)/2048 := by dsimp [ICellPoly.toQ,L]; push_cast; ring
  have cj : f.toQ.ycoef*g.toQ.xcoef-g.toQ.ycoef*f.toQ.xcoef+g.toQ.c-f.toQ.c = (J:ℚ)/4194304 := by
    dsimp [ICellPoly.toQ,J]; push_cast; ring
  have ck : f.toQ.ycoef*g.toQ.c-g.toQ.ycoef*f.toQ.c = (K:ℚ)/8589934592 := by
    dsimp [ICellPoly.toQ,K]; push_cast; ring
  simp only [cellAxis,cw,cl,cj,ck,decide_eq_true_eq]
  have hwr : (0:ℚ) < w := by exact_mod_cast hw
  have hLr : (0:ℚ) ≤ L := by exact_mod_cast hL
  have lor : (0:ℚ) ≤ l + (f.ycoef:ℚ) := by exact_mod_cast lo
  have hir : (u:ℚ) + (g.ycoef:ℚ) ≤ 0 := by exact_mod_cast hi
  refine ⟨by simp [ICellPoly.toQ,fx],by simp [ICellPoly.toQ,gx],by linarith only [hwr],
    by linarith only [hLr],by dsimp [ICellPoly.toQ]; linarith only [lor],
    by dsimp [ICellPoly.toQ]; linarith only [hir],?_⟩
  by_cases left : J ≤ 2*L*l
  · simp only [left,ite_true] at tail
    have slope : (J:ℚ) ≤ 2*L*l := by exact_mod_cast left
    have cut := iCutRat tail
    push_cast at cut
    left
    constructor <;> linarith only [slope,cut]
  by_cases right : 2*L*u ≤ J
  · simp only [left,ite_false,right,ite_true] at tail
    have slope : 2*(L:ℚ)*u ≤ J := by exact_mod_cast right
    have cut := iCutRat tail
    push_cast at cut
    right; left
    constructor <;> linarith only [slope,cut]
  · simp only [left,ite_false,right,Bool.and_eq_true_iff,decide_eq_true_eq] at tail
    have positive : 0 < (L : ℚ) := by exact_mod_cast tail.1
    have cut := iCutRat tail.2
    push_cast at cut
    right; right
    constructor <;> linarith only [positive,cut]

theorem iCellSound (r : ICellBox) (f g : ICellPoly) (h : iCellPasses r f g = true) :
    cellPasses r.toQ f.toQ g.toQ traceCut = true := by
  simp only [iCellPasses,Bool.or_eq_true] at h
  simp only [cellPasses,Bool.or_eq_true]
  rcases h with ((a|b)|c)|d
  · exact Or.inl (Or.inl (Or.inl (iCornerSound a)))
  · exact Or.inl (Or.inl (Or.inr (iCornerSound b)))
  · exact Or.inl (Or.inr (iAxisSound (l := r.xl) (u := r.xh) (f := f) (g := g) c))
  · exact Or.inr (iAxisSound (l := r.yl) (u := r.yh) (f := f.swap) (g := g.swap) d)

abbrev IPt := Int × Int
def iCoord (a : ℤ) : ℚ := (a:ℚ)/2048
def iPt (p : IPt) : PolPt := (iCoord p.1,iCoord p.2)
def iArea (a : ℤ) : ℚ := (a:ℚ)/4194304
private theorem iCoordLe (a b : ℤ) : iCoord a ≤ iCoord b ↔ a ≤ b := by
  simp [iCoord,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 2048)]
private theorem iCoordLt (a b : ℤ) : iCoord a < iCoord b ↔ a < b := by
  simp [iCoord,div_lt_div_iff_of_pos_right (by norm_num : (0:ℚ) < 2048)]
private theorem iCoordRef (a : ℤ) : 1-iCoord a=iCoord (2048-a) := by simp [iCoord]; ring
private theorem iCoordMin (a b : ℤ) : min (iCoord a) (iCoord b)=iCoord (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left ((iCoordLe ..).mpr h)]
  · rw [min_eq_right h,min_eq_right ((iCoordLe ..).mpr h)]

def iMeet (a b : IPt) : IPt := (min a.1 b.1,min a.2 b.2)
def iRef (a : IPt) : IPt := (2048-a.1,2048-a.2)
def iRect (a : IPt) : ℤ := a.1*a.2
def iPair (a b : IPt) := iRect a + iRect b - iRect (iMeet a b)

private theorem iMeetQ (a b : IPt) : polMeet (iPt a) (iPt b) = iPt (iMeet a b) := by
  apply Prod.ext <;> apply iCoordMin
private theorem iRefQ (a : IPt) : polRef (iPt a)=iPt (iRef a) := by apply Prod.ext <;> apply iCoordRef
private theorem iRectQ (a : IPt) : polRect (iPt a)=iArea (iRect a) := by
  simp [polRect,iPt,iCoord,iArea,iRect]; ring
private theorem iPairQ (a b : IPt) : polPair (iPt a) (iPt b)=iArea (iPair a b) := by
  simp only [polPair,iMeetQ,iRectQ,iPair,iArea,Int.cast_sub,Int.cast_add]; ring

def iAx (back : Bool) (lo hi cap : Int) : Int × Int :=
  if back then if 2048-lo ≤ cap then (-1,2048) else (0,cap)
  else if hi ≤ cap then (1,0) else (0,cap)
def iAxOK (back : Bool) (lo hi cap : Int) : Bool :=
  if back then decide (2048-lo ≤ cap ∨ cap ≤ 2048-hi) else decide (hi ≤ cap ∨ cap ≤ lo)
private theorem iAxQ (back : Bool) (lo hi cap : Int) :
    traceAx back (iCoord lo) (iCoord hi) (iCoord cap) =
      ⟨((iAx back lo hi cap).1:ℚ),iCoord (iAx back lo hi cap).2⟩ := by
  cases back <;> simp only [traceAx,iAx,Bool.false_eq_true,ite_false,ite_true,iCoordRef,iCoordLe]
  all_goals split <;> norm_num [iCoord]
private theorem iAxOKQ (back : Bool) (lo hi cap : Int) :
    traceAxOK back (iCoord lo) (iCoord hi) (iCoord cap)=iAxOK back lo hi cap := by
  cases back <;> simp [traceAxOK,iAxOK,iCoordRef,iCoordLe]

private def iTermOriginal (back : Bool) (d : ICellBox) (cap : IPt) : ICellPoly :=
  let p := iAx back d.xl d.xh cap.1
  let q := iAx back d.yl d.yh cap.2
  ⟨p.1*q.1,p.1*q.2,p.2*q.1,p.2*q.2⟩
def iTerm (back : Bool) (d : ICellBox) (cap : IPt) : ICellPoly :=
  if back then
    if 2048-d.xl ≤ cap.1 then
      if 2048-d.yl ≤ cap.2 then ⟨1,-2048,-2048,4194304⟩ else ⟨0,-cap.2,0,2048*cap.2⟩
    else
      if 2048-d.yl ≤ cap.2 then ⟨0,0,-cap.1,2048*cap.1⟩ else ⟨0,0,0,cap.1*cap.2⟩
  else
    if d.xh ≤ cap.1 then
      if d.yh ≤ cap.2 then ⟨1,0,0,0⟩ else ⟨0,cap.2,0,0⟩
    else
      if d.yh ≤ cap.2 then ⟨0,0,cap.1,0⟩ else ⟨0,0,0,cap.1*cap.2⟩

private theorem iTermOriginalEq (back : Bool) (d : ICellBox) (cap : IPt) :
    iTerm back d cap = iTermOriginal back d cap := by
  unfold iTerm iTermOriginal
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true,iAx]
  all_goals split_ifs <;> simp <;> ring

def iTermOK (back : Bool) (d : ICellBox) (cap : IPt) :=
  iAxOK back d.xl d.xh cap.1 && iAxOK back d.yl d.yh cap.2

private theorem iTermQ (back : Bool) (d : ICellBox) (p : IPt) :
    traceTerm back d.toQ (iPt p)=(iTerm back d p).toQ := by
  rw [iTermOriginalEq]
  unfold traceTerm iTermOriginal
  simp only [show traceAx back d.toQ.xl d.toQ.xh (iPt p).1 =
      ⟨((iAx back d.xl d.xh p.1).1:ℚ),iCoord (iAx back d.xl d.xh p.1).2⟩ from iAxQ ..,
    show traceAx back d.toQ.yl d.toQ.yh (iPt p).2 =
      ⟨((iAx back d.yl d.yh p.2).1:ℚ),iCoord (iAx back d.yl d.yh p.2).2⟩ from iAxQ ..,
    ICellPoly.toQ,iCoord,Int.cast_mul]
  congr 1 <;> ring

private theorem iTermOKQ (back : Bool) (d : ICellBox) (p : IPt) :
    traceTermOK back d.toQ (iPt p) = iTermOK back d p := by
  unfold traceTermOK iTermOK
  rw [show traceAxOK back d.toQ.xl d.toQ.xh (iPt p).1=iAxOK back d.xl d.xh p.1 from iAxOKQ ..,
    show traceAxOK back d.toQ.yl d.toQ.yh (iPt p).2=iAxOK back d.yl d.yh p.2 from iAxOKQ ..]

private def iLinRaw (p q : ICellPoly) (s : Int) : ICellPoly :=
  ⟨p.xy+s*q.xy,p.xcoef+s*q.xcoef,p.ycoef+s*q.ycoef,p.c+s*q.c⟩
def iLin (p q : ICellPoly) (s : Int) : ICellPoly :=
  if s=1 then ⟨p.xy+q.xy,p.xcoef+q.xcoef,p.ycoef+q.ycoef,p.c+q.c⟩
  else if s= -1 then ⟨p.xy-q.xy,p.xcoef-q.xcoef,p.ycoef-q.ycoef,p.c-q.c⟩
  else iLinRaw p q s

private theorem iLinRawEq (p q : ICellPoly) (s : Int) :
    iLin p q s = iLinRaw p q s := by
  unfold iLin
  split_ifs with h k <;> simp [*,iLinRaw,sub_eq_add_neg]

private theorem iLinQ (p q : ICellPoly) (s : Int) :
    p.toQ.lin q.toQ (s:ℚ)=(iLin p q s).toQ := by
  rw [iLinRawEq]
  simp only [ICellPoly.toQ,CellPoly.lin,iLinRaw,Int.cast_mul,Int.cast_add]
  congr 1 <;> ring

structure ITrace where
  base : Int
  back : Bool
  terms : List (Int × IPt)

def iSum (back : Bool) (d : ICellBox) : List (Int × IPt) → ICellPoly
  | [] => ⟨0,0,0,0⟩
  | (v,p)::ts => iLin (iSum back d ts) (iTerm back d p) v
def iTerms (ts : List (Int × IPt)) : List (ℚ × PolPt) := ts.map fun vp => ((vp.1:ℚ),iPt vp.2)
def ITrace.toQ (r : ITrace) : TraceBody := ⟨iArea r.base,r.back,iTerms r.terms⟩
def ITrace.poly (r : ITrace) (d : ICellBox) : ICellPoly :=
  let v := iSum r.back d r.terms
  { v with c := v.c+r.base }
def ITrace.ok (r : ITrace) (d : ICellBox) := r.terms.all (fun t => iTermOK r.back d t.2)
private theorem iSumQ (back : Bool) (d : ICellBox) (ts : List (Int × IPt)) :
    traceSumPoly back d.toQ (iTerms ts)=(iSum back d ts).toQ := by
  induction ts with
  | nil => simp [iTerms,traceSumPoly,iSum,ICellPoly.toQ]
  | cons v vs ih =>
    obtain ⟨w,p⟩ := v
    change (traceSumPoly back d.toQ (iTerms vs)).lin (traceTerm back d.toQ (iPt p)) (w:ℚ)=_
    rw [ih,iTermQ,iLinQ]
    rfl
private theorem iTracePolyQ (r : ITrace) (d : ICellBox) : r.toQ.poly d.toQ=(r.poly d).toQ := by
  unfold ITrace.toQ TraceBody.poly ITrace.poly
  simp only [iSumQ]
  have eq : (⟨0,0,0,iArea r.base⟩:CellPoly)=(⟨0,0,0,r.base⟩:ICellPoly).toQ := by
    simp [ICellPoly.toQ,iArea]
  rw [eq]
  simp [CellPoly.lin,ICellPoly.toQ]
  ring
private theorem iTraceOKQ (r : ITrace) (d : ICellBox) : r.toQ.ok d.toQ=r.ok d := by
  simp [ITrace.toQ,TraceBody.ok,ITrace.ok,iTerms,List.all_map,iTermOKQ,Function.comp_def]

def iPlus (two : Bool) (r q : IPt) : ITrace :=
  if two then ⟨iPair r q,false,[(1,(2048,2048)),(-1,r),(-1,q),(1,iMeet r q)]⟩
  else ⟨iRect r+iRect (iRef q),false,[(1,(2048,2048)),(-1,r)]⟩
def iMinus (two : Bool) (r q : IPt) : ITrace :=
  if two then ⟨iPair r q,true,[(1,(2048,2048))]⟩
  else ⟨iRect r+iRect (iRef q),true,[(1,(2048,2048)),(-1,iRef q)]⟩
private theorem iPlusQ (two : Bool) (r q : IPt) : tracePlus two (iPt r) (iPt q)=(iPlus two r q).toQ := by
  have one : (1,1)=iPt (2048,2048) := by norm_num [iPt,iCoord]
  cases two <;> simp [tracePlus,iPlus,ITrace.toQ,iTerms,iPairQ,iRectQ,iMeetQ,iRefQ,one,iArea] <;> ring_nf
private theorem iMinusQ (two : Bool) (r q : IPt) : traceMinus two (iPt r) (iPt q)=(iMinus two r q).toQ := by
  have one : (1,1)=iPt (2048,2048) := by norm_num [iPt,iCoord]
  cases two <;> simp [traceMinus,iMinus,ITrace.toQ,iTerms,iPairQ,iRectQ,iMeetQ,iRefQ,one,iArea] <;> ring_nf

def iTraceCell (f g : ITrace) (d : ICellBox) : Bool :=
  f.ok d && g.ok d && iCellPasses d (f.poly d) (g.poly d)

private theorem iTraceCellQ (f g : ITrace) (d : ICellBox) (ok : iTraceCell f g d=true) :
    traceCell f.toQ g.toQ d.toQ=true := by
  obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  simp only [traceCell,iTraceOKQ,iTracePolyQ,a,b,Bool.true_and]
  exact iCellSound _ _ _ c

def iSweep (f g : ITrace) : List (Bool × Int) → ICellBox → Bool
  | [], d => iTraceCell f g d
  | (ax,k)::cs, d =>
    if ax then
      if d.xl < k ∧ k < d.xh then
        iSweep f g cs {d with xh:=k} && iSweep f g cs {d with xl:=k}
      else iSweep f g cs d
    else if d.yl < k ∧ k < d.yh then
        iSweep f g cs {d with yh:=k} && iSweep f g cs {d with yl:=k}
      else iSweep f g cs d

private theorem iSweepQ (f g : ITrace) (cs : List (Bool × Int)) (d : ICellBox)
    (ok : iSweep f g cs d=true) :
    traceSweep f.toQ g.toQ (cs.map (fun x => (x.1,iCoord x.2))) d.toQ=true := by
  induction cs generalizing d with
  | nil => exact iTraceCellQ _ _ _ ok
  | cons v cs ih =>
    obtain ⟨axis,k⟩ := v
    have xl : d.toQ.xl < iCoord k ↔ d.xl < k := iCoordLt .. 
    have xh : iCoord k < d.toQ.xh ↔ k < d.xh := iCoordLt ..
    have yl : d.toQ.yl < iCoord k ↔ d.yl < k := iCoordLt ..
    have yh : iCoord k < d.toQ.yh ↔ k < d.yh := iCoordLt ..
    cases axis <;> simp only [iSweep,List.map_cons,traceSweep,Bool.false_eq_true,ite_false,ite_true,xl,xh,yl,yh] at ok ⊢
    all_goals
      split at ok
      next cut =>
        rw [if_pos cut]
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr ⟨ih _ a,ih _ b⟩
      next cut =>
        rw [if_neg cut]
        exact ih _ ok

def iLast (two : Bool) (r q : IPt) (d : ICellBox) :=
  iSweep (iPlus two r q) (iMinus two r q) [(true,r.1),(true,q.1),(false,r.2),(false,q.2)] d

theorem iLastQ (two : Bool) (r q : IPt) (d : ICellBox) (h : iLast two r q d=true) :
    traceLast two (iPt r) (iPt q) d.toQ=true := by
  unfold traceLast
  rw [iPlusQ,iMinusQ]
  exact iSweepQ _ _ [(true,r.1),(true,q.1),(false,r.2),(false,q.2)] _ h

structure IPolBox where
  al : Int
  ah : Int
  xl : Int
  xh : Int
  yl : Int
  yh : Int

def IPolBox.toQ (b : IPolBox) : PolBox :=
  ⟨iCoord b.al,iCoord b.ah,iCoord b.xl,iCoord b.xh,iCoord b.yl,iCoord b.yh⟩

def iTip (mode : Nat) (d : IPolBox) : Bool :=
  let r : IPt := (d.ah,2048-d.al)
  let q : IPt := (d.xh,d.yh)
  let p : IPt := (d.xl,d.yl)
  match mode with
  | 0 => iLast true r q ⟨0,2048,0,2048⟩
  | 1 => iLast false r p ⟨0,2048,0,2048⟩
  | _ => decide (d.ah ≤ d.xl ∧ 2048-d.al ≤ d.yl ∧ d.xh ≤ d.yl) &&
    iLast true r q ⟨0,d.xh,0,2048⟩ && iLast true r q ⟨0,2048,d.yl,2048⟩ &&
    iLast false r p ⟨0,d.xh,0,2048⟩ && iLast false r p ⟨0,2048,2048-d.ah,2048⟩

theorem iTipQ (mode : Nat) (d : IPolBox) (h : iTip mode d=true) : polTip mode d.toQ=true := by
  let r : IPt := (d.ah,2048-d.al)
  let q : IPt := (d.xh,d.yh)
  let p : IPt := (d.xl,d.yl)
  have rr : (d.toQ.ah,1-d.toQ.al) = iPt r := Prod.ext rfl (iCoordRef d.al)
  have qq : (d.toQ.xh,d.toQ.yh) = iPt q := rfl
  have pp : (d.toQ.xl,d.toQ.yl) = iPt p := rfl
  have hlast (two : Bool) (r q : IPt) (d : ICellBox) (b : CellBox) (he : d.toQ=b)
      (h : iLast two r q d=true) : traceLast two (iPt r) (iPt q) b=true := he ▸ iLastQ two r q d h
  have z : (0:ℚ)=(0:ℚ)/2048 := by norm_num
  have o : (1:ℚ)=(2048:ℚ)/2048 := by norm_num
  cases mode with
  | zero => simp only [polTip,rr,qq]; apply hlast _ _ _ ⟨0,2048,0,2048⟩ _ _ h; congr 1 <;> norm_num [ICellBox.toQ]
  | succ mode =>
    cases mode with
    | zero => simp only [polTip,rr,pp]; apply hlast _ _ _ ⟨0,2048,0,2048⟩ _ _ h; congr 1 <;> norm_num [ICellBox.toQ]
    | succ mode =>
      simp only [iTip,Bool.and_eq_true_iff,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ord,a⟩,b⟩,c⟩,e⟩ := h
      simp only [polTip,rr,qq,pp,Bool.and_eq_true_iff,decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨(iCoordLe ..).mpr ord.1,?_,(iCoordLe ..).mpr ord.2.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
      · change 1-iCoord d.al ≤ iCoord d.yl
        rw [iCoordRef,iCoordLe]; exact ord.2.1
      · apply hlast _ _ _ ⟨0,d.xh,0,2048⟩ _ _ a
        congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,2048,d.yl,2048⟩ _ _ b
        congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,d.xh,0,2048⟩ _ _ c
        congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,2048,2048-d.ah,2048⟩ _ _ e
        congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
        ring

def iInitial : IPolBox := ⟨0,1024,0,2048,0,2048⟩

def iCutBox (d : IPolBox) : Bool × IPolBox × IPolBox :=
  if d.xh-d.xl ≤ d.ah-d.al ∧ d.yh-d.yl ≤ d.ah-d.al then
    let s := d.al+d.ah
    (s % 2 == 0,{d with ah := s/2},{d with al := s/2})
  else if d.yh-d.yl ≤ d.xh-d.xl then
    let s := d.xl+d.xh
    (s % 2 == 0,{d with xh := s/2},{d with xl := s/2})
  else
    let s := d.yl+d.yh
    (s % 2 == 0,{d with yh := s/2},{d with yl := s/2})

def iRun : PolPlan → IPolBox → Bool
  | .tip mode, d => iTip mode d
  | .fork l r, d =>
    let split := iCutBox d
    split.1 && (iRun l split.2.1 && iRun r split.2.2)

theorem iMidQ (a b : Int) (h : (a+b) % 2=0) : iCoord ((a+b)/2) = (iCoord a+iCoord b)/2 := by
  have eq : 2*((a+b)/2) = a+b := by omega
  have cast : (2:ℚ)*(((a+b)/2 : Int):ℚ) = (a:ℚ)+(b:ℚ) := by exact_mod_cast eq
  unfold iCoord
  linarith only [cast]

theorem iAxisCmp (a b c d : Int) : iCoord a-iCoord b ≤ iCoord c-iCoord d ↔ a-b ≤ c-d := by
  have eq (i j : Int) : iCoord i-iCoord j = (((i-j : Int) : ℚ)/2048) := by
    dsimp [iCoord]; push_cast; ring
  rw [eq,eq,div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast Iff.rfl

theorem iCutBoxQ (d : IPolBox) (even : (iCutBox d).1 = true) :
    (iCutBox d).2.1.toQ = (polCutBox d.toQ).1 ∧ (iCutBox d).2.2.toQ = (polCutBox d.toQ).2 := by
  simp only [polCutBox,IPolBox.toQ,iAxisCmp]
  by_cases a : d.xh-d.xl ≤ d.ah-d.al ∧ d.yh-d.yl ≤ d.ah-d.al
  · have e : (d.al+d.ah) % 2 = 0 := by simpa only [iCutBox,ite_eq_left a,beq_iff_eq] using even
    simp only [iCutBox,ite_eq_left a,iMidQ _ _ e,and_self]
  by_cases x : d.yh-d.yl ≤ d.xh-d.xl
  · have e : (d.xl+d.xh) % 2 = 0 := by simpa only [iCutBox,ite_eq_right a,ite_eq_left x,beq_iff_eq] using even
    simp only [iCutBox,ite_eq_right a,ite_eq_left x,iMidQ _ _ e,and_self]
  · have e : (d.yl+d.yh) % 2 = 0 := by simpa only [iCutBox,ite_eq_right a,ite_eq_right x,beq_iff_eq] using even
    simp only [iCutBox,ite_eq_right a,ite_eq_right x,iMidQ _ _ e,and_self]

theorem iRunSound (plan : PolPlan) (d : IPolBox) (h : iRun plan d = true) :
    polRun plan d.toQ = true := by
  induction plan generalizing d with
  | tip mode => exact iTipQ mode d h
  | fork l r il ir =>
    obtain ⟨even,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨eq₁,eq₂⟩ := iCutBoxQ d even
    apply Bool.and_eq_true_iff.mpr
    exact ⟨eq₁ ▸ il _ hl,eq₂ ▸ ir _ hr⟩

theorem iRunInitial (plan : PolPlan) (checked : iRun plan iInitial = true) :
    polRun plan polInitial = true := by
  have eq : iInitial.toQ = polInitial := by norm_num [iInitial,IPolBox.toQ,polInitial,iCoord]
  exact eq ▸ iRunSound plan iInitial checked

def polDataRead (k : Nat) (j : Nat) : Int := Int.ofNat ((k >>> (12*j)) &&& 4095)

def polDataBox (k : Nat) : IPolBox :=
  ⟨polDataRead k 0,polDataRead k 1,polDataRead k 2,polDataRead k 3,polDataRead k 4,polDataRead k 5⟩

def polDataPlan : Nat → Nat → PolPlan × Nat
  | 0, v => (.tip (v%4),v/4)
  | j+1, v =>
    let mode := v%4
    if mode=3 then
      let a := polDataPlan j (v/4)
      let b := polDataPlan j a.2
      (.fork a.1 b.1,b.2)
    else (.tip mode,v/4)

def PolDataGoal (k : Nat) := ∃ p, iRun p (polDataBox k) = true

theorem polDataLeaf (k j data : Nat)
    (h : iRun (polDataPlan j data).1 (polDataBox k)=true) : PolDataGoal k :=
  ⟨_,h⟩

theorem polDataJoin {l r : Nat} (k : Nat) (hl : PolDataGoal l) (hr : PolDataGoal r)
    (cut : iCutBox (polDataBox k) = (true,polDataBox l,polDataBox r)) : PolDataGoal k := by
  obtain ⟨p,a⟩ := hl
  obtain ⟨q,b⟩ := hr
  exact ⟨.fork p q,by simp only [iRun,cut,a,b,Bool.and_self]⟩



def iSideTip (d : IPolBox) : Bool :=
  let R : IPt := (d.ah,2048-d.al)
  let Q : IPt := (d.xh,d.yh)
  let P : IPt := (d.xl,d.yl)
  decide (512 ≤ d.al ∧ d.ah ≤ 1024 ∧ 512 ≤ d.yl ∧ d.yh ≤ 1280 ∧ d.ah ≤ d.xl ∧ d.yh ≤ 2048-d.ah) &&
  iLast true R Q ⟨0,d.ah,0,2048⟩ && iLast true R Q ⟨d.xl,2048,0,2048⟩ && iLast true R Q ⟨0,2048,0,2048-d.al⟩ &&
  iLast false R P ⟨0,d.ah,0,2048⟩ && iLast false R P ⟨d.xl,2048,0,2048⟩ && iLast false R P ⟨0,2048,2048-d.ah,2048⟩

private theorem fastCoordLe (a b : ℤ) : iCoord a ≤ iCoord b ↔ a ≤ b := by
  simp [iCoord,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 2048)]
private theorem fastCoordRef (a : ℤ) : 1-iCoord a=iCoord (2048-a) := by simp [iCoord]; ring
theorem iSideTipQ (d : IPolBox) (h : iSideTip d=true) : sideTip d.toQ=true := by
  let r : IPt := (d.ah,2048-d.al)
  let q : IPt := (d.xh,d.yh)
  let p : IPt := (d.xl,d.yl)
  have rr : (d.toQ.ah,1-d.toQ.al) = iPt r := Prod.ext rfl (fastCoordRef d.al)
  have qq : (d.toQ.xh,d.toQ.yh) = iPt q := rfl
  have pp : (d.toQ.xl,d.toQ.yl) = iPt p := rfl
  have hlast (two : Bool) (r q : IPt) (d : ICellBox) (b : CellBox) (he : d.toQ=b)
      (h : iLast two r q d=true) : traceLast two (iPt r) (iPt q) b=true := he ▸ iLastQ two r q d h
  simp only [iSideTip,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ord,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  simp only [sideTip,rr,qq,pp,Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · obtain ⟨a,b,c,e,f,g⟩ := ord
    change 1/4 ≤ iCoord d.al ∧ iCoord d.ah ≤ 1/2 ∧ 1/4 ≤ iCoord d.yl ∧
      iCoord d.yh ≤ 5/8 ∧ iCoord d.ah ≤ iCoord d.xl ∧ iCoord d.yh ≤ 1-iCoord d.ah
    rw [fastCoordRef]
    have t₀ : 1/4 = iCoord 512 := by norm_num [iCoord]
    have t₁ : 1/2 = iCoord 1024 := by norm_num [iCoord]
    have t₂ : 5/8 = iCoord 1280 := by norm_num [iCoord]
    simp only [t₀,t₁,t₂,fastCoordLe]
    exact ⟨a,b,c,e,f,g⟩
  · apply hlast _ _ _ ⟨0,d.ah,0,2048⟩ _ _ h₁
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨d.xl,2048,0,2048⟩ _ _ h₂
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨0,2048,0,2048-d.al⟩ _ _ h₃
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
    ring
  · apply hlast _ _ _ ⟨0,d.ah,0,2048⟩ _ _ h₄
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨d.xl,2048,0,2048⟩ _ _ h₅
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨0,2048,2048-d.ah,2048⟩ _ _ h₆
    congr 1 <;> norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
    ring

def polAxisBox (axis : Nat) (d : PolBox) : PolBox × PolBox :=
  if axis = 0 then
    let m := (d.al+d.ah)/2
    ({d with ah := m},{d with al := m})
  else if axis = 1 then
    let m := (d.xl+d.xh)/2
    ({d with xh := m},{d with xl := m})
  else
    let m := (d.yl+d.yh)/2
    ({d with yh := m},{d with yl := m})

inductive PolAxisPlan where
  | tip (mode : Nat)
  | fork (axis : Nat) (left right : PolAxisPlan)

theorem polAxisUnit (axis : Nat) {d : PolBox} (u : d.Unit) :
    (polAxisBox axis d).1.Unit ∧ (polAxisBox axis d).2.Unit := by
  obtain ⟨a,ab,b,x,xy,y,z,zt,t⟩ := u
  unfold polAxisBox
  split_ifs <;> dsimp only [PolBox.Unit] <;> (repeat' apply And.intro) <;> linarith

theorem polAxisCover (axis : Nat) {d : PolBox} {a : ℚ} {q : PolPt} (mem : d.In a q) :
    (polAxisBox axis d).1.In a q ∨ (polAxisBox axis d).2.In a q := by
  obtain ⟨a₀,a₁,x₀,x₁,y₀,y₁⟩ := mem
  unfold polAxisBox
  split_ifs
  · rcases le_total a ((d.al+d.ah)/2) with l | r
    · exact Or.inl ⟨a₀,l,x₀,x₁,y₀,y₁⟩
    · exact Or.inr ⟨r,a₁,x₀,x₁,y₀,y₁⟩
  · rcases le_total q.1 ((d.xl+d.xh)/2) with l | r
    · exact Or.inl ⟨a₀,a₁,x₀,l,y₀,y₁⟩
    · exact Or.inr ⟨a₀,a₁,r,x₁,y₀,y₁⟩
  · rcases le_total q.2 ((d.yl+d.yh)/2) with l | r
    · exact Or.inl ⟨a₀,a₁,x₀,x₁,y₀,l⟩
    · exact Or.inr ⟨a₀,a₁,x₀,x₁,r,y₁⟩

def iAxisBox (axis : Nat) (d : IPolBox) : Bool × IPolBox × IPolBox :=
  if axis = 0 then
    let s := d.al+d.ah
    (s % 2 == 0,{d with ah := s/2},{d with al := s/2})
  else if axis = 1 then
    let s := d.xl+d.xh
    (s % 2 == 0,{d with xh := s/2},{d with xl := s/2})
  else
    let s := d.yl+d.yh
    (s % 2 == 0,{d with yh := s/2},{d with yl := s/2})

def fAxisRun : PolAxisPlan → IPolBox → Bool
  | .tip mode, d => if mode = 3 then iSideTip d else iTip mode d
  | .fork axis l r, d =>
    let split := iAxisBox axis d
    split.1 && (fAxisRun l split.2.1 && fAxisRun r split.2.2)

theorem iAxisBoxQ (axis : Nat) (d : IPolBox) (even : (iAxisBox axis d).1 = true) :
    (iAxisBox axis d).2.1.toQ = (polAxisBox axis d.toQ).1 ∧ (iAxisBox axis d).2.2.toQ = (polAxisBox axis d.toQ).2 := by
  simp only [polAxisBox,IPolBox.toQ]
  by_cases a : axis = 0
  · have e : (d.al+d.ah) % 2 = 0 := by simpa only [iAxisBox,ite_eq_left a,beq_iff_eq] using even
    simp only [iAxisBox,ite_eq_left a,iMidQ _ _ e,and_self]
  by_cases x : axis = 1
  · have e : (d.xl+d.xh) % 2 = 0 := by simpa only [iAxisBox,ite_eq_right a,ite_eq_left x,beq_iff_eq] using even
    simp only [iAxisBox,ite_eq_right a,ite_eq_left x,iMidQ _ _ e,and_self]
  · have e : (d.yl+d.yh) % 2 = 0 := by simpa only [iAxisBox,ite_eq_right a,ite_eq_right x,beq_iff_eq] using even
    simp only [iAxisBox,ite_eq_right a,ite_eq_right x,iMidQ _ _ e,and_self]

theorem fastRunSound (plan : PolAxisPlan) {d : IPolBox} (u : d.toQ.Unit)
    (ok : fAxisRun plan d = true) : polBoxBound d.toQ := by
  induction plan generalizing d with
  | tip m =>
    by_cases h : m=3
    · exact sideTipBound u (iSideTipQ d (by simpa only [fAxisRun,if_pos h] using ok))
    · exact polTipSound m u (iTipQ m d (by simpa only [fAxisRun,if_neg h] using ok))
  | fork ax l r il ir =>
    obtain ⟨even,h'⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨e₁,e₂⟩ := iAxisBoxQ ax d even
    obtain ⟨ul,ur⟩ := polAxisUnit ax u
    rw [← e₁] at ul; rw [← e₂] at ur
    intro a q s t mem us ut high
    rcases polAxisCover ax mem with m|m
    · exact il ul hl (e₁.symm ▸ m) us ut high
    · exact ir ur hr (e₂.symm ▸ m) us ut high

def fDataPlan : Nat → Nat → PolAxisPlan × Nat
  | 0, v => (.tip (v%8),v/8)
  | j+1, v =>
    let m := v%8
    if 4 ≤ m then
      let a := fDataPlan j (v/8)
      let b := fDataPlan j a.2
      (.fork (m-4) a.1 b.1,b.2)
    else (.tip m,v/8)

def FDataGoal (k : Nat) := ∃ p, fAxisRun p (polDataBox k) = true

theorem fDataLeaf (k j data : Nat)
    (h : fAxisRun (fDataPlan j data).1 (polDataBox k)=true) : FDataGoal k :=
  ⟨_,h⟩

theorem fDataJoin {l r : Nat} (ax k : Nat) (hl : FDataGoal l) (hr : FDataGoal r)
    (cut : iAxisBox ax (polDataBox k) = (true,polDataBox l,polDataBox r)) : FDataGoal k := by
  obtain ⟨p,a⟩ := hl
  obtain ⟨q,b⟩ := hr
  exact ⟨.fork ax p q,by simp only [fAxisRun,cut,a,b,Bool.and_self]⟩

theorem fLocalOf (plan : PolAxisPlan) (accepted : fAxisRun plan iInitial=true) : polBoxBound polInitial := by
  have e : iInitial.toQ = polInitial := by norm_num [iInitial,IPolBox.toQ,polInitial,iCoord]
  have u : polInitial.Unit := by norm_num [polInitial,PolBox.Unit]
  rw [← e]
  intro a q s t mem us ut h
  exact fastRunSound plan (e.symm ▸ u) accepted mem us ut h


section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd0 : FDataGoal 0x800000200000200000 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd1 : FDataGoal 0x800000400200100000 := fDataLeaf _ 6 0x1261830b86 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd2 : FDataGoal 0x400000400200200100 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd3 : FDataGoal 0x800400300200200100 := fDataLeaf _ 3 0x46185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd4 : FDataGoal 0x800400400300200100 := fDataLeaf _ 11 0x4c30c261185a4c80c306148c46905c30b89235306004974 (by decide +kernel)
private theorem fd5 : FDataGoal 0x800400400200200100 := fDataJoin 1 _ fd3 fd4 rfl
private theorem fd6 : FDataGoal 0x800000400200200100 := fDataJoin 2 _ fd2 fd5 rfl
private theorem fd7 : FDataGoal 0x800000400200200000 := fDataJoin 0 _ fd1 fd6 rfl
private theorem fd8 : FDataGoal 0x800000400000200000 := fDataJoin 1 _ fd0 fd7 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd9 : FDataGoal 0x800000800400100000 := fDataLeaf _ 7 0x491a902630616e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd10 : FDataGoal 0x400000500400200100 := fDataLeaf _ 3 0x4024024 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd11 : FDataGoal 0x600400500400180100 := fDataLeaf _ 6 0x4c24c30c1b5 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd12 : FDataGoal 0x6004005004001c0180 := fDataLeaf _ 6 0x1309236a4c848d4600496e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd13 : FDataGoal 0x6004004804002001c0 := fDataLeaf _ 8 0x1248c60ba930c32624c1a8c4623483012e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd14 : FDataGoal 0x6004005004802001c0 := fDataLeaf _ 7 0x126130c235025c4c308024d66 (by decide +kernel)
private theorem fd15 : FDataGoal 0x6004005004002001c0 := fDataJoin 1 _ fd13 fd14 rfl
private theorem fd16 : FDataGoal 0x600400500400200180 := fDataJoin 0 _ fd12 fd15 rfl
private theorem fd17 : FDataGoal 0x600400500400200100 := fDataJoin 0 _ fd11 fd16 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd18 : FDataGoal 0x800600500400200100 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd19 : FDataGoal 0x800400500400200100 := fDataJoin 2 _ fd17 fd18 rfl
private theorem fd20 : FDataGoal 0x800000500400200100 := fDataJoin 2 _ fd10 fd19 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd21 : FDataGoal 0x200000600500200100 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd22 : FDataGoal 0x400200600500180100 := fDataLeaf _ 6 0x1229836245305c35 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd23 : FDataGoal 0x400200580500200180 := fDataLeaf _ 9 0x1309185a35026246a04024d09185c46306b06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd24 : FDataGoal 0x400200600580200180 := fDataLeaf _ 9 0x4c24c1a8c4c1a0d8923182e2409acc04d49846264180974 (by decide +kernel)
private theorem fd25 : FDataGoal 0x400200600500200180 := fDataJoin 1 _ fd23 fd24 rfl
private theorem fd26 : FDataGoal 0x400200600500200100 := fDataJoin 0 _ fd22 fd25 rfl
private theorem fd27 : FDataGoal 0x400000600500200100 := fDataJoin 2 _ fd21 fd26 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd28 : FDataGoal 0x800400600500200100 := fDataLeaf _ 3 0x4c30c (by decide +kernel)
private theorem fd29 : FDataGoal 0x800000600500200100 := fDataJoin 2 _ fd27 fd28 rfl
private theorem fd30 : FDataGoal 0x800000600400200100 := fDataJoin 1 _ fd20 fd29 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd31 : FDataGoal 0x800000800600200100 := fDataLeaf _ 11 0x4c2498618498311a10269ad020804988c46935 (by decide +kernel)
private theorem fd32 : FDataGoal 0x800000800400200100 := fDataJoin 1 _ fd30 fd31 rfl
private theorem fd33 : FDataGoal 0x800000800400200000 := fDataJoin 0 _ fd9 fd32 rfl
private theorem fd34 : FDataGoal 0x800000800000200000 := fDataJoin 1 _ fd8 fd33 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd35 : FDataGoal 0x400000400000300200 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd36 : FDataGoal 0x800400200000300200 := fDataLeaf _ 3 0x4104 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd37 : FDataGoal 0x600400400200300200 := fDataLeaf _ 11 0x2186430c4c06182e1a4185145 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd38 : FDataGoal 0x800600400200300200 := fDataLeaf _ 8 0x4c3098613099165713098618ae82e (by decide +kernel)
private theorem fd39 : FDataGoal 0x800400400200300200 := fDataJoin 2 _ fd37 fd38 rfl
private theorem fd40 : FDataGoal 0x800400400000300200 := fDataJoin 1 _ fd36 fd39 rfl
private theorem fd41 : FDataGoal 0x800000400000300200 := fDataJoin 2 _ fd35 fd40 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd42 : FDataGoal 0x400000500400280200 := fDataLeaf _ 1 0x4 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd43 : FDataGoal 0x200000600500280200 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd44 : FDataGoal 0x300200580500280200 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd45 : FDataGoal 0x400300580500240200 := fDataLeaf _ 8 0x4c204d49026b08c04a4683012d189260da930c306025a34 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd46 : FDataGoal 0x400300580500260240 := fDataLeaf _ 9 0x130c30930c1b52611a8c4c306940321320c30128b46 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd47 : FDataGoal 0x400300580500280260 := fDataLeaf _ 9 0x4c309909305a4522cd8930c260d6c2618f3728b86025 (by decide +kernel)
private theorem fd48 : FDataGoal 0x400300580500280240 := fDataJoin 0 _ fd46 fd47 rfl
private theorem fd49 : FDataGoal 0x400300580500280200 := fDataJoin 0 _ fd45 fd48 rfl
private theorem fd50 : FDataGoal 0x400200580500280200 := fDataJoin 2 _ fd44 fd49 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd51 : FDataGoal 0x300200600580240200 := fDataLeaf _ 8 0x1188d09846b06004949861830100124b06025 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd52 : FDataGoal 0x400300600580220200 := fDataLeaf _ 7 0x4c24c308c291a0bb5 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd53 : FDataGoal 0x400300600580240220 := fDataLeaf _ 8 0x492409b5a4c84c26183012e2311a11a0d6e (by decide +kernel)
private theorem fd54 : FDataGoal 0x400300600580240200 := fDataJoin 0 _ fd52 fd53 rfl
private theorem fd55 : FDataGoal 0x400200600580240200 := fDataJoin 2 _ fd51 fd54 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd56 : FDataGoal 0x300200600580280240 := fDataLeaf _ 10 0x131e19d261833b06261185a31260d409a0d06004945 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd57 : FDataGoal 0x3803005c0580280240 := fDataLeaf _ 7 0x4c3099098f56e52618e9308ba1235246b24633230c2c82e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd58 : FDataGoal 0x3803006005c0260240 := fDataLeaf _ 8 0x4c248c4c82e2611ac24522cd35 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd59 : FDataGoal 0x3803006005c0280260 := fDataLeaf _ 7 0x130c24c263d5ed492618f526122d229166d34 (by decide +kernel)
private theorem fd60 : FDataGoal 0x3803006005c0280240 := fDataJoin 0 _ fd58 fd59 rfl
private theorem fd61 : FDataGoal 0x380300600580280240 := fDataJoin 1 _ fd57 fd60 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd62 : FDataGoal 0x400380600580280240 := fDataLeaf _ 3 0x130c264 (by decide +kernel)
private theorem fd63 : FDataGoal 0x400300600580280240 := fDataJoin 2 _ fd61 fd62 rfl
private theorem fd64 : FDataGoal 0x400200600580280240 := fDataJoin 2 _ fd56 fd63 rfl
private theorem fd65 : FDataGoal 0x400200600580280200 := fDataJoin 0 _ fd55 fd64 rfl
private theorem fd66 : FDataGoal 0x400200600500280200 := fDataJoin 1 _ fd50 fd65 rfl
private theorem fd67 : FDataGoal 0x400000600500280200 := fDataJoin 2 _ fd43 fd66 rfl
private theorem fd68 : FDataGoal 0x400000600400280200 := fDataJoin 1 _ fd42 fd67 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd69 : FDataGoal 0x500400480400280200 := fDataLeaf _ 11 0x1186164909830a4c3068312352641a4180004925025 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd70 : FDataGoal 0x600500480400220200 := fDataLeaf _ 7 0x130c248a60d88a60d75 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd71 : FDataGoal 0x600500480400240220 := fDataLeaf _ 9 0x1261261801909905da930c185246a04d2e (by decide +kernel)
private theorem fd72 : FDataGoal 0x600500480400240200 := fDataJoin 0 _ fd70 fd71 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd73 : FDataGoal 0x600500480400260240 := fDataLeaf _ 9 0x130c26184c200935261908c4c83012dc46149846b0616e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd74 : FDataGoal 0x580500480400280260 := fDataLeaf _ 8 0x48a45320d8930c260c2ed0822cc48d60d40125 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd75 : FDataGoal 0x600580480400280260 := fDataLeaf _ 5 0x1261260b76 (by decide +kernel)
private theorem fd76 : FDataGoal 0x600500480400280260 := fDataJoin 2 _ fd74 fd75 rfl
private theorem fd77 : FDataGoal 0x600500480400280240 := fDataJoin 0 _ fd73 fd76 rfl
private theorem fd78 : FDataGoal 0x600500480400280200 := fDataJoin 0 _ fd72 fd77 rfl
private theorem fd79 : FDataGoal 0x600400480400280200 := fDataJoin 2 _ fd69 fd78 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd80 : FDataGoal 0x600400500480220200 := fDataLeaf _ 8 0x1248c29166231835c491809751ae (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd81 : FDataGoal 0x600400500480240220 := fDataLeaf _ 8 0x491491ac1891a8024d3130c230b898409ac1ae (by decide +kernel)
private theorem fd82 : FDataGoal 0x600400500480240200 := fDataJoin 0 _ fd80 fd81 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd83 : FDataGoal 0x4804004c0480280240 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd84 : FDataGoal 0x5004804c0480260240 := fDataLeaf _ 7 0x4c261830024b89860c4116684c235835 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd85 : FDataGoal 0x5004804c0480280260 := fDataLeaf _ 7 0x1308135261909830a45246b20d40126 (by decide +kernel)
private theorem fd86 : FDataGoal 0x5004804c0480280240 := fDataJoin 0 _ fd84 fd85 rfl
private theorem fd87 : FDataGoal 0x5004004c0480280240 := fDataJoin 2 _ fd83 fd86 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd88 : FDataGoal 0x5004005004c0280240 := fDataLeaf _ 7 0x4c2311a0c04b89306246b30d49861308d491ac180974 (by decide +kernel)
private theorem fd89 : FDataGoal 0x500400500480280240 := fDataJoin 1 _ fd87 fd88 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd90 : FDataGoal 0x600500500480280240 := fDataLeaf _ 5 0x126630c264 (by decide +kernel)
private theorem fd91 : FDataGoal 0x600400500480280240 := fDataJoin 2 _ fd89 fd90 rfl
private theorem fd92 : FDataGoal 0x600400500480280200 := fDataJoin 0 _ fd82 fd91 rfl
private theorem fd93 : FDataGoal 0x600400500400280200 := fDataJoin 1 _ fd79 fd92 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd94 : FDataGoal 0x500400540500240200 := fDataLeaf _ 7 0x493091b5a4c326264 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd95 : FDataGoal 0x500400540500260240 := fDataLeaf _ 6 0x4c30923012e246234d35 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd96 : FDataGoal 0x500400540500280260 := fDataLeaf _ 7 0x4984c260d40971246a4c846185ba6 (by decide +kernel)
private theorem fd97 : FDataGoal 0x500400540500280240 := fDataJoin 0 _ fd95 fd96 rfl
private theorem fd98 : FDataGoal 0x500400540500280200 := fDataJoin 0 _ fd94 fd97 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd99 : FDataGoal 0x600500540500280200 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd100 : FDataGoal 0x600400540500280200 := fDataJoin 2 _ fd98 fd99 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd101 : FDataGoal 0x600400580540280200 := fDataLeaf _ 3 0x4c30c (by decide +kernel)
private theorem fd102 : FDataGoal 0x600400580500280200 := fDataJoin 1 _ fd100 fd101 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd103 : FDataGoal 0x600400600580280200 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd104 : FDataGoal 0x600400600500280200 := fDataJoin 1 _ fd102 fd103 rfl
private theorem fd105 : FDataGoal 0x600400600400280200 := fDataJoin 1 _ fd93 fd104 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd106 : FDataGoal 0x800600600400280200 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd107 : FDataGoal 0x800400600400280200 := fDataJoin 2 _ fd105 fd106 rfl
private theorem fd108 : FDataGoal 0x800000600400280200 := fDataJoin 2 _ fd68 fd107 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd109 : FDataGoal 0x200000800600280200 := fDataLeaf _ 6 0x1260c04a04b46 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd110 : FDataGoal 0x400200700600240200 := fDataLeaf _ 10 0x49260c4698984c260c04ba8c49306d46975 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd111 : FDataGoal 0x400200700600260240 := fDataLeaf _ 9 0x1249306a36261848d40971308024d60d75 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd112 : FDataGoal 0x400200700600280260 := fDataLeaf _ 11 0x124c230024b89306204d3126184c176189260da8d28d75 (by decide +kernel)
private theorem fd113 : FDataGoal 0x400200700600280240 := fDataJoin 0 _ fd111 fd112 rfl
private theorem fd114 : FDataGoal 0x400200700600280200 := fDataJoin 0 _ fd110 fd113 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd115 : FDataGoal 0x400200800700280200 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd116 : FDataGoal 0x400200800600280200 := fDataJoin 1 _ fd114 fd115 rfl
private theorem fd117 : FDataGoal 0x400000800600280200 := fDataJoin 2 _ fd109 fd116 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd118 : FDataGoal 0x800400800600280200 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd119 : FDataGoal 0x800000800600280200 := fDataJoin 2 _ fd117 fd118 rfl
private theorem fd120 : FDataGoal 0x800000800400280200 := fDataJoin 1 _ fd108 fd119 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd121 : FDataGoal 0x400000500400300280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd122 : FDataGoal 0x200000600500300280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd123 : FDataGoal 0x400200540500300280 := fDataLeaf _ 2 0x24 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd124 : FDataGoal 0x300200580540300280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd125 : FDataGoal 0x4003005805402a0280 := fDataLeaf _ 9 0x126630990991e2618f465d84c30982e8f0d46 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd126 : FDataGoal 0x4003005805402c02a0 := fDataLeaf _ 7 0x1309909863d58ae5628024d86 (by decide +kernel)
private theorem fd127 : FDataGoal 0x4003005805402c0280 := fDataJoin 0 _ fd125 fd126 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd128 : FDataGoal 0x4003005805403002c0 := fDataLeaf _ 8 0x4c798d9b835261323c4c264763026025d031631a0c04b46 (by decide +kernel)
private theorem fd129 : FDataGoal 0x400300580540300280 := fDataJoin 0 _ fd127 fd128 rfl
private theorem fd130 : FDataGoal 0x400200580540300280 := fDataJoin 2 _ fd124 fd129 rfl
private theorem fd131 : FDataGoal 0x400200580500300280 := fDataJoin 1 _ fd123 fd130 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd132 : FDataGoal 0x3002005c05802c0280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd133 : FDataGoal 0x4003005a05802c0280 := fDataLeaf _ 7 0x1261323d8931ed098612618f6b1813012b026836 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd134 : FDataGoal 0x4003005c05a02c0280 := fDataLeaf _ 8 0x4c6dc8c098602517626130991e630bb4 (by decide +kernel)
private theorem fd135 : FDataGoal 0x4003005c05802c0280 := fDataJoin 1 _ fd133 fd134 rfl
private theorem fd136 : FDataGoal 0x4002005c05802c0280 := fDataJoin 2 _ fd132 fd135 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd137 : FDataGoal 0x3002005c05803002c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd138 : FDataGoal 0x4003005c05802e02c0 := fDataLeaf _ 7 0x4c2ddd492f3bac6e38c5004986a00936 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd139 : FDataGoal 0x4003005c05803002e0 := fDataLeaf _ 9 0x4c6c50200249b0d898f013526131ead8135630a2d1b4 (by decide +kernel)
private theorem fd140 : FDataGoal 0x4003005c05803002c0 := fDataJoin 0 _ fd138 fd139 rfl
private theorem fd141 : FDataGoal 0x4002005c05803002c0 := fDataJoin 2 _ fd137 fd140 rfl
private theorem fd142 : FDataGoal 0x4002005c0580300280 := fDataJoin 0 _ fd136 fd141 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd143 : FDataGoal 0x3002005e05c0300280 := fDataLeaf _ 2 0x4024 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd144 : FDataGoal 0x3002006005e0300280 := fDataLeaf _ 9 0xc0985604a00934198c04ac6004964198cc68db920d06 (by decide +kernel)
private theorem fd145 : FDataGoal 0x3002006005c0300280 := fDataJoin 1 _ fd143 fd144 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd146 : FDataGoal 0x4003006005c02a0280 := fDataLeaf _ 8 0x4984c2f56e5c4930bd6930c79dba6 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd147 : FDataGoal 0x4003006005c02c02a0 := fDataLeaf _ 7 0x126132131e6c6b7130984c7abba6 (by decide +kernel)
private theorem fd148 : FDataGoal 0x4003006005c02c0280 := fDataJoin 0 _ fd146 fd147 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd149 : FDataGoal 0x4003006005c02e02c0 := fDataLeaf _ 7 0x12f17a130c263d5b8c61736359ae (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd150 : FDataGoal 0x4003006005c03002e0 := fDataLeaf _ 8 0x4b73179b1a8100124da978bcdc630a2ed66 (by decide +kernel)
private theorem fd151 : FDataGoal 0x4003006005c03002c0 := fDataJoin 0 _ fd149 fd150 rfl
private theorem fd152 : FDataGoal 0x4003006005c0300280 := fDataJoin 0 _ fd148 fd151 rfl
private theorem fd153 : FDataGoal 0x4002006005c0300280 := fDataJoin 2 _ fd145 fd152 rfl
private theorem fd154 : FDataGoal 0x400200600580300280 := fDataJoin 1 _ fd142 fd153 rfl
private theorem fd155 : FDataGoal 0x400200600500300280 := fDataJoin 1 _ fd131 fd154 rfl
private theorem fd156 : FDataGoal 0x400000600500300280 := fDataJoin 2 _ fd122 fd155 rfl
private theorem fd157 : FDataGoal 0x400000600400300280 := fDataJoin 1 _ fd121 fd156 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd158 : FDataGoal 0x500400480400300280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd159 : FDataGoal 0x600500440400300280 := fDataLeaf _ 6 0x130c264592986 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd160 : FDataGoal 0x6005004804402c0280 := fDataLeaf _ 8 0x4c309911260b61306148a4c905c01186145936 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd161 : FDataGoal 0x6005004804403002c0 := fDataLeaf _ 6 0x4c264261309916d52885a36 (by decide +kernel)
private theorem fd162 : FDataGoal 0x600500480440300280 := fDataJoin 0 _ fd160 fd161 rfl
private theorem fd163 : FDataGoal 0x600500480400300280 := fDataJoin 1 _ fd159 fd162 rfl
private theorem fd164 : FDataGoal 0x600400480400300280 := fDataJoin 2 _ fd158 fd163 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd165 : FDataGoal 0x4804005004802c0280 := fDataLeaf _ 2 0x24 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd166 : FDataGoal 0x5004804c04802c0280 := fDataLeaf _ 8 0x46164201928c4c309828ba4180125 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd167 : FDataGoal 0x5004805004c02c0280 := fDataLeaf _ 7 0x1260a46989846a4813583526184c301860c04bac (by decide +kernel)
private theorem fd168 : FDataGoal 0x5004805004802c0280 := fDataJoin 1 _ fd166 fd167 rfl
private theorem fd169 : FDataGoal 0x5004005004802c0280 := fDataJoin 2 _ fd165 fd168 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd170 : FDataGoal 0x6005005004802c0280 := fDataLeaf _ 10 0x130930c26426030c185d4984984617130822cd66b35 (by decide +kernel)
private theorem fd171 : FDataGoal 0x6004005004802c0280 := fDataJoin 2 _ fd169 fd170 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd172 : FDataGoal 0x6004004c04803002c0 := fDataLeaf _ 8 0x4c2621b1260c4c2359a130c586b86 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd173 : FDataGoal 0x6004005004c03002c0 := fDataLeaf _ 8 0x130c264260c30a46149185a34836 (by decide +kernel)
private theorem fd174 : FDataGoal 0x6004005004803002c0 := fDataJoin 1 _ fd172 fd173 rfl
private theorem fd175 : FDataGoal 0x600400500480300280 := fDataJoin 0 _ fd171 fd174 rfl
private theorem fd176 : FDataGoal 0x600400500400300280 := fDataJoin 1 _ fd164 fd175 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd177 : FDataGoal 0x5004005805002a0280 := fDataLeaf _ 10 0x4c309308a4c84c84c065026025176204c48d60d75 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd178 : FDataGoal 0x5004005805002c02a0 := fDataLeaf _ 8 0x130925ed6930c84c62e24c1409b4260c30b6e (by decide +kernel)
private theorem fd179 : FDataGoal 0x5004005805002c0280 := fDataJoin 0 _ fd177 fd178 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd180 : FDataGoal 0x6005005805002c0280 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd181 : FDataGoal 0x6004005805002c0280 := fDataJoin 2 _ fd179 fd180 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd182 : FDataGoal 0x6004006005802c0280 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd183 : FDataGoal 0x6004006005002c0280 := fDataJoin 1 _ fd181 fd182 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd184 : FDataGoal 0x5004005805002e02c0 := fDataLeaf _ 7 0x4c30984c2642cbd35a4c264630128b8096e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd185 : FDataGoal 0x5004005805003002e0 := fDataLeaf _ 7 0x13092631762617acd49309835026c4c2351ad (by decide +kernel)
private theorem fd186 : FDataGoal 0x5004005805003002c0 := fDataJoin 0 _ fd184 fd185 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd187 : FDataGoal 0x6005005805003002c0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd188 : FDataGoal 0x6004005805003002c0 := fDataJoin 2 _ fd186 fd187 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd189 : FDataGoal 0x6004006005803002c0 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd190 : FDataGoal 0x6004006005003002c0 := fDataJoin 1 _ fd188 fd189 rfl
private theorem fd191 : FDataGoal 0x600400600500300280 := fDataJoin 0 _ fd183 fd190 rfl
private theorem fd192 : FDataGoal 0x600400600400300280 := fDataJoin 1 _ fd176 fd191 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd193 : FDataGoal 0x800600600400300280 := fDataLeaf _ 2 0x130c (by decide +kernel)
private theorem fd194 : FDataGoal 0x800400600400300280 := fDataJoin 2 _ fd192 fd193 rfl
private theorem fd195 : FDataGoal 0x800000600400300280 := fDataJoin 2 _ fd157 fd194 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd196 : FDataGoal 0x2000007006002c0280 := fDataLeaf _ 2 0x24 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd197 : FDataGoal 0x2802006406002c0280 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd198 : FDataGoal 0x3002806406002a0280 := fDataLeaf _ 7 0x48cee26132132130c7a8d49309906c4c3098f51ac (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd199 : FDataGoal 0x3002806406002c02a0 := fDataLeaf _ 6 0x131e24c19dd0984c84c773730135 (by decide +kernel)
private theorem fd200 : FDataGoal 0x3002806406002c0280 := fDataJoin 0 _ fd198 fd199 rfl
private theorem fd201 : FDataGoal 0x3002006406002c0280 := fDataJoin 2 _ fd197 fd200 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd202 : FDataGoal 0x3002006806402c0280 := fDataLeaf _ 6 0x4c26426426184c83010092e (by decide +kernel)
private theorem fd203 : FDataGoal 0x3002006806002c0280 := fDataJoin 1 _ fd201 fd202 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd204 : FDataGoal 0x4003006806002c0280 := fDataLeaf _ 2 0x4c264 (by decide +kernel)
private theorem fd205 : FDataGoal 0x4002006806002c0280 := fDataJoin 2 _ fd203 fd204 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd206 : FDataGoal 0x4002007006802c0280 := fDataLeaf _ 2 0x4c264 (by decide +kernel)
private theorem fd207 : FDataGoal 0x4002007006002c0280 := fDataJoin 1 _ fd205 fd206 rfl
private theorem fd208 : FDataGoal 0x4000007006002c0280 := fDataJoin 2 _ fd196 fd207 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd209 : FDataGoal 0x2000007006003002c0 := fDataLeaf _ 1 0x4 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd210 : FDataGoal 0x3002006406003002c0 := fDataLeaf _ 9 0xd8d9b0049a8d5b8c6174261323026cc6634b06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd211 : FDataGoal 0x3002006806403002c0 := fDataLeaf _ 6 0x4c26426132426132130c91931d83010092e (by decide +kernel)
private theorem fd212 : FDataGoal 0x3002006806003002c0 := fDataJoin 1 _ fd210 fd211 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd213 : FDataGoal 0x3002007006803002c0 := fDataLeaf _ 3 0x4c264264 (by decide +kernel)
private theorem fd214 : FDataGoal 0x3002007006003002c0 := fDataJoin 1 _ fd212 fd213 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd215 : FDataGoal 0x4003007006003002c0 := fDataLeaf _ 3 0x4c264264 (by decide +kernel)
private theorem fd216 : FDataGoal 0x4002007006003002c0 := fDataJoin 2 _ fd214 fd215 rfl
private theorem fd217 : FDataGoal 0x4000007006003002c0 := fDataJoin 2 _ fd209 fd216 rfl
private theorem fd218 : FDataGoal 0x400000700600300280 := fDataJoin 0 _ fd208 fd217 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd219 : FDataGoal 0x400000800700300280 := fDataLeaf _ 3 0x49836 (by decide +kernel)
private theorem fd220 : FDataGoal 0x400000800600300280 := fDataJoin 1 _ fd218 fd219 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd221 : FDataGoal 0x800400800600300280 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd222 : FDataGoal 0x800000800600300280 := fDataJoin 2 _ fd220 fd221 rfl
private theorem fd223 : FDataGoal 0x800000800400300280 := fDataJoin 1 _ fd195 fd222 rfl
private theorem fd224 : FDataGoal 0x800000800400300200 := fDataJoin 0 _ fd120 fd223 rfl
private theorem fd225 : FDataGoal 0x800000800000300200 := fDataJoin 1 _ fd41 fd224 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd226 : FDataGoal 0x400000400000400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd227 : FDataGoal 0x800400200000400300 := fDataLeaf _ 6 0x49906260c2c185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd228 : FDataGoal 0x600400300200400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd229 : FDataGoal 0x600400380300400300 := fDataLeaf _ 2 0x104 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd230 : FDataGoal 0x500400400380400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd231 : FDataGoal 0x580500400380400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd232 : FDataGoal 0x5c0580400380400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd233 : FDataGoal 0x6005c0400380380300 := fDataLeaf _ 1 0x94 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd234 : FDataGoal 0x6005c04003803c0380 := fDataLeaf _ 1 0x85 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd235 : FDataGoal 0x6005c03c03804003c0 := fDataLeaf _ 8 0x1264260d49830c2d24c830b09830a28906 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd236 : FDataGoal 0x6005c04003c04003c0 := fDataLeaf _ 7 0x1264261306171306144b91264260c2e1ac (by decide +kernel)
private theorem fd237 : FDataGoal 0x6005c04003804003c0 := fDataJoin 1 _ fd235 fd236 rfl
private theorem fd238 : FDataGoal 0x6005c0400380400380 := fDataJoin 0 _ fd234 fd237 rfl
private theorem fd239 : FDataGoal 0x6005c0400380400300 := fDataJoin 0 _ fd233 fd238 rfl
private theorem fd240 : FDataGoal 0x600580400380400300 := fDataJoin 2 _ fd232 fd239 rfl
private theorem fd241 : FDataGoal 0x600500400380400300 := fDataJoin 2 _ fd231 fd240 rfl
private theorem fd242 : FDataGoal 0x600400400380400300 := fDataJoin 2 _ fd230 fd241 rfl
private theorem fd243 : FDataGoal 0x600400400300400300 := fDataJoin 1 _ fd229 fd242 rfl
private theorem fd244 : FDataGoal 0x600400400200400300 := fDataJoin 1 _ fd228 fd243 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd245 : FDataGoal 0x700600300200380300 := fDataLeaf _ 8 0x124c84682e234180825 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd246 : FDataGoal 0x700600400300380300 := fDataLeaf _ 9 0x4c262c4c260c2e230a20946b8984c590b74 (by decide +kernel)
private theorem fd247 : FDataGoal 0x700600400200380300 := fDataJoin 1 _ fd245 fd246 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd248 : FDataGoal 0x800700400200380300 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd249 : FDataGoal 0x800600400200380300 := fDataJoin 2 _ fd247 fd248 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd250 : FDataGoal 0x680600300200400380 := fDataLeaf _ 10 0x1230a2e260d08a46834180948c30a28820905 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd251 : FDataGoal 0x700680300200400380 := fDataLeaf _ 6 0x13081352613211ac24c84c2352611ac174 (by decide +kernel)
private theorem fd252 : FDataGoal 0x700600300200400380 := fDataJoin 2 _ fd250 fd251 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd253 : FDataGoal 0x6806003803003a0380 := fDataLeaf _ 5 0x1309324261320d40826 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd254 : FDataGoal 0x6806003803003c03a0 := fDataLeaf _ 8 0x49909846a46144a4c185836261188d05c35 (by decide +kernel)
private theorem fd255 : FDataGoal 0x6806003803003c0380 := fDataJoin 0 _ fd253 fd254 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd256 : FDataGoal 0x6806004003803c0380 := fDataLeaf _ 9 0x4c44c261306171185104b91309906b2e (by decide +kernel)
private theorem fd257 : FDataGoal 0x6806004003003c0380 := fDataJoin 1 _ fd255 fd256 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd258 : FDataGoal 0x7006804003003c0380 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd259 : FDataGoal 0x7006004003003c0380 := fDataJoin 2 _ fd257 fd258 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd260 : FDataGoal 0x6806003403003e03c0 := fDataLeaf _ 6 0x49321308b05d80826 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd261 : FDataGoal 0x6806003803403e03c0 := fDataLeaf _ 8 0x4984c186171308d48d06b8926424c8351b4 (by decide +kernel)
private theorem fd262 : FDataGoal 0x6806003803003e03c0 := fDataJoin 1 _ fd260 fd261 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd263 : FDataGoal 0x6806003403004003e0 := fDataLeaf _ 7 0x4c24c246d6c204c4c1a1306160c2e (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd264 : FDataGoal 0x6806003803404003e0 := fDataLeaf _ 9 0x124c849909120c2e230c2897124c8458362612309a8d66 (by decide +kernel)
private theorem fd265 : FDataGoal 0x6806003803004003e0 := fDataJoin 1 _ fd263 fd264 rfl
private theorem fd266 : FDataGoal 0x6806003803004003c0 := fDataJoin 0 _ fd262 fd265 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd267 : FDataGoal 0x6806004003804003c0 := fDataLeaf _ 10 0x4c24c2612491b6b64249909306d693092641b5935 (by decide +kernel)
private theorem fd268 : FDataGoal 0x6806004003004003c0 := fDataJoin 1 _ fd266 fd267 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd269 : FDataGoal 0x7006804003004003c0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd270 : FDataGoal 0x7006004003004003c0 := fDataJoin 2 _ fd268 fd269 rfl
private theorem fd271 : FDataGoal 0x700600400300400380 := fDataJoin 0 _ fd259 fd270 rfl
private theorem fd272 : FDataGoal 0x700600400200400380 := fDataJoin 1 _ fd252 fd271 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd273 : FDataGoal 0x800700400200400380 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd274 : FDataGoal 0x800600400200400380 := fDataJoin 2 _ fd272 fd273 rfl
private theorem fd275 : FDataGoal 0x800600400200400300 := fDataJoin 0 _ fd249 fd274 rfl
private theorem fd276 : FDataGoal 0x800400400200400300 := fDataJoin 2 _ fd244 fd275 rfl
private theorem fd277 : FDataGoal 0x800400400000400300 := fDataJoin 1 _ fd227 fd276 rfl
private theorem fd278 : FDataGoal 0x800000400000400300 := fDataJoin 2 _ fd226 fd277 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd279 : FDataGoal 0x400000500400400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd280 : FDataGoal 0x200000600500400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd281 : FDataGoal 0x400200580500380300 := fDataLeaf _ 11 0x230c46234160b18adc833198d24186004945 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd282 : FDataGoal 0x3002005c0580340300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd283 : FDataGoal 0x4003005c0580320300 := fDataLeaf _ 8 0x4c2642c6c46234ac61ab718130ba0d8984c8dc604d70135 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd284 : FDataGoal 0x4003005a0580340320 := fDataLeaf _ 6 0x4c2311a0b898d8a2ed06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd285 : FDataGoal 0x4003005c05a0340320 := fDataLeaf _ 9 0x4c264260c29185230108c28b2c836 (by decide +kernel)
private theorem fd286 : FDataGoal 0x4003005c0580340320 := fDataJoin 1 _ fd284 fd285 rfl
private theorem fd287 : FDataGoal 0x4003005c0580340300 := fDataJoin 0 _ fd283 fd286 rfl
private theorem fd288 : FDataGoal 0x4002005c0580340300 := fDataJoin 2 _ fd282 fd287 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd289 : FDataGoal 0x3002006005c0340300 := fDataLeaf _ 10 0x4918c04ac6830c0092812c185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd290 : FDataGoal 0x3803006005c0310300 := fDataLeaf _ 6 0x16e38e66dc630b409b5 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd291 : FDataGoal 0x3803006005c0320310 := fDataLeaf _ 8 0x5b6331a6b9b8d8128024d86004975 (by decide +kernel)
private theorem fd292 : FDataGoal 0x3803006005c0320300 := fDataJoin 0 _ fd290 fd291 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd293 : FDataGoal 0x4003806005c0320300 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd294 : FDataGoal 0x4003006005c0320300 := fDataJoin 2 _ fd292 fd293 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd295 : FDataGoal 0x3203006005c0340320 := fDataLeaf _ 7 0x1235246b09830c2d6e1148b18b06b05 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd296 : FDataGoal 0x3403206005c0340320 := fDataLeaf _ 7 0x4c260c04a2d2462341692311a0b49188d05b24 (by decide +kernel)
private theorem fd297 : FDataGoal 0x3403006005c0340320 := fDataJoin 2 _ fd295 fd296 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd298 : FDataGoal 0x3803406005c0340320 := fDataLeaf _ 7 0x124c24c1b5b49248dad72c (by decide +kernel)
private theorem fd299 : FDataGoal 0x3803006005c0340320 := fDataJoin 2 _ fd297 fd298 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd300 : FDataGoal 0x4003806005c0340320 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd301 : FDataGoal 0x4003006005c0340320 := fDataJoin 2 _ fd299 fd300 rfl
private theorem fd302 : FDataGoal 0x4003006005c0340300 := fDataJoin 0 _ fd294 fd301 rfl
private theorem fd303 : FDataGoal 0x4002006005c0340300 := fDataJoin 2 _ fd289 fd302 rfl
private theorem fd304 : FDataGoal 0x400200600580340300 := fDataJoin 1 _ fd288 fd303 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd305 : FDataGoal 0x300200600580360340 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd306 : FDataGoal 0x4003005c0580360340 := fDataLeaf _ 8 0x1309908c29026830c2e261188c46905c35 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd307 : FDataGoal 0x3803006005c0350340 := fDataLeaf _ 7 0x498610261713091a8ba6204c48c30ba123012e1ad (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd308 : FDataGoal 0x3803006005c0360350 := fDataLeaf _ 7 0x49185260d31026246b06b89861000926a35 (by decide +kernel)
private theorem fd309 : FDataGoal 0x3803006005c0360340 := fDataJoin 0 _ fd307 fd308 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd310 : FDataGoal 0x4003806005c0360340 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd311 : FDataGoal 0x4003006005c0360340 := fDataJoin 2 _ fd309 fd310 rfl
private theorem fd312 : FDataGoal 0x400300600580360340 := fDataJoin 1 _ fd306 fd311 rfl
private theorem fd313 : FDataGoal 0x400200600580360340 := fDataJoin 2 _ fd305 fd312 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd314 : FDataGoal 0x300200600580380360 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd315 : FDataGoal 0x4003005c0580380360 := fDataLeaf _ 7 0x4c309306d491a8d46248d45c34 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd316 : FDataGoal 0x3803005e05c0380360 := fDataLeaf _ 7 0x1230b88130d49846246b05d06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd317 : FDataGoal 0x3803006005e0380360 := fDataLeaf _ 7 0x49830b89230b46d09309830b88c291a0d74 (by decide +kernel)
private theorem fd318 : FDataGoal 0x3803006005c0380360 := fDataJoin 1 _ fd316 fd317 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd319 : FDataGoal 0x4003806005c0380360 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd320 : FDataGoal 0x4003006005c0380360 := fDataJoin 2 _ fd318 fd319 rfl
private theorem fd321 : FDataGoal 0x400300600580380360 := fDataJoin 1 _ fd315 fd320 rfl
private theorem fd322 : FDataGoal 0x400200600580380360 := fDataJoin 2 _ fd314 fd321 rfl
private theorem fd323 : FDataGoal 0x400200600580380340 := fDataJoin 0 _ fd313 fd322 rfl
private theorem fd324 : FDataGoal 0x400200600580380300 := fDataJoin 0 _ fd304 fd323 rfl
private theorem fd325 : FDataGoal 0x400200600500380300 := fDataJoin 1 _ fd281 fd324 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd326 : FDataGoal 0x400200580500400380 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd327 : FDataGoal 0x3002006005803c0380 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd328 : FDataGoal 0x3803005c05803c0380 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd329 : FDataGoal 0x4003805a05803c0380 := fDataLeaf _ 6 0x46908c4c324180125 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd330 : FDataGoal 0x4003805c05a03c0380 := fDataLeaf _ 7 0x4c2351891861712361ac26130c185c48c29308a2e9a4 (by decide +kernel)
private theorem fd331 : FDataGoal 0x4003805c05803c0380 := fDataJoin 1 _ fd329 fd330 rfl
private theorem fd332 : FDataGoal 0x4003005c05803c0380 := fDataJoin 2 _ fd328 fd331 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd333 : FDataGoal 0x4003005e05c03a0380 := fDataLeaf _ 8 0x49204dad26426423118c830a4614822ca34836 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd334 : FDataGoal 0x4003006005e03a0380 := fDataLeaf _ 8 0x49230a469a930c845305231324180976 (by decide +kernel)
private theorem fd335 : FDataGoal 0x4003006005c03a0380 := fDataJoin 1 _ fd333 fd334 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd336 : FDataGoal 0x4003006005c03b03a0 := fDataLeaf _ 9 0x1261261306176b4986123517124617580c306185168136 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd337 : FDataGoal 0x4003005e05c03c03b0 := fDataLeaf _ 7 0x49861260da9308d46b86 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd338 : FDataGoal 0x4003006005e03c03b0 := fDataLeaf _ 8 0x49185c4c24617584c301860b86a36 (by decide +kernel)
private theorem fd339 : FDataGoal 0x4003006005c03c03b0 := fDataJoin 1 _ fd337 fd338 rfl
private theorem fd340 : FDataGoal 0x4003006005c03c03a0 := fDataJoin 0 _ fd336 fd339 rfl
private theorem fd341 : FDataGoal 0x4003006005c03c0380 := fDataJoin 0 _ fd335 fd340 rfl
private theorem fd342 : FDataGoal 0x4003006005803c0380 := fDataJoin 1 _ fd332 fd341 rfl
private theorem fd343 : FDataGoal 0x4002006005803c0380 := fDataJoin 2 _ fd327 fd342 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd344 : FDataGoal 0x3002006005804003c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd345 : FDataGoal 0x4003005c05804003c0 := fDataLeaf _ 9 0x230c2c260c29230b811a5906185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd346 : FDataGoal 0x3803005e05c04003c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd347 : FDataGoal 0x3403006005e04003c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd348 : FDataGoal 0x3803406005e03e03c0 := fDataLeaf _ 7 0x46309901860d46149860c46848c28ba030c18616c (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd349 : FDataGoal 0x3803406005e04003e0 := fDataLeaf _ 7 0x1860c30a2c (by decide +kernel)
private theorem fd350 : FDataGoal 0x3803406005e04003c0 := fDataJoin 0 _ fd348 fd349 rfl
private theorem fd351 : FDataGoal 0x3803006005e04003c0 := fDataJoin 2 _ fd347 fd350 rfl
private theorem fd352 : FDataGoal 0x3803006005c04003c0 := fDataJoin 1 _ fd346 fd351 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd353 : FDataGoal 0x4003806005c03d03c0 := fDataLeaf _ 7 0x130c24c260c2e260c30b75 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd354 : FDataGoal 0x4003806005c03e03d0 := fDataLeaf _ 8 0x130c24c30930c1b5a48d4990616e (by decide +kernel)
private theorem fd355 : FDataGoal 0x4003806005c03e03c0 := fDataJoin 0 _ fd353 fd354 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd356 : FDataGoal 0x4003806005c03f03e0 := fDataLeaf _ 8 0x4c309309860c2ed49306185c48c2e1ad (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd357 : FDataGoal 0x4003806005c04003f0 := fDataLeaf _ 7 0x1261849836a48d49906b89861306a35 (by decide +kernel)
private theorem fd358 : FDataGoal 0x4003806005c04003e0 := fDataJoin 0 _ fd356 fd357 rfl
private theorem fd359 : FDataGoal 0x4003806005c04003c0 := fDataJoin 0 _ fd355 fd358 rfl
private theorem fd360 : FDataGoal 0x4003006005c04003c0 := fDataJoin 2 _ fd352 fd359 rfl
private theorem fd361 : FDataGoal 0x4003006005804003c0 := fDataJoin 1 _ fd345 fd360 rfl
private theorem fd362 : FDataGoal 0x4002006005804003c0 := fDataJoin 2 _ fd344 fd361 rfl
private theorem fd363 : FDataGoal 0x400200600580400380 := fDataJoin 0 _ fd343 fd362 rfl
private theorem fd364 : FDataGoal 0x400200600500400380 := fDataJoin 1 _ fd326 fd363 rfl
private theorem fd365 : FDataGoal 0x400200600500400300 := fDataJoin 0 _ fd325 fd364 rfl
private theorem fd366 : FDataGoal 0x400000600500400300 := fDataJoin 2 _ fd280 fd365 rfl
private theorem fd367 : FDataGoal 0x400000600400400300 := fDataJoin 1 _ fd279 fd366 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd368 : FDataGoal 0x500400500400400300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd369 : FDataGoal 0x580500480400400300 := fDataLeaf _ 5 0x94512524185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd370 : FDataGoal 0x600580480400380300 := fDataLeaf _ 6 0x4c26426132426132130c90984c8965b5261322caa535 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd371 : FDataGoal 0x600580480400400380 := fDataLeaf _ 8 0x130932424c84c5aa52e26126484c2612648b6a499165ac (by decide +kernel)
private theorem fd372 : FDataGoal 0x600580480400400300 := fDataJoin 0 _ fd370 fd371 rfl
private theorem fd373 : FDataGoal 0x600500480400400300 := fDataJoin 2 _ fd369 fd372 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd374 : FDataGoal 0x5805004a0480400300 := fDataLeaf _ 7 0x499162612648b4261321309922a94d06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd375 : FDataGoal 0x5805004c04a0400300 := fDataLeaf _ 5 0x4c2613242613213099244a2434836 (by decide +kernel)
private theorem fd376 : FDataGoal 0x5805004c0480400300 := fDataJoin 1 _ fd374 fd375 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd377 : FDataGoal 0x5805005004c0380300 := fDataLeaf _ 6 0x130990984c2645b5261321309921309924 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd378 : FDataGoal 0x5805005004c0400380 := fDataLeaf _ 5 0x130932426132130990984c924 (by decide +kernel)
private theorem fd379 : FDataGoal 0x5805005004c0400300 := fDataJoin 0 _ fd377 fd378 rfl
private theorem fd380 : FDataGoal 0x580500500480400300 := fDataJoin 1 _ fd376 fd379 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd381 : FDataGoal 0x600580500480400300 := fDataLeaf _ 3 0x4c264261324 (by decide +kernel)
private theorem fd382 : FDataGoal 0x600500500480400300 := fDataJoin 2 _ fd380 fd381 rfl
private theorem fd383 : FDataGoal 0x600500500400400300 := fDataJoin 1 _ fd373 fd382 rfl
private theorem fd384 : FDataGoal 0x600400500400400300 := fDataJoin 2 _ fd368 fd383 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd385 : FDataGoal 0x500400540500340300 := fDataLeaf _ 7 0x130c04c84c83012e260c41166835 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd386 : FDataGoal 0x500400580540340300 := fDataLeaf _ 8 0x49260da926117698984984c84c26484c260c2ebac (by decide +kernel)
private theorem fd387 : FDataGoal 0x500400580500340300 := fDataJoin 1 _ fd385 fd386 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd388 : FDataGoal 0x600500580500340300 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd389 : FDataGoal 0x600400580500340300 := fDataJoin 2 _ fd387 fd388 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd390 : FDataGoal 0x600400600580340300 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd391 : FDataGoal 0x600400600500340300 := fDataJoin 1 _ fd389 fd390 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd392 : FDataGoal 0x600400600500380340 := fDataLeaf _ 9 0x4c261309185d49848c4c2359ac261321305170d75 (by decide +kernel)
private theorem fd393 : FDataGoal 0x600400600500380300 := fDataJoin 0 _ fd391 fd392 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd394 : FDataGoal 0x500400540500400380 := fDataLeaf _ 6 0x130984c90984c830b86 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd395 : FDataGoal 0x500400580540400380 := fDataLeaf _ 9 0x4c30990986184c306a31189185d2130c18618516e (by decide +kernel)
private theorem fd396 : FDataGoal 0x500400580500400380 := fDataJoin 1 _ fd394 fd395 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd397 : FDataGoal 0x500400600580400380 := fDataLeaf _ 9 0x4c24c309909909861306231905d75261864 (by decide +kernel)
private theorem fd398 : FDataGoal 0x500400600500400380 := fDataJoin 1 _ fd396 fd397 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd399 : FDataGoal 0x600500600500400380 := fDataLeaf _ 2 0x1264 (by decide +kernel)
private theorem fd400 : FDataGoal 0x600400600500400380 := fDataJoin 2 _ fd398 fd399 rfl
private theorem fd401 : FDataGoal 0x600400600500400300 := fDataJoin 0 _ fd393 fd400 rfl
private theorem fd402 : FDataGoal 0x600400600400400300 := fDataJoin 1 _ fd384 fd401 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd403 : FDataGoal 0x800600600400400300 := fDataLeaf _ 3 0x1264261324 (by decide +kernel)
private theorem fd404 : FDataGoal 0x800400600400400300 := fDataJoin 2 _ fd402 fd403 rfl
private theorem fd405 : FDataGoal 0x800000600400400300 := fDataJoin 2 _ fd367 fd404 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd406 : FDataGoal 0x200000700600340300 := fDataLeaf _ 1 0x4 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd407 : FDataGoal 0x280200640600340300 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd408 : FDataGoal 0x300280640600320300 := fDataLeaf _ 7 0x58d88c4623494b1b1188d08c409a4b1b8c0985cd8135835 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd409 : FDataGoal 0x2c0280640600340320 := fDataLeaf _ 5 0x1146228134185 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd410 : FDataGoal 0x3002c0640600330320 := fDataLeaf _ 7 0x491ab84522c186d4b228c451a0dac (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd411 : FDataGoal 0x3002c0640600340330 := fDataLeaf _ 6 0x491a8135248c46948a30dac (by decide +kernel)
private theorem fd412 : FDataGoal 0x3002c0640600340320 := fDataJoin 0 _ fd410 fd411 rfl
private theorem fd413 : FDataGoal 0x300280640600340320 := fDataJoin 2 _ fd409 fd412 rfl
private theorem fd414 : FDataGoal 0x300280640600340300 := fDataJoin 0 _ fd408 fd413 rfl
private theorem fd415 : FDataGoal 0x300200640600340300 := fDataJoin 2 _ fd407 fd414 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd416 : FDataGoal 0x300200680640340300 := fDataLeaf _ 6 0x4990984c90984c84c264908a45831148b06836 (by decide +kernel)
private theorem fd417 : FDataGoal 0x300200680600340300 := fDataJoin 1 _ fd415 fd416 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd418 : FDataGoal 0x300200700680340300 := fDataLeaf _ 3 0x4c261324 (by decide +kernel)
private theorem fd419 : FDataGoal 0x300200700600340300 := fDataJoin 1 _ fd417 fd418 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd420 : FDataGoal 0x400300700600340300 := fDataLeaf _ 3 0x4c261324 (by decide +kernel)
private theorem fd421 : FDataGoal 0x400200700600340300 := fDataJoin 2 _ fd419 fd420 rfl
private theorem fd422 : FDataGoal 0x400000700600340300 := fDataJoin 2 _ fd406 fd421 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd423 : FDataGoal 0x200000700600360340 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd424 : FDataGoal 0x300200640600360340 := fDataLeaf _ 9 0x1309909861306168d40989846145c4c260c04b40986b06 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd425 : FDataGoal 0x300200680640360340 := fDataLeaf _ 6 0x1230d89236a4c835 (by decide +kernel)
private theorem fd426 : FDataGoal 0x300200680600360340 := fDataJoin 1 _ fd424 fd425 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd427 : FDataGoal 0x400300680600360340 := fDataLeaf _ 2 0x130c (by decide +kernel)
private theorem fd428 : FDataGoal 0x400200680600360340 := fDataJoin 2 _ fd426 fd427 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd429 : FDataGoal 0x400200700680360340 := fDataLeaf _ 1 0x4c (by decide +kernel)
private theorem fd430 : FDataGoal 0x400200700600360340 := fDataJoin 1 _ fd428 fd429 rfl
private theorem fd431 : FDataGoal 0x400000700600360340 := fDataJoin 2 _ fd423 fd430 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd432 : FDataGoal 0x200000700600380360 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd433 : FDataGoal 0x300200680600380360 := fDataLeaf _ 9 0x1261260dad2409a924c1b584c188c4c906025a04d40126 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd434 : FDataGoal 0x400300680600380360 := fDataLeaf _ 10 0x4924c249836d6930c9ad (by decide +kernel)
private theorem fd435 : FDataGoal 0x400200680600380360 := fDataJoin 2 _ fd433 fd434 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd436 : FDataGoal 0x400200700680380360 := fDataLeaf _ 3 0x4998c (by decide +kernel)
private theorem fd437 : FDataGoal 0x400200700600380360 := fDataJoin 1 _ fd435 fd436 rfl
private theorem fd438 : FDataGoal 0x400000700600380360 := fDataJoin 2 _ fd432 fd437 rfl
private theorem fd439 : FDataGoal 0x400000700600380340 := fDataJoin 0 _ fd431 fd438 rfl
private theorem fd440 : FDataGoal 0x400000700600380300 := fDataJoin 0 _ fd422 fd439 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd441 : FDataGoal 0x2000007006003c0380 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd442 : FDataGoal 0x3002006806003a0380 := fDataLeaf _ 9 0x1246004975261306a29309835230c28b60d46 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd443 : FDataGoal 0x3002006806003c03a0 := fDataLeaf _ 8 0x48d490459ac230a48b46830b46 (by decide +kernel)
private theorem fd444 : FDataGoal 0x3002006806003c0380 := fDataJoin 0 _ fd442 fd443 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd445 : FDataGoal 0x3803006206003a0380 := fDataLeaf _ 6 0x130c246246d09306d35 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd446 : FDataGoal 0x3803006206003c03a0 := fDataLeaf _ 7 0x4c2613061711499061ae248d499091a9320d74 (by decide +kernel)
private theorem fd447 : FDataGoal 0x3803006206003c0380 := fDataJoin 0 _ fd445 fd446 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd448 : FDataGoal 0x4003806206003c0380 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd449 : FDataGoal 0x4003006206003c0380 := fDataJoin 2 _ fd447 fd448 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd450 : FDataGoal 0x4003006406203c0380 := fDataLeaf _ 3 0x4c30c (by decide +kernel)
private theorem fd451 : FDataGoal 0x4003006406003c0380 := fDataJoin 1 _ fd449 fd450 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd452 : FDataGoal 0x4003006806403c0380 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd453 : FDataGoal 0x4003006806003c0380 := fDataJoin 1 _ fd451 fd452 rfl
private theorem fd454 : FDataGoal 0x4002006806003c0380 := fDataJoin 2 _ fd444 fd453 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd455 : FDataGoal 0x4002007006803c0380 := fDataLeaf _ 5 0x1248c469b5 (by decide +kernel)
private theorem fd456 : FDataGoal 0x4002007006003c0380 := fDataJoin 1 _ fd454 fd455 rfl
private theorem fd457 : FDataGoal 0x4000007006003c0380 := fDataJoin 2 _ fd441 fd456 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd458 : FDataGoal 0x2000007006004003c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd459 : FDataGoal 0x2802006806004003c0 := fDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd460 : FDataGoal 0x3002806806003e03c0 := fDataLeaf _ 7 0x130c246a4c320d40846180945165 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd461 : FDataGoal 0x3002806806004003e0 := fDataLeaf _ 7 0x1230b46246a4c188d06b05 (by decide +kernel)
private theorem fd462 : FDataGoal 0x3002806806004003c0 := fDataJoin 0 _ fd460 fd461 rfl
private theorem fd463 : FDataGoal 0x3002006806004003c0 := fDataJoin 2 _ fd459 fd462 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd464 : FDataGoal 0x3803006206003d03c0 := fDataLeaf _ 6 0x1246a4c836248da8c46204d25 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd465 : FDataGoal 0x3803006206003e03d0 := fDataLeaf _ 7 0x1308c29306836246025c4c24c1b5835 (by decide +kernel)
private theorem fd466 : FDataGoal 0x3803006206003e03c0 := fDataJoin 0 _ fd464 fd465 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd467 : FDataGoal 0x3803006406203e03c0 := fDataLeaf _ 7 0x130c24c260c2e246c4c935 (by decide +kernel)
private theorem fd468 : FDataGoal 0x3803006406003e03c0 := fDataJoin 1 _ fd466 fd467 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd469 : FDataGoal 0x4003806406003e03c0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd470 : FDataGoal 0x4003006406003e03c0 := fDataJoin 2 _ fd468 fd469 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd471 : FDataGoal 0x4003006806403e03c0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd472 : FDataGoal 0x4003006806003e03c0 := fDataJoin 1 _ fd470 fd471 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd473 : FDataGoal 0x3803006206003f03e0 := fDataLeaf _ 7 0x4c3091a812e188c48c30ba1260c2e1ac (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd474 : FDataGoal 0x3803006406203f03e0 := fDataLeaf _ 6 0x12618612352641ae (by decide +kernel)
private theorem fd475 : FDataGoal 0x3803006406003f03e0 := fDataJoin 1 _ fd473 fd474 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd476 : FDataGoal 0x4003806406003f03e0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd477 : FDataGoal 0x4003006406003f03e0 := fDataJoin 2 _ fd475 fd476 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd478 : FDataGoal 0x4003006806403f03e0 := fDataLeaf _ 0 0x1 (by decide +kernel)
private theorem fd479 : FDataGoal 0x4003006806003f03e0 := fDataJoin 1 _ fd477 fd478 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd480 : FDataGoal 0x4003006806004003f0 := fDataLeaf _ 10 0x124c2461711852341ae246171246d6130c0618351a8d75 (by decide +kernel)
private theorem fd481 : FDataGoal 0x4003006806004003e0 := fDataJoin 0 _ fd479 fd480 rfl
private theorem fd482 : FDataGoal 0x4003006806004003c0 := fDataJoin 0 _ fd472 fd481 rfl
private theorem fd483 : FDataGoal 0x4002006806004003c0 := fDataJoin 2 _ fd463 fd482 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd484 : FDataGoal 0x4002007006804003c0 := fDataLeaf _ 6 0x12612310269ad (by decide +kernel)
private theorem fd485 : FDataGoal 0x4002007006004003c0 := fDataJoin 1 _ fd483 fd484 rfl
private theorem fd486 : FDataGoal 0x4000007006004003c0 := fDataJoin 2 _ fd458 fd485 rfl
private theorem fd487 : FDataGoal 0x400000700600400380 := fDataJoin 0 _ fd457 fd486 rfl
private theorem fd488 : FDataGoal 0x400000700600400300 := fDataJoin 0 _ fd440 fd487 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd489 : FDataGoal 0x400000800700400300 := fDataLeaf _ 4 0x130984c836 (by decide +kernel)
private theorem fd490 : FDataGoal 0x400000800600400300 := fDataJoin 1 _ fd488 fd489 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd491 : FDataGoal 0x800400800600400300 := fDataLeaf _ 2 0x130c (by decide +kernel)
private theorem fd492 : FDataGoal 0x800000800600400300 := fDataJoin 2 _ fd490 fd491 rfl
private theorem fd493 : FDataGoal 0x800000800400400300 := fDataJoin 1 _ fd405 fd492 rfl
private theorem fd494 : FDataGoal 0x800000800000400300 := fDataJoin 1 _ fd278 fd493 rfl
private theorem fd495 : FDataGoal 0x800000800000400200 := fDataJoin 0 _ fd225 fd494 rfl
private theorem fd496 : FDataGoal 0x800000800000400000 := fDataJoin 0 _ fd34 fd495 rfl
theorem fastNumberCertificate : polBoxBound polInitial := by
  obtain ⟨plan,h⟩ := fd496
  exact fLocalOf plan h
end

end PEqualNP.Outside.L_lib_2645.Certificates

namespace PEqualNP.Outside.L_lib_2645_aux

def roundedOpening (s a y : ℤ) := a-2*((di s a y+8)/16)

theorem roundedDeviation (s a y : ℤ) :
    |di s (roundedOpening s a y) y| ≤ 8 ∧ |di s (roundedOpening s a y) y| ≤ |di s a y| := by
  have e : di s (roundedOpening s a y) y = (di s a y+8)%16-8 := by simp only [di,roundedOpening]; omega
  rw [e]
  have lo := Int.emod_nonneg (di s a y+8) (by decide : (16:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos (di s a y+8) (by decide : (0:ℤ)<16)
  constructor
  · rw [abs_le]; omega
  · by_cases small : |di s a y|<8
    · have ran := abs_lt.mp small
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · rw [abs_le]; omega

theorem roundedIsEven {s a y : ℤ} (ha : Even a) : Even (roundedOpening s a y) := by
  obtain ⟨k,eq⟩ := ha
  exact ⟨k-((di s a y+8)/16),by unfold roundedOpening; linarith⟩

theorem roundedLowersLoss (r : ℝ) (s a x y : ℤ) : canonicalLoss r s (roundedOpening s a y) x y ≤ canonicalLoss r s a x y := by
  have bd := (roundedDeviation s a y).2
  have sq := mul_self_le_mul_self (abs_nonneg _) bd
  simp only [←pow_two,sq_abs] at sq
  have kj : ki s (roundedOpening s a y) x y ≤ ki s a x y := by unfold ki; linarith
  have cast : (ki s (roundedOpening s a y) x y:ℝ) ≤ (ki s a x y:ℝ) := by exact_mod_cast kj
  unfold canonicalLoss
  exact add_le_add_right (max_le_max_left _ (sub_le_sub_right (div_le_div_of_nonneg_right cast (by norm_num : (0:ℝ)≤64)) _)) _

theorem normalizedOpening {s a x y : ℤ} (es : Even s) (ea : Even a) (ex : Even x) (ey : Even y)
    (big : 128 ≤ s) (nearX : 50*s ≤ 100*x ∧ 100*x≤54*s) (nearY : 69*s ≤ 100*y ∧ 100*y≤72*s) :
    legal s (roundedOpening s a y) x y ∧ oriented s (roundedOpening s a y) x y := by
  have hd := abs_le.mp (roundedDeviation s a y).1
  dsimp only [di] at hd
  constructor
  · exact ⟨es,roundedIsEven ea,ex,ey,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨by omega,by omega,by omega,by omega⟩

theorem invariantCap {S A X Y : ℤ} {h C D : ℝ} (hs : (1:ℝ)≤S) (yl : (0:ℝ)≤Y) (ys : (Y:ℝ)≤S)
    (hl : 0≤h) (hu : h≤1) (root : 2*h^2-75*h+52=0) (dy : |(Y:ℝ)-h*S|≤C)
    (residual : |48*(S:ℝ)*X-64*(S:ℝ)^2+56*(S:ℝ)*Y-(Y:ℝ)^2|≤D) :
    let L := 8*D+300*C
    let M := L^2+83344*D
    boundK (bi S X Y) (di S A Y) (ki S A X Y) ≤ M*(M+4*L) := by
  let s : ℝ := S
  let x : ℝ := X
  let y : ℝ := Y
  let R := 48*s*x-64*s^2+56*s*y-y^2
  let b : ℝ := bi S X Y
  have re : ((ki S A X Y:ℤ):ℝ)-((di S A Y:ℤ):ℝ)^2=R := by simp only [ki,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,R,s,x,y]; ring
  have id : s*b-8*R=4*(y-h*s)*(2*y+2*h*s-75*s) := by
    have z := congrArg (fun v : ℝ => 4*s^2*v) root
    dsimp [b,s,x,y,R,bi] at *
    push_cast
    nlinarith only [z]
  have sp : 0<s := by change (0:ℝ)<S; linarith
  have hys : h*s ≤ s := by simpa using mul_le_mul_of_nonneg_right hu sp.le
  have slope : |2*y+2*h*s-75*s| ≤ 75*s := by
    have yp : 0≤y := yl
    have ymax : y ≤ s := ys
    have hs' : 0≤h*s := mul_nonneg hl sp.le
    rw [abs_le]; constructor <;> linarith
  have Ce : 0≤C := (abs_nonneg _).trans dy
  have De : 0≤D := (abs_nonneg _).trans residual
  have product := mul_le_mul dy slope (abs_nonneg _) Ce
  have Rlim : |R|≤D := residual
  have eq : s*b=8*R+4*((y-h*s)*(2*y+2*h*s-75*s)) := by linarith only [id,show 4*(y-h*s)*(2*y+2*h*s-75*s)=4*((y-h*s)*(2*y+2*h*s-75*s)) by ring]
  have lim : |b| ≤ 8*D+300*C := by
    have est := abs_add_le (8*R) (4*((y-h*s)*(2*y+2*h*s-75*s)))
    rw [←eq,abs_mul,abs_of_pos sp,abs_mul,abs_mul,abs_mul] at est
    norm_num at est
    change |y-h*s| * |2*y+2*h*s-75*s| ≤ C*(75*s) at product
    have SD := mul_le_mul_of_nonneg_right hs De
    change 1*D ≤ s*D at SD
    by_contra! wrong
    have pos := mul_pos sp (sub_pos.mpr wrong)
    nlinarith only [est,product,SD,Rlim,pos]
  let L := 8*D+300*C
  let M := L^2+83344*D
  have lm : |b^2+83344*R|≤M := by
    calc
      _ ≤ |b^2|+|83344*R| := abs_add_le _ _
      _ ≤ M := by
        rw [abs_pow,abs_mul]
        norm_num
        have le := mul_self_le_mul_self (abs_nonneg _) lim
        simp only [←pow_two,sq_abs] at le
        dsimp [M,L]
        linarith only [le,Rlim]
  change |b^2+83344*(((ki S A X Y:ℤ):ℝ)-((di S A Y:ℤ):ℝ)^2)| *
    (|b^2+83344*(((ki S A X Y:ℤ):ℝ)-((di S A Y:ℤ):ℝ)^2)|+4*|b|) ≤ M*(M+4*L)
  rw [re]
  exact mul_le_mul lm (add_le_add lm (by linarith [lim] : 4*|b|≤4*L)) (by positivity) ((abs_nonneg _).trans lm)

end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645.Geometry
open PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

theorem heightData : 1/2  ≤  locHeight ∧ locHeight  ≤  1 ∧ 2*locHeight^2-75*locHeight+52=0 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
  have sg := Real.sqrt_nonneg (5209:ℝ)
  have lo : 72  ≤  Real.sqrt (5209:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hi : Real.sqrt (5209:ℝ)  ≤  73 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  unfold locHeight; constructor
  · linarith
  exact ⟨by linarith,by nlinarith only [sq]⟩

theorem quarterCaps {s a x y E : ℝ} (sp : 0<s) (yl : 0 ≤ y) (yu : y ≤ s)
    (hx : |x-s*polSecond (y/s)| ≤ E/s) :
    x*y+(s-x)*s/4  ≤  dens*s^2+E ∧ a*(s-a)+(s-x)*(s-y)+(s-a)*y/4  ≤  dens*s^2+E := by
  let y' := y/s
  let x' := s*polSecond y'
  have unitY : 0  ≤  y' ∧ y'  ≤  1 := ⟨div_nonneg yl sp.le,(div_le_one sp).mpr yu⟩
  have h := heightData
  have peak := polPointwise locHeight y' h.2.2 h.2.1 unitY.2
  rw [peakDensity] at peak
  change polCubic y'  ≤  dens at peak
  have ceiling := mul_le_mul_of_nonneg_right peak (sq_nonneg s)
  have pp : x'*y+(s-x')*s/4=polCubic y'*s^2 := by dsimp [x',y',polSecond,polCubic]; field_simp; ring
  have nn : a*(s-a)+(s-x')*(s-y)+(s-a)*y/4+(a-(s/2-y/8))^2=polCubic y'*s^2 := by
    dsimp [x',y',polSecond,polCubic]; field_simp; ring
  change |x-x'| ≤ E/s at hx
  have dx := (le_div_iff₀ sp).mp hx
  have d0 (v : ℝ) (vabs : |v| ≤ s) : |(x-x')*v| ≤ E := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left vabs (abs_nonneg _)).trans dx
  have A := (abs_le.mp (d0 (y-s/4) (by rw [abs_le]; constructor <;> linarith))).2
  have B := (abs_le.mp (d0 (y-s) (by rw [abs_le]; constructor <;> linarith))).2
  exact ⟨by nlinarith only [pp,A,ceiling],by nlinarith only [nn,B,ceiling,sq_nonneg (a-(s/2-y/8))]⟩

theorem branchSlopes {s a x y E : ℝ} (big : 1 ≤ s) (yl : 0 ≤ y) (yu : y ≤ s)
    (dy : |y-locHeight*s| ≤ E) (da : |a-(s/2-y/8)| ≤ E) (dx : |x-s*polSecond (y/s)| ≤ E/s) :
    |(s-x)-((20+37*locHeight)/96)*s| ≤ 3*E ∧
    |(s-a)-((4+locHeight)/(8*locHeight))*y| ≤ 3*E ∧ |x-polSecond locHeight*s| ≤ 3*E := by
  let h := locHeight
  let w := y/s
  have hs : 0<s := by linarith
  obtain ⟨h0,h1,he⟩ := heightData
  change 1/2 ≤ h at h0; change h ≤ 1 at h1; change 2*h^2-75*h+52=0 at he
  have hp : 0<h := by linarith
  have er := (abs_nonneg _).trans dy
  have ew : 0  ≤  w ∧ w  ≤  1 := ⟨div_nonneg yl hs.le,(div_le_one hs).mpr yu⟩
  have diff : s*polSecond w-s*polSecond h = (y-h*s)*(-7/6+(w+h)/48) := by
    dsimp only [w,polSecond]; field_simp; ring
  have sl : |(-7/6+(w+h)/48)|  ≤  2 := by rw [abs_le]; constructor <;> linarith
  change |y-h*s| ≤ E at dy
  have yb := mul_le_mul dy sl (abs_nonneg _) er
  rw [←abs_mul,←diff] at yb
  have xe : |x-s*polSecond w| ≤ E := dx.trans (div_le_self er big)
  have sum := abs_sub_le x (s*polSecond w) (s*polSecond h)
  have xb : |x-polSecond h*s| ≤ 3*E := by rw [mul_comm (polSecond h) s]; linarith only [sum,yb,xe]
  have p' : (20+37*h)/96=1-polSecond h := by unfold polSecond; nlinarith only [he]
  change |(s-x)-(20+37*h)/96*s| ≤ 3*E ∧ |(s-a)-(4+h)/(8*h)*y| ≤ 3*E ∧ |x-polSecond h*s| ≤ 3*E
  refine ⟨?_,?_,xb⟩
  · rw [p',show (s-x)-(1-polSecond h)*s= -(x-polSecond h*s) by ring,abs_neg]; exact xb
  · have mh : |1/(2*h)| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    have ad := mul_le_mul dy mh (abs_nonneg _) er
    rw [←abs_mul] at ad
    have eq : (s-a)-(4+h)/(8*h)*y= -((a-(s/2-y/8))+(y-h*s)*(1/(2*h))) := by field_simp; ring
    rw [eq,abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [da,ad])

end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645_aux

theorem quadrant {W H x y C : ℤ} (w : 1≤W) (h : 1≤H) (hx : 0≤x) (hy : 0≤y)
    (xw : x≤W) (yh : y≤H) (bound : H*x+W*y ≤ C+x*y) :
    |x|≤C ∧ |y|≤C ∧ |H*x+W*y| ≤ 2*C := by
  have bx := mul_le_mul_of_nonneg_left yh hx
  have by' := mul_le_mul_of_nonneg_right xw hy
  have cx := mul_le_mul_of_nonneg_right h hx
  have cy := mul_le_mul_of_nonneg_right w hy
  rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (by positivity)]
  constructor
  · linarith
  constructor <;> linarith

theorem opposite {W H x y C : ℤ} (hx : 0<x) (hy : y<0)
    (pos : H*x+W*y ≤ C+x*y) (neg : -(H*x+W*y) ≤ C+x*y) :
    |x|≤C ∧ |y|≤C ∧ |H*x+W*y|≤2*C := by
  have bx := mul_nonneg hx.le (show 0 ≤ -1-y by omega)
  have by' := mul_nonneg (show 0≤x-1 by omega) (show 0≤-y by omega)
  have xy := mul_nonpos_of_nonneg_of_nonpos hx.le hy.le
  rw [abs_of_nonneg hx.le,abs_of_nonpos hy.le,abs_le]
  constructor
  · linarith
  exact ⟨by linarith,by constructor <;> linarith⟩

theorem cornerBounds {W H x y C : ℤ} (w : 1≤W) (h : 1≤H) (xw : |x|≤W) (yh : |y|≤H)
    (pos : H*x+W*y ≤ C+x*y) (neg : -(H*x+W*y) ≤ C+x*y) :
    |x|≤C ∧ |y|≤C ∧ |H*x+W*y|≤2*C := by
  by_cases pp : 0≤x ∧ 0≤y
  · exact quadrant w h pp.1 pp.2 (le_abs_self _ |>.trans xw) (le_abs_self _ |>.trans yh) pos
  by_cases nn : x≤0 ∧ y≤0
  · have bounds := quadrant (C:=C) (W:=W) (H:=H) (x:=-x) (y:=-y) w h (by omega) (by omega)
      (by linarith [(abs_le.mp xw).1]) (by linarith [(abs_le.mp yh).1]) (by linarith only [neg])
    simpa only [abs_neg,mul_neg,← neg_add,abs_neg] using bounds
  by_cases px : 0<x
  · exact opposite px (by omega) pos neg
  · have mix := opposite (C:=C) (W:=H) (H:=W) (x:=y) (y:=x) (by omega) (by omega)
      (by linarith only [pos]) (by linarith only [neg])
    exact ⟨mix.2.1,mix.1,by simpa only [add_comm] using mix.2.2⟩

theorem exactBisector (θ K : ℝ) (C : ℕ) (hK : 0≤K)
    (irr : ∀ x y : ℤ, (x:ℝ)+θ*(y:ℝ)=0 → x=0 ∧ y=0) :
    ∃ N : ℕ, ∀ W H u v : ℤ, 1≤W → 1≤H → (N:ℤ)≤H → 0≤u → u≤W → 0≤v → v≤H →
      |(W:ℝ)-θ*(H:ℝ)| ≤ K →
      W*H-(C:ℤ) ≤ 4*u*v → W*H-(C:ℤ) ≤ 4*(W-u)*(H-v) → 2*u=W ∧ 2*v=H := by
  classical
  let cap := Finset.Icc (-(C:ℤ)) (C:ℤ)
  let box := cap ×ˢ cap
  let f (p : ℤ × ℤ) : ℕ := ⌊(2*(C:ℝ)+K*(C:ℝ))/|(p.1:ℝ)+θ*(p.2:ℝ)|⌋₊+1
  refine ⟨box.sup f,?_⟩
  intro W H u v w h large u0 uw v0 vh near above below
  let x := 2*u-W
  let y := 2*v-H
  obtain ⟨bx,by',bl⟩ := cornerBounds (x:=x) (y:=y) w h
    (by rw [abs_le]; dsimp [x]; omega) (by rw [abs_le]; dsimp [y]; omega)
    (by dsimp [x,y]; nlinarith only [below]) (by dsimp [x,y]; nlinarith only [above])
  have small : |(H:ℝ)*(x:ℝ)+(W:ℝ)*(y:ℝ)| ≤ 2*(C:ℝ) := by exact_mod_cast bl
  have slack : |((W:ℝ)-θ*(H:ℝ))*(y:ℝ)| ≤ K*(C:ℝ) := by
    rw [abs_mul]; exact mul_le_mul near (by exact_mod_cast by') (abs_nonneg _) hK
  have e := abs_sub ((H:ℝ)*(x:ℝ)+(W:ℝ)*(y:ℝ)) (((W:ℝ)-θ*(H:ℝ))*(y:ℝ))
  have id : (H:ℝ)*(x:ℝ)+(W:ℝ)*(y:ℝ)-((W:ℝ)-θ*(H:ℝ))*(y:ℝ) = (H:ℝ)*((x:ℝ)+θ*(y:ℝ)) := by ring
  rw [id,abs_mul,abs_of_nonneg (show (0:ℝ)≤(H:ℝ) by exact_mod_cast (show 0≤H by omega))] at e
  have estimate := e.trans (add_le_add small slack)
  have hit : (x,y) ∈ box := by exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp bx),Finset.mem_Icc.mpr (abs_le.mp by')⟩
  have hlarge : (f (x,y):ℤ) ≤ H := (Int.ofNat_le.mpr (Finset.le_sup hit)).trans large
  have zero : (x:ℝ)+θ*(y:ℝ)=0 := by
    by_contra hn
    have price := (le_div_iff₀ (abs_pos.mpr hn)).mpr estimate
    have strict := Nat.lt_floor_add_one ((2*(C:ℝ)+K*(C:ℝ))/|(x:ℝ)+θ*(y:ℝ)|)
    change (2*(C:ℝ)+K*(C:ℝ))/|(x:ℝ)+θ*(y:ℝ)| < (⌊(2*(C:ℝ)+K*(C:ℝ))/|(x:ℝ)+θ*(y:ℝ)|⌋₊ : ℝ)+1 at strict
    have upper : (f (x,y):ℝ) ≤ (H:ℝ) := by exact_mod_cast hlarge
    dsimp only [f] at upper
    push_cast at upper
    linarith
  have both := irr x y zero
  dsimp [x,y] at both
  omega

theorem noIntegerRelation {θ : ℝ} (irr : Irrational θ) (x y : ℤ)
    (e : (x:ℝ)+θ*(y:ℝ)=0) : x=0 ∧ y=0 := by
  by_cases ny : y=0
  · subst y; simpa using e
  · exfalso
    apply (irrational_iff_ne_rational θ).mp irr (-x) y ny
    apply (eq_div_iff (by exact_mod_cast ny)).mpr
    push_cast
    linarith

theorem rectangleSlopes :
    let h := (75-Real.sqrt 5209)/4
    Irrational ((20+37*h)/96) ∧ Irrational ((4+h)/(8*h)) := by
  intro h
  have root : Irrational (Real.sqrt 5209) := by norm_num
  have hh : Irrational h := (root.natCast_sub 75).div_natCast (m:=4) (by decide)
  have ne := hh.ne_zero
  constructor
  · exact ((hh.natCast_mul (m:=37) (by decide)).natCast_add 20).div_natCast (m:=96) (by decide)
  · have hi := ((hh.natCast_div (m:=4) (by decide)).natCast_add 1).div_natCast (m:=8) (by decide)
    have e : (4+h)/(8*h)=(1+4/h)/8 := by field_simp; ring
    rw [e]; exact hi

end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645.Geometry
open PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

theorem forceCenters (E : ℝ) (pos : 0  ≤  E) : ∃ N : ℕ, ∀ s a x y u v m l : ℤ,
    (N:ℤ)  ≤  s → 1  ≤  s → 0  ≤  x → x < s → 0  ≤  a → a < s → 1  ≤  y → y  ≤  s → s  ≤  2*y →
    x  ≤  u → u  ≤  s → 0  ≤  v → v  ≤  s → a  ≤  m → m  ≤  s → 0  ≤  l → l  ≤  y →
    |(y:ℝ)-locHeight*s|  ≤  E → |(a:ℝ)-((s:ℝ)/2-(y:ℝ)/8)|  ≤  E →
    |(x:ℝ)-(s:ℝ)*polSecond ((y:ℝ)/(s:ℝ))|  ≤  E/(s:ℝ) →
    dens*(s:ℝ)^2-E  ≤  (x:ℝ)*y+min (((u:ℝ)-x)*v) (((s:ℝ)-u)*((s:ℝ)-v)) →
    dens*(s:ℝ)^2-E  ≤  (a:ℝ)*((s:ℝ)-a)+((s:ℝ)-x)*((s:ℝ)-y)+
      min (((m:ℝ)-a)*l) (((s:ℝ)-m)*((y:ℝ)-l)) →
    2*u=s+x ∧ 2*v=s ∧ 2*m=s+a ∧ 2*l=y := by
  let C := ⌈8*E⌉₊
  have ce : 8*E  ≤  (C:ℝ) := Nat.le_ceil _
  obtain ⟨ir,jr⟩ := rectangleSlopes
  change Irrational ((20+37*locHeight)/96) at ir
  change Irrational ((4+locHeight)/(8*locHeight)) at jr
  obtain ⟨np,fp⟩ := exactBisector _ (3*E) C (by positivity) (noIntegerRelation ir)
  obtain ⟨nm,fm⟩ := exactBisector _ (3*E) C (by positivity) (noIntegerRelation jr)
  refine ⟨max np (2*nm),?_⟩
  intro s a x y u v m l large s1 x0 xs a0 asmall y1 ys sh xu us v0 vs am ms l0 ly dy da dx pp mm
  have big : (1:ℝ) ≤ s := by exact_mod_cast s1
  have y0 : (0:ℝ) ≤ y := by exact_mod_cast (show 0 ≤ y by omega)
  have sy : (y:ℝ) ≤ s := by exact_mod_cast ys
  obtain ⟨ps,mslope,_⟩ := branchSlopes big y0 sy dy da dx
  obtain ⟨cp,cm⟩ := quarterCaps (a:=(a:ℝ)) (by linarith only [big] : (0:ℝ)<s) y0 sy dx
  have pos1 := pp.trans (add_le_add_right (min_le_left _ _) _)
  have pos2 := pp.trans (add_le_add_right (min_le_right _ _) _)
  have mix1 := mm.trans (add_le_add_right (min_le_left _ _) _)
  have mix2 := mm.trans (add_le_add_right (min_le_right _ _) _)
  have p₁ : (s-x)*s-(C:ℤ)  ≤  4*(u-x)*v := by exact_mod_cast (show ((s:ℝ)-x)*s-(C:ℝ)  ≤  4*((u:ℝ)-x)*v by linarith only [cp,pos1,ce])
  have p₂ : (s-x)*s-(C:ℤ)  ≤  4*((s-x)-(u-x))*(s-v) := by exact_mod_cast (show ((s:ℝ)-x)*s-(C:ℝ)  ≤  4*(((s:ℝ)-x)-((u:ℝ)-x))*((s:ℝ)-v) by linarith only [cp,pos2,ce])
  have m₁ : (s-a)*y-(C:ℤ)  ≤  4*(m-a)*l := by exact_mod_cast (show ((s:ℝ)-a)*y-(C:ℝ)  ≤  4*((m:ℝ)-a)*l by linarith only [cm,mix1,ce])
  have m₂ : (s-a)*y-(C:ℤ)  ≤  4*((s-a)-(m-a))*(y-l) := by exact_mod_cast (show ((s:ℝ)-a)*y-(C:ℝ)  ≤  4*(((s:ℝ)-a)-((m:ℝ)-a))*((y:ℝ)-l) by linarith only [cm,mix2,ce])
  have npl : (np:ℤ)  ≤  s := (Int.ofNat_le.mpr (le_max_left _ _)).trans large
  have nml : (nm:ℤ)  ≤  y := by
    have z := (Int.ofNat_le.mpr (le_max_right np (2*nm))).trans large
    push_cast at z; omega
  obtain ⟨pu,pv⟩ := fp (s-x) s (u-x) v (by omega) s1 npl (by omega) (by omega) v0 vs
    (by simpa only [Int.cast_sub] using ps) p₁ p₂
  obtain ⟨mu,ml⟩ := fm (s-a) y (m-a) l (by omega) y1 nml (by omega) (by omega) l0 ly
    (by simpa only [Int.cast_sub] using mslope) m₁ m₂
  omega

end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Geometry
open PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

namespace Grid

def coordN {n : ℕ} (i : Fin n) := i.val+1

theorem rootCoords {n : ℕ} (a : Fin n) : coords (a,a.rev)=
    ((coordN a:ℚ)/((n:ℚ)+1),1-(coordN a:ℚ)/((n:ℚ)+1)) := by
  have eq : a.rev.val+1+(a.val+1)=n+1 := by change n-(a.val+1)+1+(a.val+1)=n+1; have := a.isLt; omega
  ext1
  · simp [coords,unitPos,coordN]
  · have v : (a.rev.val:ℚ)+1+((a.val:ℚ)+1)=(n:ℚ)+1 := by exact_mod_cast eq
    change ((a.rev.val:ℚ)+1)/((n:ℚ)+1)=1-((a.val+1:ℕ):ℚ)/((n:ℚ)+1)
    push_cast; field_simp; exact (by linarith only [v])

theorem pointCoords {n : ℕ} (p : Cell n) : coords p=((coordN p.1:ℚ)/((n:ℚ)+1),(coordN p.2:ℚ)/((n:ℚ)+1)) := by simp [coords,unitPos,coordN]

end Grid

namespace Geom
open Grid

theorem coarseLocation {n B : ℕ} (a : Fin n) (q t u : Cell n) (half : 2*(a.val+1) ≤ n+1)
    (global : PEqualNP.Outside.L_lib_2645.Certificates.polBoxBound polInitial)
    {E : ℝ} (large : 1000000000*(E+1) ≤ (n:ℝ)+1) (ep : 0 ≤ E)
    (near : dens*((n:ℝ)+1)^2-E ≤ (B:ℝ))
    (score : (B:ℚ)/square n  ≤  min (polYesYes (coords (a,a.rev)) (coords q) (coords u))
      (polYesNo (coords (a,a.rev)) (coords q) (coords t))) :
    let S := (n:ℝ)+1
    let A : ℝ := coordN a
    let X : ℝ := coordN q.1
    let Y : ℝ := coordN q.2
    let K := 4*(E+1)
    |Y-locHeight*S| ≤ K ∧ |A-(S/2-Y/8)| ≤ K ∧ |X-S*polSecond (Y/S)| ≤ K/S ∧
    48714/100000  ≤  min (polYesYes (coords (a,a.rev)) (coords q) (coords u))
      (polYesNo (coords (a,a.rev)) (coords q) (coords t)) := by
  intro S A X Y K
  have sp : 0<S := by dsimp [S]; positivity
  have s1 : 1 ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have full : E  ≤  S^2/1000000 := by
    change 1000000000*(E+1) ≤ S at large
    nlinarith only [large,ep,s1,mul_nonneg sp.le (sub_nonneg.mpr s1)]
  have density : (48714/100000:ℝ)+1/1000000  ≤  dens := by
    have hh : (72173402/1000000:ℝ) ≤ Real.sqrt 5209 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    dsimp [dens]; linarith
  have thresh : 48714*(n+1)^2 ≤ 100000*B := by
    have low := mul_le_mul_of_nonneg_right density (sq_nonneg S)
    change dens*S^2-E ≤ (B:ℝ) at near
    exact_mod_cast (show 48714*((n:ℝ)+1)^2 ≤ 100000*(B:ℝ) by change 48714*S^2 ≤ 100000*(B:ℝ); linarith only [low,full,near])
  have scoreNorm := score
  rw [rootCoords,pointCoords q] at scoreNorm
  obtain ⟨_,above,_,p,m,st⟩ := locCombine global n (coordN a) (coordN q.1) (coordN q.2) B half
    q.1.isLt q.2.isLt thresh ⟨coords u,coords t,coordsUnit _,coordsUnit _,scoreNorm⟩
  let A' := A/S
  let V := (B:ℝ)/S^2
  change 1-A' ≤ Y/S at above
  change V ≤ (X/S)*(Y/S)+(1-X/S)/4 at p
  change V ≤ A'*(1-A')+(1-X/S)*(1-Y/S)+(1-A')*(Y/S)/4 at m
  change V+(71/64)*(Y/S-locHeight)^2+(1/3)*(A'-(1/2-(Y/S)/8))^2 ≤ polCubic locHeight at st
  have small : E/S^2  ≤  1/1024 := (div_le_iff₀ (sq_pos_of_pos sp)).mpr (by linarith only [full,sq_nonneg S])
  have ha : A' ≤ 1/2 := by
    apply (div_le_iff₀ sp).mpr
    change (coordN a:ℝ) ≤ (1/2)*((n:ℝ)+1)
    have w : 2*(coordN a:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast half
    linarith
  have bnd : dens-E/S^2 ≤ V := by
    apply (le_div_iff₀ (sq_pos_of_pos sp)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos sp).ne']; exact near
  obtain ⟨dy,dx⟩ := locateGrid sp small (by linarith only [above,ha]) bnd p m st
  change (Y-locHeight*S)^2 ≤ E at dy
  change |X-S*polSecond (Y/S)| ≤ 4*E/S at dx
  have ad : (A'-(1/2-(Y/S)/8))^2 ≤ 3*E/S^2 := by
    rw [peakDensity] at st
    change V+(71/64)*(Y/S-locHeight)^2+(1/3)*(A'-(1/2-(Y/S)/8))^2 ≤ dens at st
    rw [show 3*E/S^2=3*(E/S^2) by ring]
    linarith only [bnd,st,sq_nonneg (Y/S-locHeight)]
  have ad' := (le_div_iff₀ (sq_pos_of_pos sp)).mp ad
  have ident : (A'-(1/2-(Y/S)/8))^2*S^2=(A-(S/2-Y/8))^2 := by dsimp [A']; field_simp <;> ring
  rw [ident] at ad'
  have toAbs {v : ℝ} (vv : v^2 ≤ 3*E) : |v| ≤ K := by
    have ke : 0 ≤ K := by dsimp [K]; positivity
    have v' : |v|^2 ≤ 3*E := by simpa only [sq_abs] using vv
    change |v| ≤ 4*(E+1)
    nlinarith only [v',sq_nonneg (|v|-1),ep]
  refine ⟨toAbs (by linarith only [dy,ep]),toAbs ad',dx.trans (div_le_div_of_nonneg_right (by dsimp [K]; linarith) sp.le),?_⟩
  apply le_trans _ score
  apply (le_div_iff₀ (show 0<square n by unfold square; positivity)).mpr
  have qr : 48714*((n:ℚ)+1)^2 ≤ 100000*(B:ℚ) := by exact_mod_cast thresh
  unfold square; linarith only [qr]

end Geom
end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Geometry
open PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

namespace Geom
open Grid

theorem narrowLocation {n : ℕ} (a : Fin n) (q : Cell n) (E : ℝ) (large : 1000000000*(E+1) ≤ (n:ℝ)+1) (ep : 0 ≤ E)
    (dy : |(coordN q.2:ℝ)-locHeight*((n:ℝ)+1)| ≤ 4*(E+1))
    (da : |(coordN a:ℝ)-(((n:ℝ)+1)/2-(coordN q.2:ℝ)/8)| ≤ 4*(E+1))
    (dx : |(coordN q.1:ℝ)-((n:ℝ)+1)*polSecond ((coordN q.2:ℝ)/((n:ℝ)+1))| ≤ 4*(E+1)/((n:ℝ)+1)) :
    narrowBox.In (((coordN a:ℚ))/((n:ℚ)+1)) (coords q) := by
  let S := (n:ℝ)+1
  let A : ℝ := coordN a
  let X : ℝ := coordN q.1
  let Y : ℝ := coordN q.2
  let h := locHeight
  have sp : 0<S := by dsimp [S]; positivity
  have s1 : 1 ≤ S := by dsimp [S]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have yu : Y ≤ S := by have v : coordN q.2≤n+1 := by have := q.2.isLt; dsimp [coordN]; omega
                        dsimp [Y,S]; exact_mod_cast v
  have yl : 0 ≤ Y := Nat.cast_nonneg _
  have xx := (branchSlopes s1 yl yu dy da dx).2.2
  change |X-polSecond h*S| ≤ 3*(4*(E+1)) at xx
  have sq := heightData.2.2
  change 2*h^2-75*h+52=0 at sq
  have pol : polSecond h=(76-37*h)/96 := by unfold polSecond; nlinarith only [sq]
  have ll : (72173402/1000000:ℝ) ≤ Real.sqrt 5209 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have uu : Real.sqrt (5209:ℝ) ≤ 72173403/1000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hh : 7066492/10000000 ≤ h ∧ h ≤ 7066495/10000000 := by dsimp [h,locHeight]; constructor <;> linarith
  have bb := mul_le_mul_of_nonneg_right hh.1 sp.le
  have cc := mul_le_mul_of_nonneg_right hh.2 sp.le
  have qx0 : 5193121/10000000 ≤ polSecond h ∧ polSecond h ≤ 5193124/10000000 := by rw [pol]; constructor <;> linarith only [hh.1,hh.2]
  have xb := mul_le_mul_of_nonneg_right qx0.1 sp.le
  have xc := mul_le_mul_of_nonneg_right qx0.2 sp.le
  change |Y-h*S| ≤ 4*(E+1) at dy
  change |A-(S/2-Y/8)| ≤ 4*(E+1) at da
  change 1000000000*(E+1) ≤ S at large
  obtain ⟨ylo,yhi⟩ := abs_le.mp dy
  obtain ⟨alo,ahi⟩ := abs_le.mp da
  obtain ⟨xlo,xhi⟩ := abs_le.mp xx
  have res : (41166/100000:ℝ) ≤ A/S ∧ A/S ≤ 41167/100000 ∧ 51931/100000 ≤ X/S ∧ X/S ≤ 51932/100000 ∧
      70664/100000 ≤ Y/S ∧ Y/S ≤ 70665/100000 := by
    simp only [le_div_iff₀ sp,div_le_iff₀ sp]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  dsimp only [S,A,X,Y] at res
  rw [pointCoords]
  dsimp only [PolBox.In,narrowBox]
  obtain ⟨aa,ab,xa,xb,ya,yb⟩ := res
  repeat' apply And.intro
  all_goals apply (Rat.cast_le (K:=ℝ)).mp
  all_goals push_cast
  all_goals assumption

end Geom
end PEqualNP.Outside.L_lib_2645.Geometry

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom
open Grid

theorem scalePos {S B X Y U V : ℚ} (sp : 0<S)
    (bd : B/S^2 ≤ (X/S)*(Y/S)+min ((U/S-X/S)*(V/S)) ((1-U/S)*(1-V/S))) :
    B ≤ X*Y+min ((U-X)*V) ((S-U)*(S-V)) := by
  rw [←min_add_add_left] at bd ⊢
  obtain ⟨a,b⟩ := le_min_iff.mp bd
  apply le_min
  · have z := (div_le_iff₀ (sq_pos_of_pos sp)).mp a
    convert z using 1 <;> field_simp
  · have z := (div_le_iff₀ (sq_pos_of_pos sp)).mp b
    convert z using 1 <;> field_simp

theorem scaleMix {S B A X Y M L : ℚ} (sp : 0<S)
    (bd : B/S^2 ≤ (A/S)*(1-A/S)+(1-X/S)*(1-Y/S)+min ((M/S-A/S)*(L/S)) ((1-M/S)*(Y/S-L/S))) :
    B ≤ A*(S-A)+(S-X)*(S-Y)+min ((M-A)*L) ((S-M)*(Y-L)) := by
  rw [←min_add_add_left] at bd ⊢
  obtain ⟨a,b⟩ := le_min_iff.mp bd
  apply le_min
  · have z := (div_le_iff₀ (sq_pos_of_pos sp)).mp a
    convert z using 1 <;> field_simp
  · have z := (div_le_iff₀ (sq_pos_of_pos sp)).mp b
    convert z using 1 <;> field_simp

theorem dimensionalBranches {n B : ℕ} (a : Fin n) (q u t : Cell n)
    (box : narrowBox.In ((coordN a:ℚ)/((n:ℚ)+1)) (coords q))
    (competitive : 48714/100000  ≤  min (polYesYes (coords (a,a.rev)) (coords q) (coords u))
        (polYesNo (coords (a,a.rev)) (coords q) (coords t)))
    (score : (B:ℚ)/square n  ≤  min (polYesYes (coords (a,a.rev)) (coords q) (coords u))
        (polYesNo (coords (a,a.rev)) (coords q) (coords t))) :
    let S : ℤ := n+1
    let A : ℤ := coordN a
    let X : ℤ := coordN q.1
    let Y : ℤ := coordN q.2
    let U : ℤ := coordN u.1
    let V : ℤ := coordN u.2
    let M : ℤ := coordN t.1
    let L : ℤ := coordN t.2
    (B:ℤ) ≤ X*Y+min ((U-X)*V) ((S-U)*(S-V)) ∧ (B:ℤ) ≤ A*(S-A)+(S-X)*(S-Y)+min ((M-A)*L) ((S-M)*(Y-L)) ∧
    X ≤ U ∧ V ≤ Y ∧ X ≤ M ∧ L ≤ S-A ∧ 40*S ≤ 100*A ∧ 100*A ≤ 43*S ∧ 50*S ≤ 100*X ∧ 100*X ≤ 54*S ∧ 69*S ≤ 100*Y ∧ 100*Y ≤ 72*S := by
  intro S A X Y U V M L
  rw [rootCoords a] at competitive score
  obtain ⟨_,_,qxu,uqy,qxt,tY⟩ := lastRegions box (coordsUnit u) (coordsUnit t) competitive
  obtain ⟨p,m⟩ := terminalAreas box (coordsUnit u) (coordsUnit t) competitive
  rw [p,m,pointCoords q,pointCoords t,pointCoords u] at score
  dsimp only [square] at score
  have sp : (0:ℚ)<(n:ℚ)+1 := by positivity
  have pos := scalePos sp (le_min_iff.mp score).1
  have mix := scaleMix sp (le_min_iff.mp score).2
  have castN (i : Fin n) : ((coordN i:ℤ):ℚ)=(coordN i:ℚ) := by norm_cast
  constructor
  · dsimp only [S,X,Y,U,V]
    exact_mod_cast pos
  constructor
  · dsimp only [S,A,X,Y,M,L]
    exact_mod_cast mix
  rw [pointCoords q] at box
  rw [pointCoords q,pointCoords t] at qxt
  rw [pointCoords q,pointCoords u] at qxu uqy
  rw [pointCoords t] at tY
  simp only [PolBox.In,narrowBox,div_le_div_iff_of_pos_right sp,div_le_iff₀ sp,le_div_iff₀ sp] at box qxu uqy qxt
  have tl : (coordN t.2:ℚ) ≤ ((n:ℚ)+1)-(coordN a:ℚ) := by
    change (coordN t.2:ℚ)/((n:ℚ)+1) ≤ 1-(coordN a:ℚ)/((n:ℚ)+1) at tY
    have hu := (le_sub_iff_add_le).mp tY
    rw [←add_div,div_le_one sp] at hu
    linarith only [hu]
  dsimp only [S,A,X,Y,U,V,M,L]
  obtain ⟨al,ah,xl,xh,yl,yh⟩ := box
  refine ⟨by exact_mod_cast qxu,by exact_mod_cast uqy,by exact_mod_cast qxt,by exact_mod_cast tl,?_⟩
  have realBox : (40:ℚ)*((n:ℚ)+1) ≤ 100*(coordN a:ℚ) ∧ 100*(coordN a:ℚ) ≤ 43*((n:ℚ)+1) ∧
      50*((n:ℚ)+1) ≤ 100*(coordN q.1:ℚ) ∧ 100*(coordN q.1:ℚ) ≤ 54*((n:ℚ)+1) ∧
      69*((n:ℚ)+1) ≤ 100*(coordN q.2:ℚ) ∧ 100*(coordN q.2:ℚ) ≤ 72*((n:ℚ)+1) := by
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  exact_mod_cast realBox

end PEqualNP.Outside.L_lib_2645.Geometry.Geom

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom
open Grid PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates
def Zcoord {n : ℕ} (a : Fin n) : ℤ := coordN a

structure Centers {n : ℕ} (a : Fin n) (f : List Bool → Cell n) (K : ℝ) : Prop where
  root : f []=(a,a.rev)
  posX : 2*Zcoord (f [true,true]).1 = (n:ℤ)+1+Zcoord (f [true]).1
  posY : 2*Zcoord (f [true,true]).2 = (n:ℤ)+1
  mixX : 2*Zcoord (f [true,false]).1 = (n:ℤ)+1+Zcoord a
  mixY : 2*Zcoord (f [true,false]).2 = Zcoord (f [true]).2
  boxA : 40*((n:ℤ)+1)  ≤  100*Zcoord a ∧ 100*Zcoord a  ≤  43*((n:ℤ)+1)
  boxX : 50*((n:ℤ)+1)  ≤  100*Zcoord (f [true]).1 ∧ 100*Zcoord (f [true]).1  ≤  54*((n:ℤ)+1)
  boxY : 69*((n:ℤ)+1)  ≤  100*Zcoord (f [true]).2 ∧ 100*Zcoord (f [true]).2  ≤  72*((n:ℤ)+1)
  locY : |(Zcoord (f [true]).2:ℝ)-locHeight*((n:ℝ)+1)|  ≤  K
  defect : |48*((n:ℝ)+1)*(Zcoord (f [true]).1:ℝ)-64*((n:ℝ)+1)^2+56*((n:ℝ)+1)*(Zcoord (f [true]).2:ℝ)-(Zcoord (f [true]).2:ℝ)^2|  ≤  48*K

end PEqualNP.Outside.L_lib_2645.Geometry.Geom

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom
open Grid PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

theorem analyticDefect {s x y K : ℝ} (sp : 0<s) (dx : |x-s*polSecond (y/s)|  ≤  K/s) :
    |48*s*x-64*s^2+56*s*y-y^2|  ≤  48*K := by
  have eq : 48*s*x-64*s^2+56*s*y-y^2=48*s*(x-s*polSecond (y/s)) := by unfold polSecond; field_simp; ring
  rw [eq,abs_mul,abs_of_pos (by positivity)]
  have xle := (le_div_iff₀ sp).mp dx
  linarith only [xle,show (48*s)*|x-s*polSecond (y/s)|=48*(|x-s*polSecond (y/s)| * s) by ring]

theorem physicalCenters (L : ℝ) (global : PEqualNP.Outside.L_lib_2645.Certificates.polBoxBound polInitial) :
    let E := max (L+1) 0
    let K := 4*(E+1)
    ∃ N : ℕ, ∀ b t z : ℕ, ∀ hb : 0<b, 2 ≤ t → N ≤ b+2 → trueLoss b t z ≤ L →
      ∃ (a : Fin (b+1)) (f : List Bool → Cell (b+1)), Centers a f K ∧
        ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
          3+(2*t+z-3)*(Leaf.uncertain f y).card+Leaf.tip f y ≤ Mesh.fixedBudget b hb t z := by
  intro E K
  have ep : 0 ≤ E := le_max_right _ _
  have kp : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨cut,center⟩ := forceCenters K kp
  obtain ⟨size,wide⟩ := exists_nat_gt (1000000000*(E+1))
  refine ⟨max cut size,?_⟩
  intro b t z hb ht big loss
  let n := b+1
  let S : ℤ := (n:ℤ)+1
  let R : ℝ := (n:ℝ)+1
  have qS : ((b+2:ℕ):ℤ)=S := by dsimp [n,S] <;> push_cast <;> ring
  have rS : (S:ℝ)=R := by dsimp [S,R] <;> push_cast <;> rfl
  have large : 1000000000*(E+1) ≤ R := by
    have ls : size ≤ b+2 := by omega
    have lift : (size:ℝ) ≤ ((b+2:ℕ):ℝ) := by exact_mod_cast ls
    have eq : ((b+2:ℕ):ℝ)=R := by dsimp [R,n] <;> push_cast <;> ring
    exact wide.le.trans (eq ▸ lift)
  obtain ⟨a,f,v,half,root,near,score,actual,budget⟩ := physicalScores hb ht loss
  let q := f [true]
  let u := f [true,true]
  let A := Zcoord a
  let X := Zcoord q.1
  let Y := Zcoord q.2
  let U := Zcoord u.1
  let V := Zcoord u.2
  let M := Zcoord v.1
  let T := Zcoord v.2
  let B := residualFloor n (2*t+z-3) (Mesh.fixedBudget b hb t z)
  change dens*R^2-(L+1) ≤ (B:ℝ) at near
  have nearE : dens*R^2-E ≤ (B:ℝ) := by linarith only [near,le_max_left (L+1) (0:ℝ)]
  rw [root] at score
  obtain ⟨dy,da,dx,competitive⟩ := coarseLocation a q v u half global large ep nearE score
  have box := narrowLocation a q E large ep dy da dx
  obtain ⟨p,m,xu,vy,xm,ta,al,ah,xl,xh,yl,yh⟩ := dimensionalBranches a q u v box competitive score
  change (B:ℤ) ≤ X*Y+min ((U-X)*V) ((S-U)*(S-V)) at p
  change (B:ℤ) ≤ A*(S-A)+(S-X)*(S-Y)+min ((M-A)*T) ((S-M)*(Y-T)) at m
  change X ≤ U at xu; change V ≤ Y at vy; change X ≤ M at xm; change T ≤ S-A at ta
  change 40*S ≤ 100*A at al; change 100*A ≤ 43*S at ah
  change 50*S ≤ 100*X at xl; change 100*X ≤ 54*S at xh
  change 69*S ≤ 100*Y at yl; change 100*Y ≤ 72*S at yh
  have inSite (i : Fin n) : 1 ≤ Zcoord i ∧ Zcoord i<S := by
    dsimp [Zcoord,coordN,S]; have := i.isLt; omega
  have one : 1 ≤ S := by dsimp [S]; omega
  have sp : 0<R := by dsimp [R]; positivity
  have sizeI : (cut:ℤ) ≤ S := by rw [←qS]; exact_mod_cast (show cut ≤ b+2 by omega)
  have cost : dens*R^2-K ≤ (B:ℝ) := by dsimp [K]; linarith only [nearE,ep]
  have pR : (B:ℝ)  ≤  (X:ℝ)*Y+min (((U:ℝ)-X)*V) (((S:ℝ)-U)*((S:ℝ)-V)) := by exact_mod_cast p
  have mR : (B:ℝ)  ≤  (A:ℝ)*((S:ℝ)-A)+((S:ℝ)-X)*((S:ℝ)-Y)+min (((M:ℝ)-A)*T) (((S:ℝ)-M)*((Y:ℝ)-T)) := by exact_mod_cast m
  have dy' : |(Y:ℝ)-locHeight*(S:ℝ)| ≤ K := by rw [rS]; simpa only [Y,Zcoord,Int.cast_natCast,K,R,n] using dy
  have da' : |(A:ℝ)-((S:ℝ)/2-(Y:ℝ)/8)| ≤ K := by rw [rS]; simpa only [A,Y,Zcoord,Int.cast_natCast,K,R,n] using da
  have dx' : |(X:ℝ)-(S:ℝ)*polSecond ((Y:ℝ)/(S:ℝ))| ≤ K/(S:ℝ) := by rw [rS]; simpa only [X,Y,Zcoord,Int.cast_natCast,K,R,n] using dx
  rw [←rS] at cost
  obtain ⟨px,py,mx,my⟩ := center S A X Y U V M T sizeI one (by have := inSite q.1; omega) (inSite q.1).2
    (by have := inSite a; omega) (inSite a).2 (inSite q.2).1 (inSite q.2).2.le (by omega) xu (inSite u.1).2.le
    (by have h := (inSite u.2).1; change 0 ≤ Zcoord u.2; omega) (inSite u.2).2.le (by omega) (inSite v.1).2.le (by have h := (inSite v.2).1; change 0 ≤ Zcoord v.2; omega) (by omega)
    dy' da' dx' (cost.trans pR) (cost.trans mR)
  have actualV : v=f [true,false] := by
    apply actual; rw [root,memDown]; intro bad
    have w := bad.1
    change q.1.val ≤ a.val at w
    have ax : A<X := by omega
    dsimp [A,X,Zcoord,coordN] at ax; omega
  refine ⟨a,f,⟨root,px,py,?_,?_,⟨al,ah⟩,⟨xl,xh⟩,⟨yl,yh⟩,?_,?_⟩,budget⟩
  · simpa only [←actualV] using mx
  · simpa only [←actualV] using my
  · rw [rS] at dy'; exact dy'
  · rw [rS] at dx'; exact analyticDefect sp dx'

end PEqualNP.Outside.L_lib_2645.Geometry.Geom

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom

open Grid PEqualNP.Outside.L_lib_2645_aux

private theorem terminalSites {n : Nat} (f : List Bool → Cell n) :
    let y : Fin 3 → Bool := ![true,true,true]
    let z : Fin 3 → Bool := ![true,false,true]
    Leaf.yesSites f y = {f [], f [true], f [true,true]} ∧
    Leaf.noSites f y = ∅ ∧
    Leaf.yesSites f z = {f [], f [true,false]} ∧
    Leaf.noSites f z = {f [true]} := by
  have U : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp [Leaf.yesSites, Leaf.noSites, U, Leaf.query, List.ofFn_succ, Finset.filter_insert, Finset.filter_singleton]

theorem terminalAllYes {n : Nat} (f : List Bool → Cell n) :
    let y : Fin 3 → Bool := ![true,true,true]
    Leaf.compatible f y ∧
    (Leaf.uncertain f y).card + ((down (f []) ∪ down (f [true])) ∪ down (f [true,true])).card = n ^ 2 ∧
    (0 < (Leaf.uncertain f y).card → Leaf.tip f y = 1) := by
  classical
  intro y
  obtain ⟨yes, no, _, _⟩ := terminalSites f
  change Leaf.noSites f y = _ at no
  change Leaf.yesSites f y = _ at yes
  have lo : Leaf.lower (Leaf.yesSites f y) = (down (f []) ∪ down (f [true])) ∪ down (f [true,true]) := by
    rw [yes]
    ext x
    simp [Leaf.lower, memDown]
  have up : Leaf.upper (Leaf.noSites f y) = Finset.univ := by
    rw [no]
    simp [Leaf.upper]
  have comp : Leaf.compatible f y := by
    unfold Leaf.compatible
    rw [up]
    exact Finset.subset_univ _
  refine ⟨comp, ?_, ?_⟩
  · unfold Leaf.uncertain
    rw [up, lo, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp [Cell, pow_two]
  · intro h
    have ne := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h)
    simp [Leaf.tip, ne, no]

theorem terminalYesNoYes {n : Nat} (f : List Bool → Cell n)
    (qp : ¬f [true] ≤ f []) (qv : ¬f [true] ≤ f [true,false]) :
    let y : Fin 3 → Bool := ![true,false,true]
    Leaf.compatible f y ∧
    (Leaf.uncertain f y).card + (down (f []) ∪ down (f [true,false])).card
      + (Grid.up (f [true])).card = n ^ 2 ∧ Leaf.tip f y = 0 := by
  classical
  intro y
  obtain ⟨_,_,yes,no⟩ := terminalSites f
  change Leaf.noSites f y = _ at no
  change Leaf.yesSites f y = _ at yes
  have lo : Leaf.lower (Leaf.yesSites f y) = down (f []) ∪ down (f [true,false]) := by
    rw [yes]
    ext x
    simp [Leaf.lower, memDown]
  have high : Leaf.upper (Leaf.noSites f y) = (Grid.up (f [true]))ᶜ := by
    rw [no]
    ext x
    simp [Leaf.upper, memUp]
  have comp : Leaf.compatible f y := by
    unfold Leaf.compatible
    rw [lo, high]
    intro x hx
    apply Finset.mem_compl.mpr
    intro h
    rcases Finset.mem_union.mp hx with hx | hx
    · exact qp ((memUp.mp h).trans (memDown.mp hx))
    · exact qv ((memUp.mp h).trans (memDown.mp hx))
  refine ⟨comp, ?_, ?_⟩
  · unfold Leaf.compatible at comp
    unfold Leaf.uncertain
    rw [←lo, Finset.card_sdiff_add_card_eq_card comp, high, Finset.card_compl]
    have h := Finset.card_le_univ (Grid.up (f [true]))
    simp only [Cell, Fintype.card_prod, Fintype.card_fin, pow_two] at *
    omega
  · simp [Leaf.tip, yes, no]

end PEqualNP.Outside.L_lib_2645.Geometry.Geom



namespace PEqualNP.Outside.L_lib_2645.Geometry.Grid

theorem downCardNat {n : Nat} (p : Cell n) :
    (down p).card = (p.1.val+1)*(p.2.val+1) := by
  simp [down]

theorem upCardNat {n : Nat} (q : Cell n) :
    (up q).card = (n-q.1.val)*(n-q.2.val) := by
  simp [up]

theorem pairCardNat {n : Nat} (r u : Cell n) (hx : r.1 ≤ u.1) (hy : u.2 ≤ r.2) :
    (down r ∪ down u).card =
      (r.1.val+1)*(r.2.val+1) + (u.1.val-r.1.val)*(u.2.val+1) := by
  have infimum : r ⊓ u = (r.1, u.2) := Prod.ext (min_eq_left hx) (min_eq_right hy)
  have count := Finset.card_union_add_card_inter (down r) (down u)
  rw [downInter, infimum] at count
  simp only [downCardNat] at count
  have h : (u.1.val-r.1.val) + (r.1.val+1) = u.1.val+1 := by
    have : r.1.val ≤ u.1.val := hx
    omega
  have split : (u.1.val+1)*(u.2.val+1) = (u.1.val-r.1.val)*(u.2.val+1) + (r.1.val+1)*(u.2.val+1) := by
    rw [←h, Nat.add_mul]
  rw [split] at count
  omega

end PEqualNP.Outside.L_lib_2645.Geometry.Grid

namespace PEqualNP.Outside.L_lib_2645_aux

theorem feesForceLoss {b t z : ℕ} (hb : 0<b) (ht : 2 ≤ t) (a x y : ℤ) :
    let s : ℤ := b+2
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    let Q : ℝ := Mesh.fixedBudget b hb t z
    let P := (x:ℝ)*y+((s:ℝ)-x)*s/4
    let M := (a:ℝ)*(s-a)+((s:ℝ)-x)*(s-y)+((s:ℝ)-a)*y/4
    4+r*(((s:ℝ)-1)^2-P) ≤ Q → 3+r*(((s:ℝ)-1)^2-M) ≤ Q →
    canonicalLoss r s a x y  ≤  trueLoss b t z := by
  intro s r Q P M p m
  have rr : 0<r := by dsimp [r]; exact_mod_cast (show 0<2*t+z-3 by omega)
  have rel : (ki s a x y:ℝ)/64=P-M := by dsimp [ki,di,P,M]; push_cast; ring
  have pos : ((s:ℝ)-1)^2-P  ≤  (Q-4)/r := (le_div_iff₀ rr).mpr (by linarith only [p,mul_comm r (((s:ℝ)-1)^2-P)])
  have mix : ((s:ℝ)-1)^2-M-1/r  ≤  (Q-4)/r := by
    apply (le_div_iff₀ rr).mpr
    rw [sub_mul,div_mul_cancel₀ _ rr.ne']
    linarith only [m,mul_comm r (((s:ℝ)-1)^2-M)]
  unfold trueLoss
  rw [publicBudget_width hb]
  change canonicalLoss r s a x y ≤ (Q-4)/r-(((s:ℝ)-1)^2-dens*(s:ℝ)^2)
  dsimp only [canonicalLoss]
  rw [rel]
  change dens*(s:ℝ)^2-P+max 0 (P-M-1/r) ≤ _
  rw [←max_add_add_left]
  apply max_le <;> linarith only [pos,mix]

theorem closeLowerNormal {b t z : ℕ} (hb : 0<b) (ht : 2 ≤ t) (a x y : ℤ) {C D : ℝ} :
    let s : ℤ := b+2
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    let h := (75-Real.sqrt 5209)/4
    let L := 8*D+300*C
    let K := (L^2+83344*D)*(L^2+83344*D+4*L)
    128 ≤ s → Even s → Even a → Even x → Even y →
    (50*s ≤ 100*x ∧ 100*x ≤ 54*s) → (69*s ≤ 100*y ∧ 100*y ≤ 72*s) →
    |(y:ℝ)-h*s| ≤ C → |48*(s:ℝ)*x-64*(s:ℝ)^2+56*(s:ℝ)*y-(y:ℝ)^2| ≤ D →
    canonicalLoss r s a x y ≤ trueLoss b t z →
    ∃ A X Y : ℤ, legal s A X Y ∧ |(di s A Y:ℝ)| ≤ 8 ∧ boundK (bi s X Y) (di s A Y) (ki s A X Y) ≤ K ∧
      trueLoss b t z=canonicalLoss r s A X Y := by
  intro s r h L K big es ea ex ey xx yy dy res lower
  obtain ⟨good,ori⟩ := normalizedOpening es ea ex ey big xx yy
  let A := roundedOpening s a y
  change legal s A x y at good
  have sc : ((b+2:ℕ):ℤ)=s := by dsimp [s]
  have upper := allRealizedUpper (b:=b) hb (t:=t) (z:=z) ht (a:=A) (x:=x) (y:=y) (sc.symm ▸ good) (sc.symm ▸ ori)
  rw [sc] at upper
  have orig := roundedLowersLoss r s a x y
  have value : trueLoss b t z=canonicalLoss r s A x y := upper.antisymm (orig.trans lower)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
  have rt := Real.sqrt_nonneg (5209:ℝ)
  have rlo : 72 ≤ Real.sqrt (5209:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have rhi : Real.sqrt (5209:ℝ) ≤ 73 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have cap := invariantCap (S:=s) (A:=A) (X:=x) (Y:=y) (by exact_mod_cast (show (1:ℤ) ≤ s by omega))
    (by exact_mod_cast (show (0:ℤ) ≤ y by omega)) (by exact_mod_cast (show y ≤ s by omega))
    (by dsimp [h]; linarith only [rhi] : 0 ≤ h) (by dsimp [h]; linarith only [rlo]) (by dsimp [h]; nlinarith only [sq]) dy res
  exact ⟨A,x,y,good,by exact_mod_cast (roundedDeviation s a y).1,cap,value⟩

end PEqualNP.Outside.L_lib_2645_aux

namespace PEqualNP.Outside.L_lib_2645.Geometry.Geom
open Grid PEqualNP.Outside.L_lib_2645_aux PEqualNP.Outside.L_lib_2645.Certificates

private theorem zcoord_le {n : ℕ} {i j : Fin n} : Zcoord i  ≤  Zcoord j ↔ i ≤ j := by simp [Zcoord,coordN]

private theorem zcoord_rev {n : ℕ} (a : Fin n) : Zcoord a.rev=(n:ℤ)+1-Zcoord a := by
  dsimp only [Zcoord,coordN]; push_cast
  have e : a.rev.val + (a.val+1)=n := by change n-(a.val+1)+(a.val+1)=n; have := a.isLt; omega
  have h : (a.rev.val:ℤ)+((a.val:ℤ)+1)=(n:ℤ) := by exact_mod_cast e
  linarith

private theorem pairCardR {n : ℕ} (p v : Cell n) (px : p.1 ≤ v.1) (vy : v.2 ≤ p.2) :
    (((down p ∪ down v).card:ℕ):ℝ)=(Zcoord p.1:ℝ)*Zcoord p.2+((Zcoord v.1:ℝ)-Zcoord p.1)*Zcoord v.2 := by
  rw [pairCardNat p v px vy]
  have sub : p.1.val ≤ v.1.val := px
  simp only [Zcoord,coordN,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub sub,Int.cast_natCast,Int.cast_add,Int.cast_one]
  ring

private theorem upCardR {n : ℕ} (q : Cell n) : (((Grid.up q).card:ℕ):ℝ)=
    ((n:ℝ)+1-Zcoord q.1)*((n:ℝ)+1-Zcoord q.2) := by
  rw [upCardNat q]
  simp only [Zcoord,coordN,Nat.cast_mul,Nat.cast_sub q.1.isLt.le,Nat.cast_sub q.2.isLt.le,
    Nat.cast_add,Nat.cast_one,Int.cast_natCast,Int.cast_add,Int.cast_one]
  ring

theorem centeredFees {b t z : ℕ} (hb : 0<b) (ht : 2 ≤ t) (big : 128 ≤ b+2)
    (a : Fin (b+1)) (f : List Bool → Cell (b+1)) {K : ℝ} (c : Centers a f K)
    (budget : ∀ y : Fin 3 → Bool, y 0=true → Leaf.compatible f y →
      3+(2*t+z-3)*(Leaf.uncertain f y).card+Leaf.tip f y ≤ Mesh.fixedBudget b hb t z) :
    canonicalLoss ((2*t+z-3:ℕ):ℝ) (b+2:ℕ) (Zcoord a) (Zcoord (f [true]).1) (Zcoord (f [true]).2)  ≤  trueLoss b t z := by
  let n := b+1
  let s : ℤ := (n:ℤ)+1
  let p := f []
  let q := f [true]
  let u := f [true,true]
  let v := f [true,false]
  let A := Zcoord a
  let X := Zcoord q.1
  let Y := Zcoord q.2
  let U := Zcoord u.1
  let V := Zcoord u.2
  let M := Zcoord v.1
  let L := Zcoord v.2
  let r : ℝ := ((2*t+z-3:ℕ):ℝ)
  let Q : ℝ := Mesh.fixedBudget b hb t z
  obtain ⟨root,uc,vc,mc,lc,⟨al,ah⟩,⟨xl,xh⟩,⟨yl,yh⟩,_,_⟩ := c
  change p=(a,a.rev) at root
  change 2*U=s+X at uc; change 2*V=s at vc; change 2*M=s+A at mc; change 2*L=Y at lc
  change 40*s ≤ 100*A at al; change 100*A ≤ 43*s at ah
  change 50*s ≤ 100*X at xl; change 100*X ≤ 54*s at xh
  change 69*s ≤ 100*Y at yl; change 100*Y ≤ 72*s at yh
  have sb : 128 ≤ s := by dsimp [s,n]; omega
  have sN : ((b+2:ℕ):ℤ)=s := by dsimp [s,n]; push_cast; ring
  have sR : (n:ℝ)=(s:ℝ)-1 := by dsimp [s]; push_cast; ring
  have pa : Zcoord p.1=A := by rw [root]
  have py : Zcoord p.2=s-A := by rw [root]; exact zcoord_rev a
  have pq : p ≤ q := ⟨zcoord_le.mp (by rw [pa]; change A ≤ X; omega),zcoord_le.mp (by rw [py]; change s-A ≤ Y; omega)⟩
  have qur : q.1 ≤ u.1 := zcoord_le.mp (by change X ≤ U; omega)
  have urq : u.2 ≤ q.2 := zcoord_le.mp (by change V ≤ Y; omega)
  have pvr : p.1 ≤ v.1 := zcoord_le.mp (by rw [pa]; change A ≤ M; omega)
  have vrp : v.2 ≤ p.2 := zcoord_le.mp (by rw [py]; change L ≤ s-A; omega)
  have qp : ¬ q ≤ p := by intro z; have w := zcoord_le.mpr z.1; rw [pa] at w; change X ≤ A at w; omega
  have qv : ¬ q ≤ v := by intro z; have w := zcoord_le.mpr z.2; change Y ≤ L at w; omega
  let h : Fin 3 → Bool := ![true,true,true]
  let m : Fin 3 → Bool := ![true,false,true]
  obtain ⟨hg,hcard,tip⟩ := terminalAllYes f
  obtain ⟨mg,mcard,tip0⟩ := terminalYesNoYes f qp qv
  have unionD : down p ∪ down q = down q := Finset.union_eq_right.mpr (fun _ z => memDown.mpr ((memDown.mp z).trans pq))
  change (Leaf.uncertain f h).card+((down p∪down q)∪down u).card=n^2 at hcard
  rw [unionD] at hcard
  have hp : ((Leaf.uncertain f h).card:ℝ)+((down q ∪ down u).card:ℝ)=(n:ℝ)^2 := by exact_mod_cast hcard
  have mp : ((Leaf.uncertain f m).card:ℝ)+((down p ∪ down v).card:ℝ)+((Grid.up q).card:ℝ)=(n:ℝ)^2 := by exact_mod_cast mcard
  rw [pairCardR q u qur urq,sR] at hp
  rw [pairCardR p v pvr vrp,upCardR q,pa,py,sR] at mp
  let P := (X:ℝ)*Y+((s:ℝ)-X)*s/4
  let T := (A:ℝ)*(s-A)+((s:ℝ)-X)*(s-Y)+((s:ℝ)-A)*Y/4
  have ucR : 2*(U:ℝ)=(s:ℝ)+X := by exact_mod_cast uc
  have vcR : 2*(V:ℝ)=(s:ℝ) := by exact_mod_cast vc
  have mcR : 2*(M:ℝ)=(s:ℝ)+A := by exact_mod_cast mc
  have lcR : 2*(L:ℝ)=(Y:ℝ) := by exact_mod_cast lc
  change ((Leaf.uncertain f h).card:ℝ)+((X:ℝ)*Y+((U:ℝ)-X)*V)=((s:ℝ)-1)^2 at hp
  change ((Leaf.uncertain f m).card:ℝ)+((A:ℝ)*((s-A:ℤ):ℝ)+((M:ℝ)-A)*L)+
    ((s:ℝ)-1+1-X)*((s:ℝ)-1+1-Y)=((s:ℝ)-1)^2 at mp
  push_cast at mp
  have uVal : (U:ℝ)=((s:ℝ)+X)/2 := by linarith only [ucR]
  have vVal : (V:ℝ)=(s:ℝ)/2 := by linarith only [vcR]
  have mVal : (M:ℝ)=((s:ℝ)+A)/2 := by linarith only [mcR]
  have lVal : (L:ℝ)=(Y:ℝ)/2 := by linarith only [lcR]
  rw [uVal,vVal] at hp; rw [mVal,lVal] at mp
  have posFree : ((Leaf.uncertain f h).card:ℝ)=((s:ℝ)-1)^2-P := by dsimp [P]; linarith only [hp]
  have mixFree : ((Leaf.uncertain f m).card:ℝ)=((s:ℝ)-1)^2-T := by dsimp [T]; linarith only [mp]
  have sbR : (128:ℝ) ≤ s := by exact_mod_cast sb
  have xPos : (0:ℝ) ≤ X := by exact_mod_cast (show (0:ℤ) ≤ X by omega)
  have xLim : (X:ℝ) ≤ s := by exact_mod_cast (show X ≤ s by omega)
  have yLim : 100*(Y:ℝ) ≤ 72*(s:ℝ) := by exact_mod_cast yh
  have Upos : 0<((Leaf.uncertain f h).card:ℝ) := by
    have left := mul_nonneg xPos (show 0 ≤ (3/4)*(s:ℝ)-Y by linarith)
    have right := mul_nonneg (sub_nonneg.mpr xLim) (show (0:ℝ) ≤ s by linarith)
    have S2 := mul_nonneg (show 0 ≤ (s:ℝ)-100 by linarith) (show (0:ℝ) ≤ s by linarith)
    dsimp only [P] at posFree
    nlinarith only [posFree,left,right,S2,sbR]
  have tip1 := tip (by exact_mod_cast Upos)
  have posBound := budget h rfl hg
  have mixBound := budget m rfl mg
  change Leaf.tip f h=1 at tip1; change Leaf.tip f m=0 at tip0
  rw [tip1] at posBound; rw [tip0] at mixBound
  have wP : 3+r*((Leaf.uncertain f h).card:ℝ)+1 ≤ Q := by dsimp only [r,Q]; exact_mod_cast posBound
  have wM : 3+r*((Leaf.uncertain f m).card:ℝ)+0 ≤ Q := by dsimp only [r,Q]; exact_mod_cast mixBound
  rw [posFree] at wP; rw [mixFree] at wM
  rw [sN]
  apply feesForceLoss hb ht A X Y
  · change 4+r*(((s:ℝ)-1)^2-P) ≤ Q; linarith only [wP]
  · change 3+r*(((s:ℝ)-1)^2-T) ≤ Q; linarith only [wM]

end PEqualNP.Outside.L_lib_2645.Geometry.Geom

namespace PEqualNP.Outside.L_lib_2645_aux
open PEqualNP.Outside.L_lib_2645.Geometry PEqualNP.Outside.L_lib_2645.Geometry.Geom PEqualNP.Outside.L_lib_2645.Certificates

theorem provedLowerNormal (t z : ℕ) (ht : 2 ≤ t) : lowerNormal ((2*t+z-3:ℕ):ℝ) (publicLoss t z) := by
  intro B
  let E := max (B+1) 0
  let C := 4*(E+1)
  let D := 48*C
  let H := 8*D+300*C
  let K := (H^2+83344*D)*(H^2+83344*D+4*H)
  obtain ⟨N,all⟩ := physicalCenters B fastNumberCertificate
  refine ⟨K,max N 128,?_⟩
  intro S large low
  let b := S.toNat-2
  have hb : 0<b := by dsimp [b]; omega
  have sN : ((b+2:ℕ):ℤ)=S := by dsimp [b]; omega
  have big : 128 ≤ b+2 := by omega
  have adequate : N ≤ b+2 := by omega
  have same : publicLoss t z S=trueLoss b t z := by rw [←sN]; rfl
  obtain ⟨a,f,c,budget⟩ := all b t z hb ht adequate (same ▸ low)
  let A := Zcoord a
  let X := Zcoord (f [true]).1
  let Y := Zcoord (f [true]).2
  let U := Zcoord (f [true,true]).1
  let V := Zcoord (f [true,true]).2
  let M := Zcoord (f [true,false]).1
  let L := Zcoord (f [true,false]).2
  have sw : ((b+1:ℕ):ℤ)+1=S := by rw [←sN]; push_cast; ring
  have eqS : (b:ℤ)+2=S := by rw [←sN]; push_cast; ring
  have rs : ((b+1:ℕ):ℝ)+1=(S:ℝ) := by exact_mod_cast sw
  have uc := c.posX; have vc := c.posY; have mc := c.mixX; have lc := c.mixY
  rw [sw] at uc vc mc
  change 2*U=S+X at uc; change 2*V=S at vc; change 2*M=S+A at mc; change 2*L=Y at lc
  have evenS : Even S := ⟨V,by omega⟩
  have evenA : Even A := ⟨M-V,by omega⟩
  have evenX : Even X := ⟨U-V,by omega⟩
  have evenY : Even Y := ⟨L,by omega⟩
  have xw := c.boxX; have yw := c.boxY
  rw [sw] at xw yw
  have dy := c.locY; have res := c.defect
  rw [rs] at dy res
  have lb := centeredFees hb ht big a f c budget
  rw [sN] at lb
  have close := closeLowerNormal (C:=C) (D:=D) hb (z:=z) ht A X Y
  dsimp only at close
  rw [eqS] at close
  obtain ⟨v,x,y,legal,dev,charge,exactValue⟩ := close (by omega) evenS evenA evenX evenY xw yw dy res lb
  exact ⟨v,x,y,legal,dev,charge,same.trans exactValue⟩

end PEqualNP.Outside.L_lib_2645_aux

theorem PEqualNP.Outside.L_lib_2645 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let density : ℝ := (5209*Real.sqrt 5209-375203)/1536
∃ Q : Nat → Nat → Nat → Nat,
 (∀ b : Nat, 0 < b →
  let s : Nat := 2
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let proper := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1))
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let J := V.filter (fun v => band v.1 ∧ band v.2 ∧ ¬ border v.1 ∧ ¬ border v.2)
  let n := b+1
  let X := Nat × Nat
  ∃ a full : C, proper a ∧
    (∀ v ∈ V, border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) →
      (a v.1 v.2).val = affine v.1 v.2) ∧
    (let fits := fun (f : C) => proper f ∧ agree (V \ J) f a
     fits full ∧ (∀ v ∈ J, a v.1 v.2 ≠ full v.1 v.2) ∧
     (∀ f : C, fits f → wind f = wind a) ∧
     ∀ t z : Nat, 2 ≤ t →
       let h : Nat := 3
       let spent := fun (f : C) =>
         (if f p p = a p p then 0 else 1) + (if f (p+b) (p+b) = full (p+b) (p+b) then 0 else 1)
       let works := fun (q : Nat) =>
         ∃ (P : List (Fin 3) → X) (B : List (Fin 3) → List X),
           let seq := fun (y : Fin h → Fin 3) => List.ofFn (fun i : Fin h => P ((List.ofFn y).take i.val))
           let path := fun (f : C) (y : Fin h → Fin 3) => ∀ i : Fin h,
             let u := P ((List.ofFn y).take i.val)
             y i = f u.1 u.2
           let legal := fun (f : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))) =>
             let word := (B (List.ofFn y)).map (fun u => f u.1 u.2)
             ans.length = word.length ∧ (ans.filter (fun v => decide (v = none))).length ≤ z ∧
               spent f + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
           (∀ y, (seq y).Nodup ∧ (∀ u ∈ seq y, u ∈ J) ∧ ∀ u ∈ B (List.ofFn y), u ∈ J) ∧
           (∀ f : C, fits f → ∀ y, path f y → h+(B (List.ofFn y)).length ≤ q) ∧
           ∀ (f g : C) (y : Fin h → Fin 3) (ans : List (Option (Fin 3))),
             fits f → fits g → path f y → path g y → legal f y ans → legal g y ans → agree V f g
       ∀ q : Nat, works q ↔ Q (b+2) t z ≤ q)) ∧
 (∀ t z : Nat, 2 ≤ t →
   let r : ℝ := ((2*t+z-3 : Nat) : ℝ)
   let root := Real.sqrt 5209
   let h := (75-root)/4
   let loss := fun S : Nat => ((Q S t z : ℝ)-4)/r-(((S : ℝ)-1)^2-density*(S : ℝ)^2)
   let recurs := fun u : ℝ => ∀ δ : ℝ, 0 < δ → ∀ N : Nat,
     ∃ S : Nat, max 3 N ≤ S ∧ |loss S-u| < δ
   (∀ B : ℝ, {u : ℝ | recurs u ∧ u ≤ B}.Finite) ∧
   ∀ u : ℝ, recurs u ↔ ∃ s A X Y : Nat, Even s ∧ Even A ∧ Even X ∧ Even Y ∧
     0 < A ∧ A < s ∧ 0 < X ∧ X < s ∧ 0 < Y ∧ Y < s ∧
     let v : ℝ := s
     let a : ℝ := A
     let x : ℝ := X
     let y : ℝ := Y
     let b := 384*x+148*y-304*v
     let d := 8*a-4*v+y
     let j := (48*v*x-64*v^2+56*v*y-y^2+d^2)/64
     |d| ≤ 8 ∧ u = b^2/(1024*root)+(h-1/4)*d^2/48-
       (4*h-1)*j/3+max 0 (j-1/r))) := by
  exact PEqualNP.Outside.L_lib_2645_aux.reduceStatement PEqualNP.Outside.L_lib_2645_aux.provedLowerNormal
