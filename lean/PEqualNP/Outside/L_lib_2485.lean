import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2485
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

def query {X : Type*} (site : List Bool → X) (y : Fin 3 → Bool) (i : Fin 3) : X :=
  site ((List.ofFn y).take i.val)

def yesSites {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin 3 → Bool) : Finset X :=
  (Finset.univ.filter (fun i => y i = true)).image (query site y)

def noSites {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin 3 → Bool) : Finset X :=
  (Finset.univ.filter (fun i => y i = false)).image (query site y)

theorem readSites {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin 3 → Bool) :
    (yesSites site y).Nonempty ∨ (noSites site y).Nonempty := by
  cases h : y 0 with
  | false => right; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  | true => left; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

theorem siteTrace {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin 3 → Bool) (I : Finset X) :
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

def recover {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (t z q : Nat) : Prop :=
  ∃ (site : List Bool → X) (bank : (Fin 3 → Bool) → List X),
    (∀ y, (List.ofFn (query site y)).Nodup) ∧
    (∀ I, ideal I → ∀ y, sameTrace (yesSites site y) (noSites site y) I → 3+(bank y).length ≤ q) ∧
    ∀ I J, ideal I → ideal J → ∀ y, sameTrace (yesSites site y) (noSites site y) I →
      sameTrace (yesSites site y) (noSites site y) J → ∀ ans,
      terminalLegal t z (penalty bot top I) (bank y) (encode base full I) ans →
      terminalLegal t z (penalty bot top J) (bank y) (encode base full J) ans → I=J

end Leaf

namespace Leaf

noncomputable def uncertain {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin 3 → Bool) : Finset X := upper (noSites site y) \ lower (yesSites site y)

def compatible {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin 3 → Bool) : Prop := lower (yesSites site y) ⊆ upper (noSites site y)

theorem recoverLower {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (t z q : Nat) (ht : 2 ≤ t) (ok : recover bot top base full t z q) :
    ∃ site : List Bool → X, (∀ y, (List.ofFn (query site y)).Nodup) ∧
      ∀ y, compatible site y → 3+(2*t+z-3)*(uncertain site y).card ≤ q := by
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

theorem recoverUpper {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (site : List Bool → X)
    (nd : ∀ y, (List.ofFn (query site y)).Nodup)
    (cost : ∀ y, compatible site y → 4+(2*t+z-3)*(uncertain site y).card ≤ q) :
    recover bot top base full t z q := by
  classical
  let bank y := repeatBank (2*t+z-3) (uncertain site y) (extra bot top (yesSites site y))
  refine ⟨site,bank,nd,?_,?_⟩
  · intro I ii y tr
    have fi := (fits_iff _ _ _).mpr ⟨ii,tr⟩
    have h := cost y (fi.2.1.trans fi.2.2)
    dsimp only [bank]
    rw [repeatLength]
    omega
  · intro I J ii ij y si sj ans lp lq
    by_contra diff
    exact terminalUpper base full sep bot top least greatest t z ht _ _ (readSites site y)
      I J ((fits_iff _ _ _).mpr ⟨ii,si⟩) ((fits_iff _ _ _).mpr ⟨ij,sj⟩) diff ans lp lq

theorem recover_mono {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    {bot top : X} {base full : X → A} {t z q q' : Nat} (ok : recover bot top base full t z q)
    (qq : q ≤ q') : recover bot top base full t z q' := by
  obtain ⟨site,bank,nd,price,sep⟩ := ok
  exact ⟨site,bank,nd,fun I ii y tr => (price I ii y tr).trans qq,sep⟩

end Leaf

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
    974287/2000000 < polCubic h :=
  lt_of_lt_of_le (by norm_num [polCubic] : (974287/2000000:ℝ) < polCubic (53/75))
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

def traceCut : ℚ := 974287/2000000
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

theorem polSharpPair {a : ℚ} {q s t : PolPt} (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (uq : polUnit q) (us : polUnit s) (ut : polUnit t) (above : (a,1-a) ≤ q)
    (s₁ : q.1 ≤ s.1) (s₂ : s.2 ≤ q.2) (t₁ : q.1 ≤ t.1) (t₂ : t.2 ≤ 1-a)
    {h : ℝ} (hh : 2*h^2-75*h+52=0) (h₁ : h ≤ 1) :
    ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤ polCubic h := by
  have ur : polUnit (a,1-a) := ⟨a0,by linarith,by dsimp; linarith,by dsimp; linarith⟩
  have left := polSharpYes above s₁ s₂ us
  have right := polSharpNo above t₁ t₂ ur ut
  have byh := above.2
  change 1-a ≤ q.2 at byh
  have y : (1/4 : ℚ) ≤ q.2 := by linarith
  have lo : (1/4 : ℝ) ≤ (q.2 : ℝ) := by
    have hc : ((1/4 : ℚ) : ℝ) ≤ (q.2 : ℝ) := Rat.cast_le.mpr y
    norm_num at hc
    exact hc
  have hi : (q.2 : ℝ) ≤ 1 := by exact_mod_cast uq.2.2.2
  have bound : ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤
      min (polYY q.1 q.2) (polYN a q.1 q.2) := by
    unfold polYY polYN
    exact_mod_cast (min_le_min left right)
  exact bound.trans ((polOpening a q.1 q.2 lo hi).trans (polPointwise h q.2 hh h₁ hi))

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
  | _ => decide (d.ah ≤ d.xl ∧ 1-d.al ≤ d.yl) &&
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

def polBoxBound (d : PolBox) : Prop :=
  ∀ {a : ℚ} {q s t : PolPt}, d.In a q → polUnit s → polUnit t →
    ∀ {h : ℝ}, 2*h^2-75*h+52=0 → h ≤ 1 →
    ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤ polCubic h

theorem polTipSound {d : PolBox} (mode : Nat) (u : d.Unit) (ok : polTip mode d = true) : polBoxBound d := by
  intro a q s t mem us ut h heq hle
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
  let bound := ((min (polYesYes r q s) (polYesNo r q t) : ℚ) : ℝ) ≤ polCubic h
  change bound
  have certify (low : min (polYesYes r q s) (polYesNo r q t) ≤ traceCut) : bound := by
    have co : ((min (polYesYes r q s) (polYesNo r q t) : ℚ) : ℝ) ≤ (traceCut : ℝ) :=
      Rat.cast_le.mpr low
    apply co.trans
    simpa [traceCut] using (polCut h heq hle).le
  have py {b : CellBox} (cover : traceLast true R Q b = true) (inside : b.Has s.1 s.2) : bound := by
    apply certify
    apply (min_le_left _ _).trans
    apply (polYYMono rR ⟨xh,yh⟩ ur uR uq uQ us).trans
    exact traceLastSound us inside cover
  have pn {b : CellBox} (cover : traceLast false R P b = true) (inside : b.Has t.1 t.2) : bound := by
    apply certify
    apply (min_le_right _ _).trans
    apply (polYNMono rR ⟨xl,yl⟩ ur uR uq uP ut).trans
    exact traceLastSound ut inside cover
  cases mode with
  | zero => exact py ok us
  | succ mode => cases mode with
    | zero => exact pn ok ut
    | succ mode =>
      simp only [polTip,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨ox,oy⟩,ys₁⟩,ys₂⟩,nt₁⟩,nt₂⟩ := ok
      by_cases c₁ : s.1 ≤ d.xh
      · exact py ys₁ ⟨us.1,c₁,us.2.2.1,us.2.2.2⟩
      by_cases c₂ : d.yl ≤ s.2
      · exact py ys₂ ⟨us.1,us.2.1,c₂,us.2.2.2⟩
      by_cases c₃ : t.1 ≤ d.xh
      · exact pn nt₁ ⟨ut.1,c₃,ut.2.2.1,ut.2.2.2⟩
      by_cases c₄ : 1-d.ah ≤ t.2
      · exact pn nt₂ ⟨ut.1,ut.2.1,c₄,ut.2.2.2⟩
      exact polSharpPair apos acap uq us ut ⟨ah.trans (ox.trans xl),by dsimp; linarith⟩
        (by linarith) (by linarith) (by linarith) (by linarith) heq hle

theorem polRunSound (plan : PolPlan) {d : PolBox} (u : d.Unit)
    (ok : polRun plan d = true) : polBoxBound d := by
  induction plan generalizing d with
  | tip m => exact polTipSound m u ok
  | fork l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ul,ur⟩ := polCutUnit u
    intro a q s t mem us ut h heq hle
    rcases polCutCover mem with m | m
    · exact il ul hl m us ut heq hle
    · exact ir ur hr m us ut heq hle

theorem polUpperOf (plan : PolPlan) (checked : polRun plan polInitial = true)
    {a : ℚ} {q s t : PolPt} (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (uq : polUnit q) (us : polUnit s) (ut : polUnit t)
    (h : ℝ) (heq : 2*h^2-75*h+52=0) (hle : h ≤ 1) :
    ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤ polCubic h := by
  have u : polInitial.Unit := by norm_num [polInitial,PolBox.Unit]
  exact polRunSound plan u checked ⟨a0,a1,uq.1,uq.2.1,uq.2.2.1,uq.2.2.2⟩ us ut heq hle

def polValue {α : Type*} [DecidableEq α] (sites : Finset α) (down up : α → Finset α) :
    Nat → Finset α → Finset α → Nat
  | 0, d, u => d.card+u.card
  | k+1, d, u => sites.sup fun q =>
      min (polValue sites down up k (d ∪ down q) u) (polValue sites down up k d (u ∪ up q))

theorem polValueMono {α : Type*} [DecidableEq α] (sites : Finset α) (down up : α → Finset α)
    (k : Nat) {d u d' u' : Finset α} (hd : d ⊆ d') (hu : u ⊆ u') :
    polValue sites down up k d u ≤ polValue sites down up k d' u' := by
  induction k generalizing d u d' u' with
  | zero => exact Nat.add_le_add (Finset.card_le_card hd) (Finset.card_le_card hu)
  | succ k ih =>
    unfold polValue
    apply Finset.sup_le
    intro q mem
    apply le_trans _ (Finset.le_sup (f := fun r =>
      min (polValue sites down up k (d' ∪ down r) u') (polValue sites down up k d' (u' ∪ up r))) mem)
    exact min_le_min (ih (Finset.union_subset_union_left hd) hu) (ih hd (Finset.union_subset_union_left hu))

theorem polReachableReply {α : Type*} [DecidableEq α] (sites : Finset α) (down up : α → Finset α)
    {q : α} (hq : q ∈ sites) (k : Nat) (d u : Finset α) (consistent : Disjoint d u)
    (dClosed : q ∈ d → down q ⊆ d) (uClosed : q ∈ u → up q ⊆ u) :
    (q ∉ u ∧ polValue sites down up k (d ∪ down q) u ≤ polValue sites down up (k+1) d u) ∨
    (q ∉ d ∧ polValue sites down up k d (u ∪ up q) ≤ polValue sites down up (k+1) d u) := by
  let a := polValue sites down up k (d ∪ down q) u
  let b := polValue sites down up k d (u ∪ up q)
  have bound : min a b ≤ polValue sites down up (k+1) d u :=
    Finset.le_sup (f := fun r => min (polValue sites down up k (d ∪ down r) u)
      (polValue sites down up k d (u ∪ up r))) hq
  by_cases hd : q ∈ d
  · have unchanged : d ∪ down q = d := Finset.union_eq_left.mpr (dClosed hd)
    have small : a ≤ b := by
      dsimp only [a,b]
      rw [unchanged]
      exact polValueMono sites down up k (Finset.Subset.refl _) Finset.subset_union_left
    exact Or.inl ⟨Finset.disjoint_left.mp consistent hd, by simpa only [min_eq_left small] using bound⟩
  by_cases hu : q ∈ u
  · have unchanged : u ∪ up q = u := Finset.union_eq_left.mpr (uClosed hu)
    have small : b ≤ a := by
      dsimp only [a,b]
      rw [unchanged]
      exact polValueMono sites down up k Finset.subset_union_left (Finset.Subset.refl _)
    exact Or.inr ⟨hd, by simpa only [min_eq_right small] using bound⟩
  rcases le_total a b with ha | hb
  · exact Or.inl ⟨hu, by simpa only [min_eq_left ha] using bound⟩
  · exact Or.inr ⟨hd, by simpa only [min_eq_right hb] using bound⟩

namespace Grid

theorem polMove {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ X)
    (dn un dn' un' : X → Finset X)
    (hd : ∀ q, (dn q).image e = dn' (e q)) (hu : ∀ q, (un q).image e = un' (e q))
    (k : Nat) (d u : Finset X) :
    polValue Finset.univ dn' un' k (d.image e) (u.image e) = polValue Finset.univ dn un k d u := by
  classical
  induction k generalizing d u with
  | zero => simp [polValue,Finset.card_image_of_injective _ e.injective]
  | succ k ih =>
    unfold polValue
    have children (q : X) : min (polValue Finset.univ dn' un' k (d.image e ∪ dn' (e q)) (u.image e))
        (polValue Finset.univ dn' un' k (d.image e) (u.image e ∪ un' (e q))) =
        min (polValue Finset.univ dn un k (d ∪ dn q) u) (polValue Finset.univ dn un k d (u ∪ un q)) := by
      rw [← hd,← hu,← Finset.image_union,← Finset.image_union,ih,ih]
    apply le_antisymm
    · apply Finset.sup_le
      intro v _
      obtain ⟨q,rfl⟩ := e.surjective v
      rw [children]
      exact Finset.le_sup (f := fun q => min (polValue Finset.univ dn un k (d ∪ dn q) u)
        (polValue Finset.univ dn un k d (u ∪ un q))) (Finset.mem_univ q)
    · apply Finset.sup_le
      intro q _
      rw [← children]
      exact Finset.le_sup (f := fun p => min (polValue Finset.univ dn' un' k (d.image e ∪ dn' p) (u.image e))
        (polValue Finset.univ dn' un' k (d.image e) (u.image e ∪ un' p))) (Finset.mem_univ _)

theorem swapValues {X : Type*} [DecidableEq X] (menu : Finset X) (dn un : X → Finset X)
    (k : Nat) (d u : Finset X) : polValue menu un dn k u d = polValue menu dn un k d u := by
  induction k generalizing d u with
  | zero => exact Nat.add_comm _ _
  | succ k ih =>
    unfold polValue
    congr 1
    funext q
    rw [ih,ih,min_comm]

def flipAxis {n : Nat} : Cell n ≃ Cell n := Equiv.prodComm _ _
def opposite {n : Nat} : Cell n ≃ Cell n := Fin.revPerm.prodCongr Fin.revPerm

theorem imageDomain {X : Type*} [DecidableEq X] (e : X ≃ X) (S T : Finset X)
    (rule : ∀ u, u ∈ S ↔ e u ∈ T) : S.image e = T := by
  ext x
  obtain ⟨u,rfl⟩ := e.surjective x
  constructor
  · rintro h
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    exact (rule u).mp (e.injective eq ▸ hv)
  · intro hu
    exact Finset.mem_image_of_mem _ ((rule u).mpr hu)

theorem flipDown {n : Nat} (q : Cell n) : (down q).image flipAxis = down (flipAxis q) := by
  apply imageDomain
  intro u
  simp [memDown,flipAxis,Prod.le_def,and_comm]

theorem flipUp {n : Nat} (q : Cell n) : (up q).image flipAxis = up (flipAxis q) := by
  apply imageDomain
  intro u
  simp [memUp,flipAxis,Prod.le_def,and_comm]

theorem oppositeDown {n : Nat} (q : Cell n) : (down q).image opposite = up (opposite q) := by
  apply imageDomain
  intro u
  simp [memDown,memUp,Prod.le_def,opposite]

theorem oppositeUp {n : Nat} (q : Cell n) : (up q).image opposite = down (opposite q) := by
  apply imageDomain
  intro u
  simp [memDown,memUp,Prod.le_def,opposite]

abbrev value {n : Nat} := polValue (Finset.univ : Finset (Cell n)) down up

theorem yesSwap {n k : Nat} (q : Cell n) : value k (down (q.2,q.1)) ∅ = value k (down q) ∅ := by
  have h := polMove flipAxis down up down up flipDown flipUp k (down q) ∅
  rw [Finset.image_empty,flipDown] at h
  rcases q with ⟨u,v⟩
  simpa [value,flipAxis,Prod.swap] using h

theorem noRotate {n k : Nat} (q : Cell n) : value k (down (opposite q)) ∅ = value k ∅ (up q) := by
  have h := polMove opposite up down down up oppositeUp oppositeDown k (up q) ∅
  rw [oppositeUp,Finset.image_empty] at h
  exact h.trans (swapValues Finset.univ down up k ∅ (up q))

theorem rootReduce {n k : Nat} (M : ℝ)
    (bounded : ∀ u : Fin n, 2*(u.val+1) ≤ n+1 → (value k (down (u,u.rev)) ∅ : ℝ) ≤ M)
    (nonnegative : 0≤M) : (value (k+1) (∅ : Finset (Cell n)) ∅ : ℝ) ≤ M := by
  classical
  have pos {q : Cell n} (light : q.1.val+q.2.val+2 ≤ n+1) : (value k (down q) ∅ : ℝ) ≤ M := by
    have ord (u v : Fin n) (uv : u≤v) (sum : u.val+v.val+2 ≤ n+1) : (value k (down (u,v)) ∅ : ℝ) ≤ M := by
      have uv' : u.val ≤ v.val := uv
      have vr : v ≤ u.rev := by change v.val ≤ n-(u.val+1); omega
      have inc : down (u,v) ⊆ down (u,u.rev) := fun x hx => memDown.mpr ((memDown.mp hx).trans ⟨le_rfl,vr⟩)
      apply le_trans _ (bounded u (by omega))
      exact_mod_cast polValueMono Finset.univ down up k inc (Finset.Subset.rfl (s := (∅ : Finset (Cell n))))
    rcases le_total q.1 q.2 with ord1|ord2
    · exact ord q.1 q.2 ord1 light
    · rw [← yesSwap q]; exact ord q.2 q.1 ord2 (by omega)
  let f (q : Cell n) := min (value k (down q) ∅) (value k ∅ (up q))
  have allB (q : Cell n) : (f q : ℝ) ≤ M := by
    by_cases half : q.1.val+q.2.val+2 ≤ n+1
    · exact le_trans (by exact_mod_cast min_le_left _ _) (pos half)
    · have op : (opposite q).1.val+(opposite q).2.val+2 ≤ n+1 := by
        change n-(q.1.val+1)+(n-(q.2.val+1))+2 ≤ n+1
        have a := q.1.isLt; have b := q.2.isLt; omega
      have h := pos op
      rw [noRotate] at h
      exact le_trans (by exact_mod_cast min_le_right _ _) h
  change ((Finset.univ.sup (fun q => min (value k (∅ ∪ down q) ∅) (value k ∅ (∅ ∪ up q))) : Nat) : ℝ) ≤ M
  simp only [Finset.empty_union]
  change ((Finset.univ.sup f : Nat) : ℝ) ≤ M
  by_cases nn : (Finset.univ : Finset (Cell n)).Nonempty
  · obtain ⟨u,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ nn f
    rw [eq]; exact allB u
  · rw [Finset.not_nonempty_iff_eq_empty.mp nn]
    simpa using nonnegative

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

theorem pick {n : Nat} (r : Cell n) (k : Nat) (d u : Finset (Cell n)) :
    ∃ q : Cell n, polValue Finset.univ down up (k+1) d u =
      min (polValue Finset.univ down up k (d∪down q) u)
        (polValue Finset.univ down up k d (u∪up q)) := by
  obtain ⟨q,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ (show (Finset.univ : Finset (Cell n)).Nonempty from
    ⟨r,Finset.mem_univ _⟩) (fun q => min (polValue Finset.univ down up k (d∪down q) u)
        (polValue Finset.univ down up k d (u∪up q)))
  exact ⟨q,eq⟩

theorem minScale (n : Nat) (a b : ℚ) : min (square n*a) (square n*b)=square n*min a b := by
  have pos : 0 ≤ square n := by unfold square; positivity
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h pos)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h pos)]

theorem finiteTwoArea {n : Nat} (r : Cell n) :
    ∃ q s t : Cell n, (polValue Finset.univ down up 2 (down r) ∅ : ℚ) =
      square n * min (polYesYes (coords r) (coords q) (coords s))
                     (polYesNo (coords r) (coords q) (coords t)) := by
  obtain ⟨q,qe⟩ := pick r 1 (down r) ∅
  obtain ⟨s,se⟩ := pick r 0 (down r∪down q) ∅
  obtain ⟨t,te⟩ := pick r 0 (down r) (up q)
  refine ⟨q,s,t,?_⟩
  rw [qe,Finset.empty_union,se,te]
  simp only [polValue,Finset.card_empty,Nat.add_zero,Finset.empty_union,Nat.cast_min,Nat.cast_add,
    tripleD,pairD,pairU,rectD,rectU,←mul_add,minScale,polYesYes,polYesNo]

theorem unitRev {n : Nat} (t : Fin n) : unitPos t.rev=1-unitPos t := by
  have h : (t.rev.val : ℚ)+(t.val : ℚ)+1=n := by
    exact_mod_cast (show t.rev.val+t.val+1=n by change n-(t.val+1)+t.val+1=n; have := t.isLt; omega)
  change (((n-(t.val+1) : Nat) : ℚ)+(t.val:ℚ)+1) = n at h
  dsimp [unitPos]; field_simp; linarith

theorem finiteCanonical {n : Nat} (t : Fin n) (half : 2*(t.val+1)≤n+1) (c : ℝ)
    (bound : ∀ a : ℚ, 0≤a → a≤1/2 → ∀ q s v : PolPt, polUnit q → polUnit s → polUnit v →
      ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q v) : ℚ) : ℝ) ≤ c) :
    (polValue Finset.univ down up 2 (down (t,t.rev)) ∅ : ℝ) ≤ c*(n+1 : ℝ)^2 := by
  obtain ⟨q,s,v,eq⟩ := finiteTwoArea (t,t.rev)
  have unit (q : Cell n) : polUnit (coords q) := ⟨(unitPosBounds q.1).1,(unitPosBounds q.1).2,
    (unitPosBounds q.2).1,(unitPosBounds q.2).2⟩
  have ah : unitPos t≤1/2 := by
    unfold unitPos; apply (div_le_iff₀ (by positivity)).mpr
    have v : 2*((t.val:ℚ)+1)≤(n:ℚ)+1 := by exact_mod_cast half
    linarith
  have an := bound (unitPos t) (unitPosBounds t).1 ah (coords q) (coords s) (coords v) (unit q) (unit s) (unit v)
  have rc : coords (t,t.rev)=(unitPos t,1-unitPos t) := by unfold coords; rw [unitRev]
  rw [rc] at eq
  have scaled := congrArg (fun x : ℚ => (x:ℝ)) eq
  simp only [Rat.cast_natCast,Rat.cast_mul,square,Rat.cast_pow,Rat.cast_add,Rat.cast_one] at scaled
  rw [scaled,mul_comm]
  exact mul_le_mul_of_nonneg_right an (sq_nonneg _)

end Grid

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
abbrev History := Fin 3 → Fin 3

def probes (P : Probe) (y : History) : List Point :=
  List.ofFn fun i : Fin 3 => P ((List.ofFn y).take i.val)
def path (P : Probe) (f : Shade) (y : History) : Prop := ∀ i : Fin 3,
  let u := P ((List.ofFn y).take i.val)
  y i = f u.1 u.2
def spent (b : Nat) (f : Shade) : Nat :=
  (if f (side b) (side b)=base b (side b) (side b) then 0 else 1) +
  (if f (side b+b) (side b+b)=full b (side b+b) (side b+b) then 0 else 1)
def legal (b t z : Nat) (B : Bank) (f : Shade) (y : History) (ans : List (Option (Fin 3))) :=
  let word := (B (List.ofFn y)).map fun u => f u.1 u.2
  ans.length=word.length ∧ (ans.filter (fun v => decide (v=none))).length≤z ∧
    spent b f + ((ans.zip word).filter (fun v => decide (v.1≠none ∧ v.1≠some v.2))).length≤t

def profileOK (b : Nat) (P : Probe) (B : Bank) := ∀ y : History,
  (probes P y).Nodup ∧ (∀ u ∈ probes P y, u ∈ toJunction b) ∧ ∀ u ∈ B (List.ofFn y), u ∈ toJunction b

def canRead (b t z q : Nat) (allowed : Shade → Prop) := ∃ (P : Probe) (B : Bank),
  profileOK b P B ∧
  (∀ f : Shade, allowed f → ∀ y, path P f y → 3+(B (List.ofFn y)).length≤q) ∧
  ∀ (f g : Shade) (y : History) (ans : List (Option (Fin 3))), allowed f → allowed g →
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

theorem same_path {b : Nat} {P : Probe} {B : Bank} (ok : profileOK b P B)
    {f g : Shade} (eq : agree (toView b) f g) {y : History} :
    path P f y → path P g y := by
  intro v i
  let u := P ((List.ofFn y).take i.val)
  have mem : u ∈ probes P y := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact (v i).trans (eq u (junction_sub ((ok y).2.1 u mem)))

theorem same_legal {b t z : Nat} {P : Probe} {B : Bank} (ok : profileOK b P B)
    {f g : Shade} (eq : agree (toView b) f g) {y : History} {ans : List (Option (Fin 3))} :
    legal b t z B f y ans → legal b t z B g y ans := by
  have words : (B (List.ofFn y)).map (fun u => f u.1 u.2) =
      (B (List.ofFn y)).map (fun u => g u.1 u.2) :=
    List.map_congr_left fun u hu => eq u (junction_sub ((ok y).2.2 u hu))
  unfold legal; rw [same_spent eq,words]; exact id

theorem canRead_map {b t z q : Nat} {C D : Shade → Prop}
    (lift : ∀ f, C f → ∃ g, D g ∧ agree (toView b) f g) :
    canRead b t z q D → canRead b t z q C := by
  rintro ⟨P,B,ok,bound,sep⟩
  refine ⟨P,B,ok,?_,?_⟩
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

theorem physical_game_iff (b t z q : Nat) :
    canRead b t z q (fits b) ↔ canRead b t z q (idealsDrawn b) := by
  constructor
  · apply canRead_map
    rintro f ⟨I,low,rfl⟩
    exact ⟨_,fits_draw _,fun _ _ => rfl⟩
  · apply canRead_map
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
def tableBound (b : Nat) := ∀ t z : Nat, 2≤t →
  let n := b+1
  let r := 2*t+z-3
  let w : ℝ := (75 - Real.sqrt 5209)/4
  let c : ℝ := -1/12+13*w/8-75*w^2/64+w^3/48
  ∃ Q : Nat, (∀ q : Nat, canRead b t z q (idealsDrawn b) ↔ Q≤q) ∧
    3+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2) ≤ (Q : ℝ) ∧
    (Q : ℝ) ≤ 4+(1-c)*(r : ℝ)*(n : ℝ)^2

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
         let r := 2*t+z-3
         let w : ℝ := (75 - Real.sqrt 5209)/4
         let c : ℝ := -1/12+13*w/8-75*w^2/64+w^3/48
         ∃ Q : Nat, (∀ q : Nat, works q ↔ Q ≤ q) ∧
           3+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2) ≤ (Q : ℝ) ∧
           (Q : ℝ) ≤ 4+(1-c)*(r : ℝ)*(n : ℝ)^2)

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

theorem physical_of_table {b : Nat} (hb : 0<b) (table : tableBound b) :
    physicalBlock b := by
  classical
  unfold physicalBlock
  dsimp only
  have vnorm := srcVeq b; unfold srcView at vnorm
  have jnorm := srcJeq b; unfold srcJ at jnorm
  have dnorm := dEq b; unfold srcDiff at dnorm
  simp only [vnorm,jnorm,dnorm]
  refine ⟨base b,full b,?_,?_,?_,?_,?_,?_⟩
  · change (∀ v ∈ toView b, _) 
    exact ok_on_view.mpr (good_draw (vacant b))
  · intro v hv family
    exact base_affine (memView.mp hv) family
  · constructor
    · exact ok_on_view.mpr (good_draw (loaded b))
    · exact fixed_fin.mpr (draw_fixed (loaded b))
  · intro v hv
    exact loaded_diff (memJunction.mp hv)
  · intro f hf
    have f1 := ok_on_view.mp hf.1
    have f2 := fixed_fin.mp hf.2
    funext a
    have e := congrArg (fun d : Int => d/6) (coils_fixed hb f1 f2 a)
    convert e using 1 <;> dsimp only [coil,step,side] <;> congr!
  · intro t z ht
    obtain ⟨Q,ex,lower,upper⟩ := table t z ht
    refine ⟨Q,?_,lower,upper⟩
    intro q
    have core := (physical_game_iff b t z q).trans (ex q)
    convert core using 1
    simp only [canRead,fits,legal,path,probes,profileOK,spent,← ok_on_view,← fixed_fin,side,agree]
    congr!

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
    simp [drawn,Leaf.encode,bAt,fAt,full,draw,m,sel,v]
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

def trace3 {X : Type*} (P : List (Fin 3) → X) (y : History) (i : Fin 3) :=
  P ((List.ofFn y).take i.val)
def siteGame (b t z q : Nat) := ∃ (P : List (Fin 3) → Site b) (B : History → List (Site b)),
  (∀ y, (List.ofFn (trace3 P y)).Nodup) ∧
  (∀ I : Finset (Site b), Leaf.ideal I → ∀ y : History,
    (∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) → 3+(B y).length≤q) ∧
  ∀ I J : Finset (Site b), Leaf.ideal I → Leaf.ideal J → ∀ y : History,
    (∀ i, y i = Leaf.encode bAt fAt I (trace3 P y i)) →
    (∀ i, y i = Leaf.encode bAt fAt J (trace3 P y i)) → ∀ ans,
    terminalLegal t z (Leaf.penalty (small b) (large b) I) (B y) (Leaf.encode bAt fAt I) ans →
    terminalLegal t z (Leaf.penalty (small b) (large b) J) (B y) (Leaf.encode bAt fAt J) ans → I=J

def listHist {α : Type*} [Inhabited α] (ys : List α) (i : Fin 3) := ys.getD i.val default
theorem listHist_ofFn {α : Type*} [Inhabited α] (y : Fin 3 → α) : listHist (List.ofFn y) = y := by
  funext i; fin_cases i <;> rfl

theorem legal_map {b t z : Nat} {I : Finset (Site b)} {h : Leaf.ideal I} {B : Bank} {y : History}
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

theorem physical_site (b t z q : Nat) : canRead b t z q (idealsDrawn b) ↔ siteGame b t z q := by
  constructor
  · rintro ⟨P,B,ok,bd,sp⟩
    let S (l : List (Fin 3)) := pointSite b (P l)
    let T (y : History) := (B (List.ofFn y)).map (pointSite b)
    have pEq (y : History) (i : Fin 3) : siteAt (trace3 S y i) = P ((List.ofFn y).take i.val) :=
      pointRight ((ok y).2.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have seqEq (y : History) : (List.ofFn (trace3 S y)).map siteAt=probes P y := by
      rw [List.map_ofFn]; apply congrArg List.ofFn; funext i; exact pEq y i
    have bank (y : History) : B (List.ofFn y) = (T y).map siteAt := by
      dsimp [T]; rw [List.map_map]
      calc
        _ = (B (List.ofFn y)).map id := (List.map_id _).symm
        _ = _ := List.map_congr_left fun v hv => (pointRight ((ok y).2.2 v hv)).symm
    have paths (I : Finset (Site b)) (h : Leaf.ideal I) (y : History)
        (v : ∀ i, y i = Leaf.encode bAt fAt I (trace3 S y i)) : path P (drawn I h) y := by
      intro i; dsimp; rw [←pEq,draw_read]; exact v i
    refine ⟨S,T,?_,?_,?_⟩
    · intro y; exact (List.Nodup.of_map siteAt) ((seqEq y) ▸ (ok y).1)
    · intro I h y v
      have k := bd _ ⟨I,fun _ _ => @h _ _,rfl⟩ y (paths I h y v)
      simpa [T] using k
    · intro I J h l y vi vj ans ki kj
      apply drawn_agree.mp
      exact sp _ _ y ans ⟨I,fun _ _ => @h _ _,rfl⟩ ⟨J,fun _ _ => @l _ _,rfl⟩
        (paths I h y vi) (paths J l y vj) ((legal_map (bank y) ans).mpr ki) ((legal_map (bank y) ans).mpr kj)
  · rintro ⟨S,T,ok,bd,sp⟩
    let P (l : List (Fin 3)) := siteAt (S l)
    let B (l : List (Fin 3)) := (T (listHist l)).map siteAt
    have bank (y : History) : B (List.ofFn y)=(T y).map siteAt := by simp only [B,listHist_ofFn]
    have seqEq (y : History) : probes P y=(List.ofFn (trace3 S y)).map siteAt := by rw [List.map_ofFn]; rfl
    have paths (I : Finset (Site b)) (h : Leaf.ideal I) (y : History)
        (p : path P (drawn I h) y) : ∀ i, y i = Leaf.encode bAt fAt I (trace3 S y i) := by
      intro i; rw [←draw_read I h]; exact p i
    refine ⟨P,B,?_,?_,?_⟩
    · intro y
      rw [seqEq,bank]
      refine ⟨(ok y).map (at_inj b),?_,?_⟩
      all_goals intro u huv; obtain ⟨v,_,rfl⟩ := List.mem_map.mp huv; exact memJunction.mpr (siteAt_mem v)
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

def whole {A C : Type*} (next : List C → A → C) (y : Fin 3 → A) (i : Fin 3) : C :=
  next (recode next ((List.ofFn y).take i.val)) (y i)

theorem take_recode {A C : Type*} (next : List C → A → C) (y : Fin 3 → A) (i : Fin 3) :
    (List.ofFn (whole next y)).take i.val = recode next ((List.ofFn y).take i.val) := by
  fin_cases i <;> rfl

theorem site_recover (b t z q : Nat) : siteGame b t z q ↔
    Leaf.recover (small b) (large b) bAt fAt t z q := by
  constructor
  · rintro ⟨P,B,ok,bd,sp⟩
    let next (xs : List (Fin 3)) (v : Bool) := if v then fAt (P xs) else bAt (P xs)
    let S (xs : List Bool) := P (recode next xs)
    let T (y : Fin 3 → Bool) := B (whole next y)
    have qe (y : Fin 3 → Bool) (i : Fin 3) : trace3 P (whole next y) i=Leaf.query S y i := by
      unfold trace3 Leaf.query S; rw [take_recode]
    have pe (I : Finset (Site b)) (y : Fin 3 → Bool) (tr : Leaf.sameTrace (Leaf.yesSites S y) (Leaf.noSites S y) I) :
        ∀ i, whole next y i=Leaf.encode bAt fAt I (trace3 P (whole next y) i) := by
      have hr := (Leaf.siteTrace S y I).mp tr
      intro i
      rw [qe,whole,hr i]
      change (if decide (Leaf.query S y i ∈ I) then fAt (Leaf.query S y i) else bAt (Leaf.query S y i)) = _
      by_cases m : Leaf.query S y i∈I <;> simp [m,Leaf.encode]
    refine ⟨S,T,?_,?_,?_⟩
    · intro y
      have vs : trace3 P (whole next y)=Leaf.query S y := funext (qe y)
      rw [←vs]; exact ok _
    · intro I h y tr; exact bd I h (whole next y) (pe I y tr)
    · intro I J hI hJ y tI tJ ans aI aJ
      exact sp I J hI hJ (whole next y) (pe I y tI) (pe J y tJ) ans aI aJ
  · rintro ⟨S,T,ok,bd,sp⟩
    let next (xs : List Bool) (v : Fin 3) := decide (v=fAt (S xs))
    let P (xs : List (Fin 3)) := S (recode next xs)
    let B (y : History) := T (whole next y)
    have qe (y : History) (i : Fin 3) : Leaf.query S (whole next y) i=trace3 P y i := by
      unfold trace3 Leaf.query P; rw [take_recode]
    have pe (I : Finset (Site b)) (y : History) (v : ∀ i, y i=Leaf.encode bAt fAt I (trace3 P y i)) :
        Leaf.sameTrace (Leaf.yesSites S (whole next y)) (Leaf.noSites S (whole next y)) I := by
      apply (Leaf.siteTrace _ _ _).mpr
      intro i
      rw [qe,whole,v i]
      change decide (Leaf.encode bAt fAt I (trace3 P y i)=fAt (trace3 P y i)) = _
      by_cases m : trace3 P y i∈I <;> simp [m,Leaf.encode,sepAt]
    refine ⟨P,B,?_,?_,?_⟩
    · intro y
      have vs : Leaf.query S (whole next y)=trace3 P y := funext (qe y)
      rw [←vs]; exact ok _
    · intro I h y tr; exact bd I h (whole next y) (pe I y tr)
    · intro I J hI hJ y tI tJ ans aI aJ
      exact sp I J hI hJ (whole next y) (pe I y tI) (pe J y tJ) ans aI aJ

theorem mesh_recover (b t z q : Nat) : canRead b t z q (idealsDrawn b) ↔
    Leaf.recover (small b) (large b) bAt fAt t z q :=
  (physical_site b t z q).trans (site_recover b t z q)

end Mesh

namespace Grid

def addDown {n : Nat} (d : Finset (Cell n)) (q : Cell n) (b : Bool) :=
  if b then d ∪ down q else d
def addUp {n : Nat} (u : Finset (Cell n)) (q : Cell n) (b : Bool) :=
  if b then u else u ∪ up q
def fixedPair {n : Nat} (d u : Finset (Cell n)) :=
  Leaf.ideal d ∧ (∀ ⦃x y⦄, x≤y → x∈u → y∈u) ∧ Disjoint d u

theorem finiteReply {n : Nat} (q : Cell n) (k : Nat) (d u : Finset (Cell n)) (good : fixedPair d u) :
    ∃ a : Bool, fixedPair (addDown d q a) (addUp u q a) ∧
      polValue Finset.univ down up k (addDown d q a) (addUp u q a) ≤
        polValue Finset.univ down up (k+1) d u := by
  obtain ⟨low,high,dis⟩ := good
  have l : q∈d → down q ⊆ d := fun h _ m => low (memDown.mp m) h
  have r : q∈u → up q ⊆ u := fun h _ m => high (memUp.mp m) h
  rcases polReachableReply Finset.univ down up (Finset.mem_univ q) k d u dis l r with ⟨ha,bound⟩|⟨ha,bound⟩
  · refine ⟨true,⟨?_,high,?_⟩,bound⟩
    · intro x y xy mem
      change x∈d∪down q
      rcases Finset.mem_union.mp mem with old|new
      · exact Finset.mem_union_left _ (low xy old)
      · exact Finset.mem_union_right _ (memDown.mpr (xy.trans (memDown.mp new)))
    · apply Finset.disjoint_left.mpr
      intro v vd vu
      rcases Finset.mem_union.mp vd with e|e
      · exact Finset.disjoint_left.mp dis e vu
      · exact ha (high (memDown.mp e) vu)
  · refine ⟨false,⟨low,?_,?_⟩,bound⟩
    · intro x y xy mem
      change y∈u∪up q
      rcases Finset.mem_union.mp mem with old|new
      · exact Finset.mem_union_left _ (high xy old)
      · exact Finset.mem_union_right _ (memUp.mpr ((memUp.mp new).trans xy))
    · apply Finset.disjoint_left.mpr
      intro v vd vu
      rcases Finset.mem_union.mp vu with e|e
      · exact Finset.disjoint_left.mp dis vd e
      · exact ha (low (memUp.mp e) vd)

theorem memYesClose {n : Nat} (site : List Bool → Cell n) (y : Fin 3 → Bool) (p : Cell n) :
    p∈Leaf.lower (Leaf.yesSites site y) ↔ ∃ i, y i=true ∧ p≤Leaf.query site y i := by
  classical
  simp only [Leaf.lower,Finset.mem_filter,Finset.mem_univ,true_and,Leaf.yesSites,Finset.mem_image]
  constructor
  · rintro ⟨z,⟨i,m,rfl⟩,h⟩; exact ⟨i,m,h⟩
  · rintro ⟨i,h,m⟩; exact ⟨_,⟨i,h,rfl⟩,m⟩

theorem memNoClose {n : Nat} (site : List Bool → Cell n) (y : Fin 3 → Bool) (p : Cell n) :
    p∈Leaf.upper (Leaf.noSites site y) ↔ ¬∃ i, y i=false ∧ Leaf.query site y i≤p := by
  classical
  unfold Leaf.upper
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  apply not_congr
  constructor
  · rintro ⟨z,hm,h⟩
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨i,(Finset.mem_filter.mp m).2,h⟩
  · rintro ⟨i,h,m⟩
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),m⟩

theorem ex3 (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i,h⟩; fin_cases i <;> tauto
  · rintro (h|h|h); exact ⟨0,h⟩; exact ⟨1,h⟩; exact ⟨2,h⟩

theorem leaf3 (n : Nat) (site : List Bool → Cell n) :
    ∃ y : Fin 3 → Bool, Leaf.compatible site y ∧
      n*n-(Leaf.uncertain site y).card ≤ polValue (Finset.univ : Finset (Cell n)) down up 3 ∅ ∅ := by
  classical
  let q₀ := site []
  have empty : fixedPair (∅ : Finset (Cell n)) ∅ := by
    refine ⟨?_,?_,by simp⟩
    · intro x y _ h; simpa using h
    · intro x y _ h; simpa using h
  obtain ⟨a,va,ba⟩ := finiteReply q₀ 2 ∅ ∅ empty
  let q₁ := site [a]
  obtain ⟨b,vb,bb⟩ := finiteReply q₁ 1 _ _ va
  let q₂ := site [a,b]
  obtain ⟨c,vc,bc⟩ := finiteReply q₂ 0 _ _ vb
  let ys : Fin 3 → Bool := ![a,b,c]
  let d := addDown (addDown (addDown ∅ q₀ a) q₁ b) q₂ c
  let u := addUp (addUp (addUp ∅ q₀ a) q₁ b) q₂ c
  have dis : Disjoint d u := vc.2.2
  have bound : d.card+u.card ≤ polValue (Finset.univ : Finset (Cell n)) down up 3 ∅ ∅ := bc.trans (bb.trans ba)
  have q0 : Leaf.query site ys 0=q₀ := rfl
  have q1 : Leaf.query site ys 1=q₁ := rfl
  have q2 : Leaf.query site ys 2=q₂ := rfl
  have vl : Leaf.lower (Leaf.yesSites site ys)=d := by
    ext p; rw [memYesClose,ex3,q0,q1,q2]
    change ((a=true ∧ _) ∨ (b=true ∧ _) ∨ (c=true ∧ _)) ↔ _
    dsimp only [d]
    cases a <;> cases b <;> cases c <;> simp [addDown,memDown] <;> tauto
  have vu : Leaf.upper (Leaf.noSites site ys)=uᶜ := by
    ext p; rw [memNoClose,ex3,q0,q1,q2]
    change (¬ ((a=false ∧ _) ∨ (b=false ∧ _) ∨ (c=false ∧ _))) ↔ _
    dsimp only [u]
    cases a <;> cases b <;> cases c <;> simp [addUp,memUp] <;> tauto
  have inc : d ⊆ uᶜ := fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis hx)
  refine ⟨ys,by change Leaf.lower _ ⊆ Leaf.upper _; rw [vl,vu]; exact inc,?_⟩
  unfold Leaf.uncertain
  rw [vl,vu,Finset.card_sdiff_of_subset inc,Finset.card_compl]
  simp only [Fintype.card_prod,Fintype.card_fin]
  omega

end Grid

noncomputable def anaHeight : ℝ := (75 - Real.sqrt 5209)/4
noncomputable def anaF (y : ℝ) := 4/3-7*y/6+y^2/48
theorem anaHeightBounds : 0 < anaHeight ∧ anaHeight < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
  have hn := Real.sqrt_nonneg (5209:ℝ)
  unfold anaHeight
  constructor <;> nlinarith

theorem anaHeightEq : 2*anaHeight^2-75*anaHeight+52=0 := by
  unfold anaHeight
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)]

noncomputable def anaC (y : ℝ) := -1/12+13*y/8-75*y^2/64+y^3/48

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

theorem tables_of_bounds
    (universal : ∀ n : ℕ, 0 < n → (polValue (Finset.univ : Finset (Grid.Cell n)) Grid.down Grid.up 3 ∅ ∅ : ℝ) ≤ anaC anaHeight*((n:ℝ)+1)^2)
    (policy : ∀ n : ℕ, 2 ≤ n → ∃ site : List Bool → Grid.Cell n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧ ((Leaf.uncertain site y).card:ℝ) ≤ (1-anaC anaHeight)*(n:ℝ)^2)
    {b : Nat} (hb : 0<b) : Mesh.tableBound b := by
  classical
  let n := b+1
  obtain ⟨site,hsite⟩ := policy n (by dsimp [n]; omega)
  intro t z ht
  let r := 2*t+z-3
  let W := (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2
  let V := (1-anaC anaHeight)*(n:ℝ)^2
  let R (q : ℕ) := Leaf.recover (Mesh.small b) (Mesh.large b) Mesh.bAt Mesh.fAt t z q
  change ∃ Q : ℕ, (∀ q, Mesh.canRead b t z q (Mesh.idealsDrawn b) ↔ Q≤q) ∧
     3+(r:ℝ)*W ≤ (Q:ℝ) ∧ (Q:ℝ) ≤ 4+(1-anaC anaHeight)*(r:ℝ)*(n:ℝ)^2
  have monotone {q q' : ℕ} (hq : R q) (le : q≤q') : R q' := Leaf.recover_mono hq le
  have upper (y : Fin 3 → Bool) : ((Leaf.uncertain site y).card:ℝ) ≤ V := (hsite y).2
  let U := 4+(r:ℝ)*V
  have upperCost (y : Fin 3 → Bool) : ((4+r*(Leaf.uncertain site y).card:ℕ):ℝ) ≤ U := by
    push_cast
    dsimp only [U]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (upper y) (Nat.cast_nonneg r)) _
  have U0 : 0 ≤ U := (Nat.cast_nonneg _).trans (upperCost (fun _ => false))
  have feasible : R ⌊U⌋₊ := by
    apply Leaf.recoverUpper (Mesh.small b) (Mesh.large b) Mesh.smallest Mesh.largest
      Mesh.bAt Mesh.fAt Mesh.sepAt t z _ ht site (fun y => (hsite y).1)
    intro y _
    exact (Nat.le_floor_iff U0).mpr (upperCost y)
  have ex : ∃ q, R q := ⟨_,feasible⟩
  let Q := Nat.find ex
  have ok : R Q := Nat.find_spec ex
  refine ⟨Q,?_,?_,?_⟩
  · intro q
    rw [Mesh.mesh_recover]
    exact ⟨Nat.find_min' ex, fun le => monotone ok le⟩
  · obtain ⟨s,_,cost⟩ := Leaf.recoverLower (Mesh.small b) (Mesh.large b) Mesh.bAt Mesh.fAt t z Q ht ok
    obtain ⟨y,same,ineq⟩ := Grid.leaf3 n s
    have free : (Leaf.uncertain s y).card ≤ n*n := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (Leaf.uncertain s y)
    have a : (n:ℝ)*(n:ℝ)-((Leaf.uncertain s y).card:ℝ) ≤
        (polValue (Finset.univ : Finset (Grid.Cell n)) Grid.down Grid.up 3 ∅ ∅ : ℝ) := by
      have a : ((n*n-(Leaf.uncertain s y).card:ℕ):ℝ) ≤
        (polValue (Finset.univ : Finset (Grid.Cell n)) Grid.down Grid.up 3 ∅ ∅ : ℝ) := by exact_mod_cast ineq
      simpa only [Nat.cast_sub free,Nat.cast_mul] using a
    have low : W ≤ ((Leaf.uncertain s y).card:ℝ) := by
      dsimp only [W]
      nlinarith only [a,universal n (by dsimp [n]; omega)]
    have price : 3+(r:ℝ)*((Leaf.uncertain s y).card:ℝ) ≤ (Q:ℝ) := by
      exact_mod_cast (cost y same)
    exact (add_le_add_right (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg r)) _).trans price
  · have bound := (show (Q:ℝ) ≤ (⌊U⌋₊:ℝ) by exact_mod_cast Nat.find_min' ex feasible).trans (Nat.floor_le U0)
    dsimp only [U,V] at bound
    linarith only [bound]

structure ExLayout (S : ℕ) where
  A : ℤ
  X : ℤ
  Y : ℤ
  U : ℤ
  V : ℤ
  M : ℤ
  L : ℤ
  horiz : 0 < A ∧ A < X ∧ X < U ∧ U < S ∧ X < M ∧ M < S
  vert : 0 < L ∧ L < (S:ℤ)-A ∧ 0 < V ∧ V < (S:ℤ)-A ∧ (S:ℤ)-A < Y ∧ Y < S

def exCounts {S : ℕ} (p : ExLayout S) (K : ℝ) : Prop :=
  K ≤ (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧
  K ≤ (p.X:ℝ)*p.Y+((S:ℝ)-p.U)*(S-p.V) ∧
  K ≤ (p.A:ℝ)*(S-p.A)+((S:ℝ)-p.X)*(S-p.Y)+((p.M:ℝ)-p.A)*p.L ∧
  K ≤ (p.A:ℝ)*(S-p.A)+((S:ℝ)-p.X)*(S-p.Y)+((S:ℝ)-p.M)*(p.Y-p.L)
def exR {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) := anaPoint hn p.A ((n:ℤ)+1-p.A)
def exQ {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) := anaPoint hn p.X p.Y
def exU {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) := anaPoint hn p.U p.V
def exM {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) := anaPoint hn p.M p.L

private theorem exPositive {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) {K : ℝ} (hc : exCounts p K)
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : exR hn p ∈ yes)
    (hq : exQ hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then exU hn p else exM hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℝ) ≤ (n:ℝ)^2-K := by
  have hh := p.horiz
  have hv := p.vert
  push_cast at hh hv
  let r := exR hn p
  let q := exQ hn p
  let u := exU hn p
  let m := exM hn p
  have a (v : ℤ) (lo : 0 < v) (hi : v < (n:ℤ)+1) := anaAxisVal hn lo hi
  have r1 : ((r.1.val:ℤ)+1)=p.A := a p.A (by omega) (by omega)
  have r2 : ((r.2.val:ℤ)+1)=(n:ℤ)+1-p.A := a _ (by omega) (by omega)
  have q1 : ((q.1.val:ℤ)+1)=p.X := a _ (by omega) (by omega)
  have q2 : ((q.2.val:ℤ)+1)=p.Y := a _ (by omega) (by omega)
  have u1 : ((u.1.val:ℤ)+1)=p.U := a _ (by omega) (by omega)
  have u2 : ((u.2.val:ℤ)+1)=p.V := a _ (by omega) (by omega)
  have m1 : ((m.1.val:ℤ)+1)=p.M := a _ (by omega) (by omega)
  have m2 : ((m.2.val:ℤ)+1)=p.L := a _ (by omega) (by omega)
  dsimp only [exCounts] at hc
  push_cast at hc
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
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNno yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(n-m.1.val)*(q.2.val-m.2.val):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av4,av5,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.2.2.2]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNyes yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(m.1.val-r.1.val)*(m.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av6,av7,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.2.2.1]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYno yes no (q:=q) (z:=u) hq hz (by omega)
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(n-u.1.val)*(n-u.2.val):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av10,av11,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.2.1]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYyes yes no (q:=q) (z:=u) hq hz
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(u.1.val-q.1.val)*(u.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av12,av13,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.1]
private theorem exSiteFacts {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) :
    anaDual (exR hn p)=exR hn p ∧ exR hn p≠exQ hn p ∧
    exR hn p≠exU hn p ∧ exQ hn p≠exU hn p ∧
    exR hn p≠exM hn p ∧ exQ hn p≠exM hn p := by
  let r := exR hn p
  let q := exQ hn p
  let u := exU hn p
  let m := exM hn p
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

def exSite {n : ℕ} (hn : 0 < n) (p : ExLayout (n+1)) : List Bool → AnaGrid n
  | [] => exR hn p
  | [true] => exQ hn p
  | [false] => anaDual (exQ hn p)
  | true :: q :: _ => if q then exU hn p else exM hn p
  | false :: q :: _ => anaDual (if !q then exU hn p else exM hn p)

theorem exPolicySites {n : ℕ} (hn : 2 ≤ n) (p : ExLayout (n+1)) {K : ℝ} (hc : exCounts p K) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2-K := by
  have pos : 0 < n := by omega
  let site := exSite pos p
  refine ⟨site,?_⟩
  intro y
  let yes := Leaf.yesSites site y
  let no := Leaf.noSites site y
  let r := exR pos p
  let q := exQ pos p
  let u := exU pos p
  let m := exM pos p
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := exSiteFacts pos p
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
  have first : Leaf.query site y 0=r := by simp [Leaf.query,bits,site,exSite,r]
  have second : Leaf.query site y 1=(if y 0 then q else anaDual q) := by
    cases h : y 0 <;> simp [Leaf.query,bits,site,exSite,q,h]
  have third : Leaf.query site y 2=(if y 0 then (if y 1 then u else m)
      else anaDual (if !y 1 then u else m)) := by
    cases h : y 0 <;> cases k : y 1 <;> simp [Leaf.query,bits,site,exSite,u,m,h,k]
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
  change ((anaFree yes no).card:ℝ) ≤ _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2
    exact exPositive pos p hc yes no (y 1) (y 2) a0 a1 a2
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2
    rw [← anaDualCard yes no]
    apply exPositive pos p hc (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2

noncomputable def optA (s : ℝ) := s*(1/2-anaHeight/8)
noncomputable def optX (s : ℝ) := s*anaF anaHeight
noncomputable def optY (s : ℝ) := s*anaHeight
noncomputable def optU (s : ℝ) := s*((1+anaF anaHeight)/2)
noncomputable def optV (s : ℝ) := s/2
noncomputable def optM (s : ℝ) := (s+optA s)/2
noncomputable def optL (s : ℝ) := optY s/2

theorem exIdealCounts (s : ℝ) :
    anaC anaHeight*s^2=optX s*optY s+(optU s-optX s)*optV s ∧
    anaC anaHeight*s^2=optX s*optY s+(s-optU s)*(s-optV s) ∧
    anaC anaHeight*s^2=optA s*(s-optA s)+(s-optX s)*(s-optY s)+(optM s-optA s)*optL s ∧
    anaC anaHeight*s^2=optA s*(s-optA s)+(s-optX s)*(s-optY s)+(s-optM s)*(optY s-optL s) := by
  dsimp [optA,optX,optY,optU,optV,optM,optL,anaF,anaC]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem exCoordinateBounds (s : ℝ) (hs : 0 ≤ s) :
    (40/100*s ≤ optA s ∧ optA s ≤ 42/100*s) ∧
    (51/100*s ≤ optX s ∧ optX s ≤ 53/100*s) ∧
    (70/100*s ≤ optY s ∧ optY s ≤ 71/100*s) ∧
    (75/100*s ≤ optU s ∧ optU s ≤ 77/100*s) ∧
    (50/100*s ≤ optV s ∧ optV s ≤ 50/100*s) ∧
    (70/100*s ≤ optM s ∧ optM s ≤ 71/100*s) ∧
    (35/100*s ≤ optL s ∧ optL s ≤ 36/100*s) := by
  have hh : 7/10 < anaHeight ∧ anaHeight < 71/100 := by
    unfold anaHeight
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
    have := Real.sqrt_nonneg (5209:ℝ)
    constructor <;> nlinarith
  have xx : anaF anaHeight = (76-37*anaHeight)/96 := by
    unfold anaF
    linear_combination anaHeightEq/96
  have h0 := mul_le_mul_of_nonneg_left hh.1.le hs
  have h1 := mul_le_mul_of_nonneg_left hh.2.le hs
  dsimp [optA,optX,optY,optU,optV,optM,optL]
  rw [xx]
  repeat' apply And.intro
  all_goals linarith only [h0,h1,hs]

private theorem exPair {x y u v X Y U V : ℝ}
    (hx : x ≤ X) (hy : y ≤ Y) (hu : u ≤ U) (hv : v ≤ V)
    (x0 : 0 ≤ x) (ordered : x ≤ u) (tall : V ≤ Y) (v0 : 0 ≤ V) :
    x*y+(u-x)*v ≤ X*Y+(U-X)*V := by
  nlinarith only [mul_nonneg x0 (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr ordered) (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr tall),
    mul_nonneg (sub_nonneg.mpr hu) v0]
theorem exRoundCounts {n : ℕ} (p : ExLayout (n+1))
    (hA : optA n ≤ (p.A:ℝ) ∧ (p.A:ℝ) ≤ optA n+1)
    (hX : optX n ≤ (p.X:ℝ) ∧ (p.X:ℝ) ≤ optX n+1)
    (hY : optY n ≤ (p.Y:ℝ) ∧ (p.Y:ℝ) ≤ optY n+1)
    (hU : optU n ≤ (p.U:ℝ) ∧ (p.U:ℝ) ≤ optU n+1)
    (hV : optV n ≤ (p.V:ℝ) ∧ (p.V:ℝ) ≤ optV n+1)
    (hM : optM n ≤ (p.M:ℝ) ∧ (p.M:ℝ) ≤ optM n+1)
    (hL : optL n ≤ (p.L:ℝ) ∧ (p.L:ℝ) ≤ optL n+1)
    : exCounts p (anaC anaHeight*(n:ℝ)^2) := by
  obtain ⟨a,x,y,u,v,m,l⟩ := exCoordinateBounds n (by positivity)
  obtain ⟨iy,in_,imy,imn⟩ := exIdealCounts n
  have s0 : 0 ≤ (n:ℝ) := by positivity
  have hh := p.horiz
  have hv := p.vert
  have hh' : (0:ℝ)<p.A ∧ (p.A:ℝ)<p.X ∧ (p.X:ℝ)<p.U ∧ (p.U:ℝ)<(n:ℝ)+1 ∧
      (p.X:ℝ)<p.M ∧ (p.M:ℝ)<(n:ℝ)+1 := by exact_mod_cast hh
  have hv' : (0:ℝ)<p.L ∧ (p.L:ℝ)<(n:ℝ)+1-p.A ∧ (0:ℝ)<p.V ∧ (p.V:ℝ)<(n:ℝ)+1-p.A ∧
      (n:ℝ)+1-p.A<(p.Y:ℝ) ∧ (p.Y:ℝ)<(n:ℝ)+1 := by exact_mod_cast hv
  have plus := exPair hX.1 hY.1 hU.1 hV.1 (by linarith) (by linarith) (by linarith) (by linarith)
  have mid := exPair hA.1
    (show (n:ℝ)-optA n ≤ (n:ℝ)+1-p.A by linarith) hM.1 hL.1
    (by linarith) (by linarith) (by linarith) (by linarith)
  have dual := exPair
    (show (n:ℝ)-optY n ≤ (n:ℝ)+1-p.Y by linarith)
    (show (n:ℝ)-optX n ≤ (n:ℝ)+1-p.X by linarith)
    (show (n:ℝ)-optL n ≤ (n:ℝ)+1-p.L by linarith)
    (show (n:ℝ)-optM n ≤ (n:ℝ)+1-p.M by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have qr := mul_le_mul hX.1 hY.1 (by linarith) (by linarith)
  have rr := mul_le_mul hA.1 (show (n:ℝ)-optA n ≤ (n:ℝ)+1-p.A by linarith) (by linarith) (by linarith)
  have qn := mul_le_mul
    (show (n:ℝ)-optX n ≤ (n:ℝ)+1-p.X by linarith)
    (show (n:ℝ)-optY n ≤ (n:ℝ)+1-p.Y by linarith) (by linarith) (by linarith)
  have un := mul_le_mul
    (show (n:ℝ)-optU n ≤ (n:ℝ)+1-p.U by linarith)
    (show (n:ℝ)-optV n ≤ (n:ℝ)+1-p.V by linarith) (by linarith) (by linarith)
  dsimp only [exCounts]
  push_cast
  exact ⟨by linarith only [plus,iy],by linarith only [qr,un,in_],
    by linarith only [mid,qn,imy],by linarith only [dual,rr,imn]⟩

theorem largeExactPolicySites {n : ℕ} (hn : 20≤n) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (1-anaC anaHeight)*(n:ℝ)^2 := by
  have nh : (20:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a,x,y,u,v,m,l⟩ := exCoordinateBounds n (by positivity)
  let A : ℤ := ⌈optA n⌉
  let X : ℤ := ⌈optX n⌉
  let Y : ℤ := ⌈optY n⌉
  let U : ℤ := ⌈optU n⌉
  let V : ℤ := ⌈optV n⌉
  let M : ℤ := ⌈optM n⌉
  let L : ℤ := ⌈optL n⌉
  have hA : optA n ≤ (A:ℝ) ∧ (A:ℝ) ≤ optA n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hX : optX n ≤ (X:ℝ) ∧ (X:ℝ) ≤ optX n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hY : optY n ≤ (Y:ℝ) ∧ (Y:ℝ) ≤ optY n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hU : optU n ≤ (U:ℝ) ∧ (U:ℝ) ≤ optU n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hV : optV n ≤ (V:ℝ) ∧ (V:ℝ) ≤ optV n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hM : optM n ≤ (M:ℝ) ∧ (M:ℝ) ≤ optM n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hL : optL n ≤ (L:ℝ) ∧ (L:ℝ) ≤ optL n+1 :=
    ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have hh : (0:ℝ)<A ∧ (A:ℝ)<X ∧ (X:ℝ)<U ∧ (U:ℝ)<(n:ℝ)+1 ∧
      (X:ℝ)<M ∧ (M:ℝ)<(n:ℝ)+1 := by
    repeat' apply And.intro
    all_goals linarith
  have hv : (0:ℝ)<L ∧ (L:ℝ)<(n:ℝ)+1-A ∧ (0:ℝ)<V ∧ (V:ℝ)<(n:ℝ)+1-A ∧
      (n:ℝ)+1-A<(Y:ℝ) ∧ (Y:ℝ)<(n:ℝ)+1 := by
    repeat' apply And.intro
    all_goals linarith
  let p : ExLayout (n+1) :=
    ⟨A,X,Y,U,V,M,L,by exact_mod_cast hh,by exact_mod_cast hv⟩
  have hc := exRoundCounts p hA hX hY hU hV hM hL
  obtain ⟨site,ok⟩ := exPolicySites (by omega : 2≤n) p hc
  refine ⟨site,fun trace => ?_⟩
  obtain ⟨fresh,price⟩ := ok trace
  exact ⟨fresh, by linarith only [price]⟩

def smallUncertain {n : ℕ} (site : List Bool → AnaGrid n) (y : Fin 3 → Bool) :
    Finset (AnaGrid n) := Finset.univ.filter fun z =>
  (¬ ∃ v ∈ Leaf.noSites site y, v ≤ z) ∧ (¬ ∃ v ∈ Leaf.yesSites site y, z ≤ v)

theorem smallUncertainEq {n : ℕ} (site : List Bool → AnaGrid n) (y : Fin 3 → Bool) :
    smallUncertain site y = Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y) := by
  classical
  ext z
  simp [smallUncertain, Leaf.upper, Leaf.lower]

def smallSite {n : ℕ} [NeZero n] (table : List (ℕ × ℕ)) (xs : List Bool) : AnaGrid n :=
  let k := match xs with
    | [] => 0
    | [false] => 1
    | [true] => 2
    | false :: false :: _ => 3
    | false :: true :: _ => 4
    | true :: false :: _ => 5
    | true :: true :: _ => 6
  let q := table.getD k (0,0)
  (Fin.ofNat n q.1, Fin.ofNat n q.2)

theorem smallHalfCoeff : anaC anaHeight ≤ 1/2 := by
  have hr := anaHeightBounds
  unfold anaC
  nlinarith [mul_nonneg (sq_nonneg anaHeight) (sub_nonneg.mpr hr.2.le),
    sq_nonneg (221 * anaHeight - 156)]

abbrev SmallChecked {n : ℕ} (site : List Bool → AnaGrid n) :=
  ∀ y : Fin 3 → Bool, (List.ofFn (Leaf.query site y)).Nodup ∧
    2 * (smallUncertain site y).card ≤ n^2

theorem smallHalfGain {n : ℕ} (site : List Bool → AnaGrid n) (h : SmallChecked site) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      ((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card : ℝ) ≤
        (1-anaC anaHeight)*(n:ℝ)^2 := by
  refine ⟨site,fun y => ⟨(h y).1,?_⟩⟩
  rw [← smallUncertainEq]
  have v : (2:ℝ)*(smallUncertain site y).card ≤ (n:ℝ)^2 := by exact_mod_cast (h y).2
  nlinarith only [v, mul_nonneg (sub_nonneg.mpr smallHalfCoeff) (sq_nonneg (n:ℝ))]

def smallPlan2 : List Bool → AnaGrid 2 := smallSite [(0,1),(0,0),(1,1),(1,0),(1,0),(1,0),(1,0)]

set_option maxRecDepth 10000 in
theorem smallCheck2 : SmallChecked smallPlan2 := by decide +kernel

def smallPlan3 : List Bool → AnaGrid 3 := smallSite [(1,1),(0,1),(1,2),(1,0),(1,0),(2,1),(2,1)]

set_option maxRecDepth 10000 in
theorem smallCheck3 : SmallChecked smallPlan3 := by decide +kernel

def smallPlan4 : List Bool → AnaGrid 4 := smallSite [(1,2),(0,1),(2,3),(1,0),(2,0),(3,1),(3,2)]

set_option maxRecDepth 10000 in
theorem smallCheck4 : SmallChecked smallPlan4 := by decide +kernel

def smallPlan5 : List Bool → AnaGrid 5 := smallSite [(1,3),(1,2),(2,3),(3,0),(3,1),(3,1),(4,1)]

set_option maxRecDepth 10000 in
theorem smallCheck5 : SmallChecked smallPlan5 := by decide +kernel

def smallPlan6 : List Bool → AnaGrid 6 := smallSite [(2,3),(1,2),(3,4),(3,0),(3,1),(4,2),(5,2)]

set_option maxRecDepth 10000 in
theorem smallCheck6 : SmallChecked smallPlan6 := by decide +kernel

def smallPlan7 : List Bool → AnaGrid 7 := smallSite [(2,4),(1,3),(3,5),(3,1),(4,1),(5,2),(5,3)]

set_option maxRecDepth 10000 in
theorem smallCheck7 : SmallChecked smallPlan7 := by decide +kernel

def smallPlan8 : List Bool → AnaGrid 8 := smallSite [(3,4),(2,3),(4,5),(3,1),(5,1),(6,2),(6,4)]

set_option maxRecDepth 10000 in
theorem smallCheck8 : SmallChecked smallPlan8 := by decide +kernel

def smallPlan9 : List Bool → AnaGrid 9 := smallSite [(3,5),(2,4),(4,6),(5,1),(5,2),(6,3),(7,3)]

set_option maxRecDepth 10000 in
theorem smallCheck9 : SmallChecked smallPlan9 := by decide +kernel

def smallPlan10 : List Bool → AnaGrid 10 := smallSite [(4,5),(2,4),(5,7),(5,1),(6,2),(7,3),(8,4)]

set_option maxRecDepth 10000 in
theorem smallCheck10 : SmallChecked smallPlan10 := by decide +kernel

def smallPlan11 : List Bool → AnaGrid 11 := smallSite [(4,6),(3,5),(5,7),(5,2),(7,2),(8,3),(8,5)]

set_option maxRecDepth 10000 in
theorem smallCheck11 : SmallChecked smallPlan11 := by decide +kernel

def smallPlan12 : List Bool → AnaGrid 12 := smallSite [(4,7),(3,5),(6,8),(5,2),(7,3),(8,4),(9,6)]

set_option maxRecDepth 10000 in
theorem smallCheck12 : SmallChecked smallPlan12 := by decide +kernel

def smallPlan13 : List Bool → AnaGrid 13 := smallSite [(5,7),(3,6),(6,9),(7,2),(8,3),(9,4),(10,5)]

set_option maxRecDepth 10000 in
theorem smallCheck13 : SmallChecked smallPlan13 := by decide +kernel

def smallPlan14 : List Bool → AnaGrid 14 := smallSite [(5,8),(3,6),(7,10),(7,2),(9,3),(10,4),(11,6)]

set_option maxRecDepth 10000 in
theorem smallCheck14 : SmallChecked smallPlan14 := by decide +kernel

def smallPlan15 : List Bool → AnaGrid 15 := smallSite [(6,8),(4,7),(7,10),(7,3),(10,3),(11,4),(11,7)]

set_option maxRecDepth 10000 in
theorem smallCheck15 : SmallChecked smallPlan15 := by decide +kernel

def smallPlan16 : List Bool → AnaGrid 16 := smallSite [(6,9),(4,7),(8,11),(7,3),(10,4),(11,5),(12,8)]

set_option maxRecDepth 10000 in
theorem smallCheck16 : SmallChecked smallPlan16 := by decide +kernel

def smallPlan17 : List Bool → AnaGrid 17 := smallSite [(6,10),(4,8),(8,12),(9,3),(11,4),(12,5),(13,7)]

set_option maxRecDepth 10000 in
theorem smallCheck17 : SmallChecked smallPlan17 := by decide +kernel

def smallPlan18 : List Bool → AnaGrid 18 := smallSite [(7,10),(5,8),(9,12),(9,3),(12,4),(13,5),(14,8)]

set_option maxRecDepth 10000 in
theorem smallCheck18 : SmallChecked smallPlan18 := by decide +kernel

def smallPlan19 : List Bool → AnaGrid 19 := smallSite [(7,11),(5,9),(9,13),(9,4),(12,5),(13,6),(14,9)]

set_option maxRecDepth 10000 in
theorem smallCheck19 : SmallChecked smallPlan19 := by decide +kernel

theorem smallExactPolicySites {n : ℕ} (hn : 2 ≤ n) (upper : n ≤ 19) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      ((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card : ℝ) ≤
        (1-anaC anaHeight)*(n:ℝ)^2 := by
  interval_cases n
  · exact smallHalfGain _ smallCheck2
  · exact smallHalfGain _ smallCheck3
  · exact smallHalfGain _ smallCheck4
  · exact smallHalfGain _ smallCheck5
  · exact smallHalfGain _ smallCheck6
  · exact smallHalfGain _ smallCheck7
  · exact smallHalfGain _ smallCheck8
  · exact smallHalfGain _ smallCheck9
  · exact smallHalfGain _ smallCheck10
  · exact smallHalfGain _ smallCheck11
  · exact smallHalfGain _ smallCheck12
  · exact smallHalfGain _ smallCheck13
  · exact smallHalfGain _ smallCheck14
  · exact smallHalfGain _ smallCheck15
  · exact smallHalfGain _ smallCheck16
  · exact smallHalfGain _ smallCheck17
  · exact smallHalfGain _ smallCheck18
  · exact smallHalfGain _ smallCheck19

theorem exactPolicySites {n : ℕ} (hn : 2≤n) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (1-anaC anaHeight)*(n:ℝ)^2 := by
  by_cases small : n ≤ 19
  · exact smallExactPolicySites hn small
  · exact largeExactPolicySites (by omega)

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
def ICellPoly.eval (p : ICellPoly) (x y : Int) := p.xy*x*y+p.xcoef*x+p.ycoef*y+p.c
def ICellPoly.swap (p : ICellPoly) : ICellPoly := ⟨p.xy,p.ycoef,p.xcoef,p.c⟩
def iCut (w v : Int) := decide (v*2000000 ≤ w*4086455861248)
def iCorners (r : ICellBox) (p : ICellPoly) :=
  iCut 1 (p.eval r.xl r.yl) && iCut 1 (p.eval r.xh r.yh) &&
  iCut 1 (p.eval r.xl r.yh) && iCut 1 (p.eval r.xh r.yl)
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
  iCorners r f || iCorners r g || iAxis r.xl r.xh f g || iAxis r.yl r.yh f.swap g.swap

theorem iCutRat {w v : Int} (h : iCut w v = true) :
    (v : ℚ) ≤ (w : ℚ)*traceCut*4194304 := by
  have e : v*2000000 ≤ w*4086455861248 := of_decide_eq_true h
  have rat : (v : ℚ)*2000000 ≤ (w : ℚ)*4086455861248 := by exact_mod_cast e
  unfold traceCut
  linarith only [rat]

theorem iEvalRat (p : ICellPoly) (x y : Int) :
    p.toQ.eval ((x : ℚ)/2048) ((y : ℚ)/2048) = (p.eval x y : ℚ)/4194304 := by
  unfold CellPoly.eval ICellPoly.toQ ICellPoly.eval
  push_cast
  ring

theorem iCornerSound {r : ICellBox} {p : ICellPoly} (h : iCorners r p = true) :
    cellCorners r.toQ p.toQ traceCut = true := by
  simp only [iCorners,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨a,d⟩,b⟩,c⟩ := h
  have one {x y : Int} (cut : iCut 1 (p.eval x y) = true) :
      p.toQ.eval ((x : ℚ)/2048) ((y : ℚ)/2048) ≤ traceCut := by
    rw [iEvalRat]
    have cap := iCutRat cut
    norm_num only [Int.cast_one,one_mul] at cap
    linarith only [cap]
  exact decide_eq_true ⟨one a, one b, one c, one d⟩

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

def iTerm (back : Bool) (d : ICellBox) (cap : IPt) : ICellPoly :=
  let p := iAx back d.xl d.xh cap.1
  let q := iAx back d.yl d.yh cap.2
  ⟨p.1*q.1,p.1*q.2,p.2*q.1,p.2*q.2⟩
def iTermOK (back : Bool) (d : ICellBox) (cap : IPt) :=
  iAxOK back d.xl d.xh cap.1 && iAxOK back d.yl d.yh cap.2

private theorem iTermQ (back : Bool) (d : ICellBox) (p : IPt) :
    traceTerm back d.toQ (iPt p)=(iTerm back d p).toQ := by
  unfold traceTerm iTerm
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

def iLin (p q : ICellPoly) (s : Int) : ICellPoly :=
  ⟨p.xy+s*q.xy,p.xcoef+s*q.xcoef,p.ycoef+s*q.ycoef,p.c+s*q.c⟩
private theorem iLinQ (p q : ICellPoly) (s : Int) :
    p.toQ.lin q.toQ (s:ℚ)=(iLin p q s).toQ := by
  simp only [ICellPoly.toQ,CellPoly.lin,iLin,Int.cast_mul,Int.cast_add]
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
  iLin (iSum r.back d r.terms) ⟨0,0,0,r.base⟩ 1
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
  exact iLinQ _ _ 1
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
  | _ => decide (d.ah ≤ d.xl ∧ 2048-d.al ≤ d.yl) &&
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
      refine ⟨⟨⟨⟨⟨(iCoordLe ..).mpr ord.1,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
      · change 1-iCoord d.al ≤ iCoord d.yl
        rw [iCoordRef,iCoordLe]; exact ord.2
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

section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd0 : PolDataGoal 0x400000400000400000 := polDataLeaf _ 4 0x30f0c3f0ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd1 : PolDataGoal 0x800400400000200000 := polDataLeaf _ 14 0x154dfdf8f757d73d47fd334f335c3cfcd4df1cfc3cd4f733f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd2 : PolDataGoal 0x800400200000400200 := polDataLeaf _ 8 0x15f4f43cf0f34ccccf0f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd3 : PolDataGoal 0x600400400200300200 := polDataLeaf _ 11 0x238f338cd74cd3f3c3cf33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd4 : PolDataGoal 0x600400300200400300 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd5 : PolDataGoal 0x500400400300400300 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd6 : PolDataGoal 0x600500400300380300 := polDataLeaf _ 4 0x23b33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd7 : PolDataGoal 0x600500380300400380 := polDataLeaf _ 2 0x33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd8 : PolDataGoal 0x580500400380400380 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd9 : PolDataGoal 0x600580400380400380 := polDataLeaf _ 12 0x153e4ff557fd7333f95f4f973f3f354fd73d353cfcd4f4cf3333d733333cf8cf (by decide +kernel)
private theorem pd10 : PolDataGoal 0x600500400380400380 := polDataJoin _ pd8 pd9 rfl
private theorem pd11 : PolDataGoal 0x600500400300400380 := polDataJoin _ pd7 pd10 rfl
private theorem pd12 : PolDataGoal 0x600500400300400300 := polDataJoin _ pd6 pd11 rfl
private theorem pd13 : PolDataGoal 0x600400400300400300 := polDataJoin _ pd5 pd12 rfl
private theorem pd14 : PolDataGoal 0x600400400200400300 := polDataJoin _ pd4 pd13 rfl
private theorem pd15 : PolDataGoal 0x600400400200400200 := polDataJoin _ pd3 pd14 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd16 : PolDataGoal 0x800600400200300200 := polDataLeaf _ 8 0x175dbb6efebd6dfaff54fdcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd17 : PolDataGoal 0x700600300200380300 := polDataLeaf _ 9 0x143d3d33f4f4d3f30ccccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd18 : PolDataGoal 0x700600280200400380 := polDataLeaf _ 7 0x14ccf0cf5ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd19 : PolDataGoal 0x700600300280400380 := polDataLeaf _ 10 0x15f54f53d3ff557f53fd4cd33ff5d333d4f3d53f30cfcc33d3333333f (by decide +kernel)
private theorem pd20 : PolDataGoal 0x700600300200400380 := polDataJoin _ pd18 pd19 rfl
private theorem pd21 : PolDataGoal 0x700600300200400300 := polDataJoin _ pd17 pd20 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd22 : PolDataGoal 0x800700300200400300 := polDataLeaf _ 4 0x155ff (by decide +kernel)
private theorem pd23 : PolDataGoal 0x800600300200400300 := polDataJoin _ pd21 pd22 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd24 : PolDataGoal 0x700600400300380300 := polDataLeaf _ 9 0x176edbbf55fd57fd5f4f93f34ccccf8ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd25 : PolDataGoal 0x6806003803003c0380 := polDataLeaf _ 9 0x1553ff57d53d3ff53d3d34cfcd33333d33333f534f4cfd73d734ccfcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd26 : PolDataGoal 0x6806003403004003c0 := polDataLeaf _ 10 0x15f553f53d3ff557f53fd4cd33ff5333d4f3d733ccc333333f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd27 : PolDataGoal 0x6406003803403e03c0 := polDataLeaf _ 8 0x157f54ff53d3cccf533d73d34cfcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd28 : PolDataGoal 0x6406003803404003e0 := polDataLeaf _ 8 0x17534f4cfd53f3d734ccff554ffd5f5333fd333333f (by decide +kernel)
private theorem pd29 : PolDataGoal 0x6406003803404003c0 := polDataJoin _ pd27 pd28 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd30 : PolDataGoal 0x6806403803404003c0 := polDataLeaf _ 4 0x155ff (by decide +kernel)
private theorem pd31 : PolDataGoal 0x6806003803404003c0 := polDataJoin _ pd29 pd30 rfl
private theorem pd32 : PolDataGoal 0x6806003803004003c0 := polDataJoin _ pd26 pd31 rfl
private theorem pd33 : PolDataGoal 0x680600380300400380 := polDataJoin _ pd25 pd32 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd34 : PolDataGoal 0x700680380300400380 := polDataLeaf _ 4 0x155ff (by decide +kernel)
private theorem pd35 : PolDataGoal 0x700600380300400380 := polDataJoin _ pd33 pd34 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd36 : PolDataGoal 0x6806004003803c0380 := polDataLeaf _ 9 0x1b5d53e4ff5d3333f94f4f3ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd37 : PolDataGoal 0x6806004003804003c0 := polDataLeaf _ 11 0x15f55f557f57d53d33fff555ffd754fd73d353cffff (by decide +kernel)
private theorem pd38 : PolDataGoal 0x680600400380400380 := polDataJoin _ pd36 pd37 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd39 : PolDataGoal 0x700680400380400380 := polDataLeaf _ 1 0x17 (by decide +kernel)
private theorem pd40 : PolDataGoal 0x700600400380400380 := polDataJoin _ pd38 pd39 rfl
private theorem pd41 : PolDataGoal 0x700600400300400380 := polDataJoin _ pd35 pd40 rfl
private theorem pd42 : PolDataGoal 0x700600400300400300 := polDataJoin _ pd24 pd41 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd43 : PolDataGoal 0x800700400300400300 := polDataLeaf _ 1 0x17 (by decide +kernel)
private theorem pd44 : PolDataGoal 0x800600400300400300 := polDataJoin _ pd42 pd43 rfl
private theorem pd45 : PolDataGoal 0x800600400200400300 := polDataJoin _ pd23 pd44 rfl
private theorem pd46 : PolDataGoal 0x800600400200400200 := polDataJoin _ pd16 pd45 rfl
private theorem pd47 : PolDataGoal 0x800400400200400200 := polDataJoin _ pd15 pd46 rfl
private theorem pd48 : PolDataGoal 0x800400400000400200 := polDataJoin _ pd2 pd47 rfl
private theorem pd49 : PolDataGoal 0x800400400000400000 := polDataJoin _ pd1 pd48 rfl
private theorem pd50 : PolDataGoal 0x800000400000400000 := polDataJoin _ pd0 pd49 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd51 : PolDataGoal 0x200000600400200000 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd52 : PolDataGoal 0x400200600400100000 := polDataLeaf _ 5 0x14ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd53 : PolDataGoal 0x400200500400200100 := polDataLeaf _ 8 0x3330ccf330ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd54 : PolDataGoal 0x300200600500200100 := polDataLeaf _ 10 0x15cf53f0f0cf5c3c33f0f34dccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd55 : PolDataGoal 0x400300600500200100 := polDataLeaf _ 10 0x1757d743cd4ffd57ff54f7d5cf70fd43fd334cf334dccff54cd3ff (by decide +kernel)
private theorem pd56 : PolDataGoal 0x400200600500200100 := polDataJoin _ pd54 pd55 rfl
private theorem pd57 : PolDataGoal 0x400200600400200100 := polDataJoin _ pd53 pd56 rfl
private theorem pd58 : PolDataGoal 0x400200600400200000 := polDataJoin _ pd52 pd57 rfl
private theorem pd59 : PolDataGoal 0x400000600400200000 := polDataJoin _ pd51 pd58 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd60 : PolDataGoal 0x400000800600200000 := polDataLeaf _ 13 0x15d553dfdd0f0cf433ff54fff74d37334f3d3f (by decide +kernel)
private theorem pd61 : PolDataGoal 0x400000800400200000 := polDataJoin _ pd59 pd60 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd62 : PolDataGoal 0x200000600400400200 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd63 : PolDataGoal 0x400200500400300200 := polDataLeaf _ 5 0xccf0f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd64 : PolDataGoal 0x300200580500280200 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd65 : PolDataGoal 0x280200600580280200 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd66 : PolDataGoal 0x300280600580240200 := polDataLeaf _ 9 0x143f74cd33f133cf537d334f3f0f0cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd67 : PolDataGoal 0x300280600580280240 := polDataLeaf _ 11 0x174d3f4cd33cf537d34f3f0f357d373d5cfc0ccfc33f0f3 (by decide +kernel)
private theorem pd68 : PolDataGoal 0x300280600580280200 := polDataJoin _ pd66 pd67 rfl
private theorem pd69 : PolDataGoal 0x300200600580280200 := polDataJoin _ pd65 pd68 rfl
private theorem pd70 : PolDataGoal 0x300200600500280200 := polDataJoin _ pd64 pd69 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd71 : PolDataGoal 0x300200580500300280 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd72 : PolDataGoal 0x280200600580300280 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd73 : PolDataGoal 0x3002805c05802c0280 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd74 : PolDataGoal 0x2c02806005c02c0280 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd75 : PolDataGoal 0x3002c06005c02a0280 := polDataLeaf _ 11 0x15d34ff54d3ff53dccd733f4cd33ccd34f33cf55fdd334cfd34f335ccf3f0f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd76 : PolDataGoal 0x3002c05e05c02c02a0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd77 : PolDataGoal 0x2e02c06005e02c02a0 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd78 : PolDataGoal 0x3002e05f05e02b02a0 := polDataLeaf _ 8 0x3331ccf335ccd733ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd79 : PolDataGoal 0x3002e06005f02b02a0 := polDataLeaf _ 8 0x15f55fd57fd7334cff57d74cd33ff43cd3ccd353f33f (by decide +kernel)
private theorem pd80 : PolDataGoal 0x3002e06005e02b02a0 := polDataJoin _ pd78 pd79 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd81 : PolDataGoal 0x3002e05f05e02c02b0 := polDataLeaf _ 8 0x3330ccc333ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd82 : PolDataGoal 0x2f02e06005f02c02b0 := polDataLeaf _ 7 0x17334cf334cd33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd83 : PolDataGoal 0x3002f06005f02c02b0 := polDataLeaf _ 9 0x1754dfd57ff57d4f70fd5c3fc4f334d3ccff557f7d5c3f54d3ff4dccd733ff (by decide +kernel)
private theorem pd84 : PolDataGoal 0x3002e06005f02c02b0 := polDataJoin _ pd82 pd83 rfl
private theorem pd85 : PolDataGoal 0x3002e06005e02c02b0 := polDataJoin _ pd81 pd84 rfl
private theorem pd86 : PolDataGoal 0x3002e06005e02c02a0 := polDataJoin _ pd80 pd85 rfl
private theorem pd87 : PolDataGoal 0x3002c06005e02c02a0 := polDataJoin _ pd77 pd86 rfl
private theorem pd88 : PolDataGoal 0x3002c06005c02c02a0 := polDataJoin _ pd76 pd87 rfl
private theorem pd89 : PolDataGoal 0x3002c06005c02c0280 := polDataJoin _ pd75 pd88 rfl
private theorem pd90 : PolDataGoal 0x3002806005c02c0280 := polDataJoin _ pd74 pd89 rfl
private theorem pd91 : PolDataGoal 0x3002806005802c0280 := polDataJoin _ pd73 pd90 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd92 : PolDataGoal 0x3002805c05803002c0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd93 : PolDataGoal 0x2c02806005c03002c0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd94 : PolDataGoal 0x3002c05e05c02e02c0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd95 : PolDataGoal 0x2e02c06005e02e02c0 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd96 : PolDataGoal 0x3002e05f05e02d02c0 := polDataLeaf _ 5 0xccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd97 : PolDataGoal 0x2f02e06005f02d02c0 := polDataLeaf _ 8 0x3334d3ccf334dccd733ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd98 : PolDataGoal 0x3002f06005f02c82c0 := polDataLeaf _ 8 0x175713fd5d34fff54f7d34f3d5f4d4fcfc3330ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd99 : PolDataGoal 0x3002f06005f02d02c8 := polDataLeaf _ 8 0x1757d70fd5c3ff5d34fd334cf3d4d4ff4d3cfc3f (by decide +kernel)
private theorem pd100 : PolDataGoal 0x3002f06005f02d02c0 := polDataJoin _ pd98 pd99 rfl
private theorem pd101 : PolDataGoal 0x3002e06005f02d02c0 := polDataJoin _ pd97 pd100 rfl
private theorem pd102 : PolDataGoal 0x3002e06005e02d02c0 := polDataJoin _ pd96 pd101 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd103 : PolDataGoal 0x3002e05f05e02e02d0 := polDataLeaf _ 2 0x33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd104 : PolDataGoal 0x2f02e06005f02e02d0 := polDataLeaf _ 7 0x3330333ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd105 : PolDataGoal 0x3002f06005f02d82d0 := polDataLeaf _ 8 0x157f757d34f3d5f4d4fcff5d334fc33d74d3f4cd33cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd106 : PolDataGoal 0x3002f06005f02e02d8 := polDataLeaf _ 8 0x157f55ff534fd34f3d5f4d3cff53d4fc3cd7133f0cfcf (by decide +kernel)
private theorem pd107 : PolDataGoal 0x3002f06005f02e02d0 := polDataJoin _ pd105 pd106 rfl
private theorem pd108 : PolDataGoal 0x3002e06005f02e02d0 := polDataJoin _ pd104 pd107 rfl
private theorem pd109 : PolDataGoal 0x3002e06005e02e02d0 := polDataJoin _ pd103 pd108 rfl
private theorem pd110 : PolDataGoal 0x3002e06005e02e02c0 := polDataJoin _ pd102 pd109 rfl
private theorem pd111 : PolDataGoal 0x3002c06005e02e02c0 := polDataJoin _ pd95 pd110 rfl
private theorem pd112 : PolDataGoal 0x3002c06005c02e02c0 := polDataJoin _ pd94 pd111 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd113 : PolDataGoal 0x3002c05e05c03002e0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd114 : PolDataGoal 0x2e02c06005e03002e0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd115 : PolDataGoal 0x3002e05f05e02f02e0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd116 : PolDataGoal 0x2f02e06005f02f02e0 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd117 : PolDataGoal 0x3002f06005f02e82e0 := polDataLeaf _ 8 0x157f55ff5c4fc33d4d3f0cff4d3ccd353f33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd118 : PolDataGoal 0x3002f06005f02f02e8 := polDataLeaf _ 7 0x157f55ff5ccd70f3f4d3ccd34f33cf (by decide +kernel)
private theorem pd119 : PolDataGoal 0x3002f06005f02f02e0 := polDataJoin _ pd117 pd118 rfl
private theorem pd120 : PolDataGoal 0x3002e06005f02f02e0 := polDataJoin _ pd116 pd119 rfl
private theorem pd121 : PolDataGoal 0x3002e06005e02f02e0 := polDataJoin _ pd115 pd120 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd122 : PolDataGoal 0x3002e06005e03002f0 := polDataLeaf _ 10 0x14f50ff0ccc733f0cf50fd534ffd7335ccfc0ccf3f0f3 (by decide +kernel)
private theorem pd123 : PolDataGoal 0x3002e06005e03002e0 := polDataJoin _ pd121 pd122 rfl
private theorem pd124 : PolDataGoal 0x3002c06005e03002e0 := polDataJoin _ pd114 pd123 rfl
private theorem pd125 : PolDataGoal 0x3002c06005c03002e0 := polDataJoin _ pd113 pd124 rfl
private theorem pd126 : PolDataGoal 0x3002c06005c03002c0 := polDataJoin _ pd112 pd125 rfl
private theorem pd127 : PolDataGoal 0x3002806005c03002c0 := polDataJoin _ pd93 pd126 rfl
private theorem pd128 : PolDataGoal 0x3002806005803002c0 := polDataJoin _ pd92 pd127 rfl
private theorem pd129 : PolDataGoal 0x300280600580300280 := polDataJoin _ pd91 pd128 rfl
private theorem pd130 : PolDataGoal 0x300200600580300280 := polDataJoin _ pd72 pd129 rfl
private theorem pd131 : PolDataGoal 0x300200600500300280 := polDataJoin _ pd71 pd130 rfl
private theorem pd132 : PolDataGoal 0x300200600500300200 := polDataJoin _ pd70 pd131 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd133 : PolDataGoal 0x380300580500280200 := polDataLeaf _ 4 0x3330ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd134 : PolDataGoal 0x400380580500240200 := polDataLeaf _ 8 0x157f75d37d334f3d5cff53dc3c33d74df0cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd135 : PolDataGoal 0x400380540500280240 := polDataLeaf _ 8 0x3331ccd0f3ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd136 : PolDataGoal 0x3c0380580540280240 := polDataLeaf _ 8 0x15f4d3c3f570ff4d3ccd733f351fdd334fc33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd137 : PolDataGoal 0x4003c0580540280240 := polDataLeaf _ 8 0x155fdf570fd57fd70f3537cff5757cd4fff (by decide +kernel)
private theorem pd138 : PolDataGoal 0x400380580540280240 := polDataJoin _ pd136 pd137 rfl
private theorem pd139 : PolDataGoal 0x400380580500280240 := polDataJoin _ pd135 pd138 rfl
private theorem pd140 : PolDataGoal 0x400380580500280200 := polDataJoin _ pd134 pd139 rfl
private theorem pd141 : PolDataGoal 0x400300580500280200 := polDataJoin _ pd133 pd140 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd142 : PolDataGoal 0x380300600580240200 := polDataLeaf _ 9 0x1757433d4ffd57ff57d74ccfd537fd334f334dc3cff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd143 : PolDataGoal 0x3403005c0580280240 := polDataLeaf _ 10 0x10f343cf334d3ccf334dccd33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd144 : PolDataGoal 0x3803405c0580260240 := polDataLeaf _ 7 0x154dfd57ff573d4fc3330ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd145 : PolDataGoal 0x3803405c0580280260 := polDataLeaf _ 9 0x17557f7d4f53f0ccd33fd5f5d334fff534fd334f3d5f4dcfc0ccff (by decide +kernel)
private theorem pd146 : PolDataGoal 0x3803405c0580280240 := polDataJoin _ pd144 pd145 rfl
private theorem pd147 : PolDataGoal 0x3803005c0580280240 := polDataJoin _ pd143 pd146 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd148 : PolDataGoal 0x3403006005c0260240 := polDataLeaf _ 7 0x15f55fdd74d3f0cf57c33ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd149 : PolDataGoal 0x3403005e05c0280260 := polDataLeaf _ 9 0x15f5d5f4dcf573ff553d4fff573d4fc3330ccfc33d4f74cd33f0cff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd150 : PolDataGoal 0x3403006005e0280260 := polDataLeaf _ 8 0x1555fdfd57ff (by decide +kernel)
private theorem pd151 : PolDataGoal 0x3403006005c0280260 := polDataJoin _ pd149 pd150 rfl
private theorem pd152 : PolDataGoal 0x3403006005c0280240 := polDataJoin _ pd148 pd151 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd153 : PolDataGoal 0x3803406005c0280240 := polDataLeaf _ 4 0x157f7 (by decide +kernel)
private theorem pd154 : PolDataGoal 0x3803006005c0280240 := polDataJoin _ pd152 pd153 rfl
private theorem pd155 : PolDataGoal 0x380300600580280240 := polDataJoin _ pd147 pd154 rfl
private theorem pd156 : PolDataGoal 0x380300600580280200 := polDataJoin _ pd142 pd155 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd157 : PolDataGoal 0x400380600580280200 := polDataLeaf _ 10 0x15d5d57f7f55fff55ff (by decide +kernel)
private theorem pd158 : PolDataGoal 0x400300600580280200 := polDataJoin _ pd156 pd157 rfl
private theorem pd159 : PolDataGoal 0x400300600500280200 := polDataJoin _ pd141 pd158 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd160 : PolDataGoal 0x380300580500300280 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd161 : PolDataGoal 0x4003805405002c0280 := polDataLeaf _ 2 0x33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd162 : PolDataGoal 0x3c03805805402a0280 := polDataLeaf _ 9 0x1757c73d5cff5ccd733cf5d4f53fd334f3f0ccc733ccd7334cf33f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd163 : PolDataGoal 0x3c03805805402c02a0 := polDataLeaf _ 10 0x15f4dc3f574d3ff4d3ccd713f3f3574dfd57fd74d3f3537c33fc0ccf3f0333f3 (by decide +kernel)
private theorem pd164 : PolDataGoal 0x3c03805805402c0280 := polDataJoin _ pd162 pd163 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd165 : PolDataGoal 0x4003c05805402a0280 := polDataLeaf _ 9 0x1757573d4ffd543f7ff54f7d34f3d5f4dcfd334cf334d3ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd166 : PolDataGoal 0x4003c05605402c02a0 := polDataLeaf _ 8 0x14f743cd5f3f35d353fc4cf3f01ccf33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd167 : PolDataGoal 0x4003c05805602c02a0 := polDataLeaf _ 9 0x157f757d5c3f55ff5c3cd74d3f3fd5f55fdd5f357c33fff (by decide +kernel)
private theorem pd168 : PolDataGoal 0x4003c05805402c02a0 := polDataJoin _ pd166 pd167 rfl
private theorem pd169 : PolDataGoal 0x4003c05805402c0280 := polDataJoin _ pd165 pd168 rfl
private theorem pd170 : PolDataGoal 0x4003805805402c0280 := polDataJoin _ pd164 pd169 rfl
private theorem pd171 : PolDataGoal 0x4003805805002c0280 := polDataJoin _ pd161 pd170 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd172 : PolDataGoal 0x4003805405003002c0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd173 : PolDataGoal 0x3c03805805402e02c0 := polDataLeaf _ 11 0x174d3f35d34fcf0f35d37c4f3d5f4d3cfc4cf334d3ccfcf0f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd174 : PolDataGoal 0x3c03805805403002e0 := polDataLeaf _ 10 0xccf334d3ccd70f3ccf33 (by decide +kernel)
private theorem pd175 : PolDataGoal 0x3c03805805403002c0 := polDataJoin _ pd173 pd174 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd176 : PolDataGoal 0x4003c05605402e02c0 := polDataLeaf _ 8 0x11f34f0f353d4fc7335ccfcf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd177 : PolDataGoal 0x3e03c05805602e02c0 := polDataLeaf _ 8 0x17574d3fd5d37ff537cd5f3c3f5d57f55ffd5f1cf573f13ccd3733ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd178 : PolDataGoal 0x4003e05805602e02c0 := polDataLeaf _ 7 0x15d47f55fff55ff (by decide +kernel)
private theorem pd179 : PolDataGoal 0x4003c05805602e02c0 := polDataJoin _ pd177 pd178 rfl
private theorem pd180 : PolDataGoal 0x4003c05805402e02c0 := polDataJoin _ pd176 pd179 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd181 : PolDataGoal 0x4003c05605403002e0 := polDataLeaf _ 7 0x4cd33ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd182 : PolDataGoal 0x4003c05805603002e0 := polDataLeaf _ 8 0x15d34ff5753d4fff55fdd5f357c33fc33d757d73d5c3ff5ccd70f3cff (by decide +kernel)
private theorem pd183 : PolDataGoal 0x4003c05805403002e0 := polDataJoin _ pd181 pd182 rfl
private theorem pd184 : PolDataGoal 0x4003c05805403002c0 := polDataJoin _ pd180 pd183 rfl
private theorem pd185 : PolDataGoal 0x4003805805403002c0 := polDataJoin _ pd175 pd184 rfl
private theorem pd186 : PolDataGoal 0x4003805805003002c0 := polDataJoin _ pd172 pd185 rfl
private theorem pd187 : PolDataGoal 0x400380580500300280 := polDataJoin _ pd171 pd186 rfl
private theorem pd188 : PolDataGoal 0x400300580500300280 := polDataJoin _ pd160 pd187 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd189 : PolDataGoal 0x3403005c05802a0280 := polDataLeaf _ 11 0x1334cf334d3ccf334d3ccd733ccf33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd190 : PolDataGoal 0x3403005c05802c02a0 := polDataLeaf _ 13 0x3330333ccf330ccd3733ccd7335ccf33ccf33 (by decide +kernel)
private theorem pd191 : PolDataGoal 0x3403005c05802c0280 := polDataJoin _ pd189 pd190 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd192 : PolDataGoal 0x3803405a05802a0280 := polDataLeaf _ 8 0x143f51ff5ccd33f0cf5d0f34fc4cf3f0f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd193 : PolDataGoal 0x3603405c05a0290280 := polDataLeaf _ 7 0x1754d3fd537ff57d73d4fc3330ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd194 : PolDataGoal 0x3603405c05a02a0290 := polDataLeaf _ 8 0x1757d4f7133fd5f5d334cfff534fc4f3d5f4dcfc3f (by decide +kernel)
private theorem pd195 : PolDataGoal 0x3603405c05a02a0280 := polDataJoin _ pd193 pd194 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd196 : PolDataGoal 0x3803605c05a02a0280 := polDataLeaf _ 4 0x157f55ff (by decide +kernel)
private theorem pd197 : PolDataGoal 0x3803405c05a02a0280 := polDataJoin _ pd195 pd196 rfl
private theorem pd198 : PolDataGoal 0x3803405c05802a0280 := polDataJoin _ pd192 pd197 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd199 : PolDataGoal 0x3803405a05802c02a0 := polDataLeaf _ 9 0x174df13cf57d34f3f0333f357d373d5cfd34f335ccfcf0f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd200 : PolDataGoal 0x3603405c05a02b02a0 := polDataLeaf _ 9 0x157f55ff5d5cf53fd1f357cf3d50fd43ff53d4fc3ff5d334cfcd74cd3f0cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd201 : PolDataGoal 0x3603405b05a02c02b0 := polDataLeaf _ 7 0x1353f0f353d4fc4cfcf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd202 : PolDataGoal 0x3503405c05b02c02b0 := polDataLeaf _ 8 0x157f7534fc33d4df0cff5ccd733cf5d5f4dcf57d73fd3343cf3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd203 : PolDataGoal 0x3603505c05b02c02b0 := polDataLeaf _ 7 0x1543f50fff555fdff (by decide +kernel)
private theorem pd204 : PolDataGoal 0x3603405c05b02c02b0 := polDataJoin _ pd202 pd203 rfl
private theorem pd205 : PolDataGoal 0x3603405c05a02c02b0 := polDataJoin _ pd201 pd204 rfl
private theorem pd206 : PolDataGoal 0x3603405c05a02c02a0 := polDataJoin _ pd200 pd205 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd207 : PolDataGoal 0x3803605c05a02c02a0 := polDataLeaf _ 8 0x15f5d5d34ff54d3fff5754dfd57fff (by decide +kernel)
private theorem pd208 : PolDataGoal 0x3803405c05a02c02a0 := polDataJoin _ pd206 pd207 rfl
private theorem pd209 : PolDataGoal 0x3803405c05802c02a0 := polDataJoin _ pd199 pd208 rfl
private theorem pd210 : PolDataGoal 0x3803405c05802c0280 := polDataJoin _ pd198 pd209 rfl
private theorem pd211 : PolDataGoal 0x3803005c05802c0280 := polDataJoin _ pd191 pd210 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd212 : PolDataGoal 0x3203005e05c0290280 := polDataLeaf _ 8 0x153df4d3cf57d4f73f0ccc333f0cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd213 : PolDataGoal 0x3203005e05c02a0290 := polDataLeaf _ 9 0x1757c33d5cff5ccd0f3cf5d4f53fd0f34f3f0ccc333f0cf (by decide +kernel)
private theorem pd214 : PolDataGoal 0x3203005e05c02a0280 := polDataJoin _ pd212 pd213 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd215 : PolDataGoal 0x3403205e05c0290280 := polDataLeaf _ 8 0x155fdf55fd57fd74cd3f0cf534fd34f3ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd216 : PolDataGoal 0x3403205d05c02a0290 := polDataLeaf _ 8 0x15f5d5f0cf473ff553d4fff53d43fc7335ccfc33d43f74cd33f0cff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd217 : PolDataGoal 0x3403205e05d02a0290 := polDataLeaf _ 8 0x1555fd57ffd57ff (by decide +kernel)
private theorem pd218 : PolDataGoal 0x3403205e05c02a0290 := polDataJoin _ pd216 pd217 rfl
private theorem pd219 : PolDataGoal 0x3403205e05c02a0280 := polDataJoin _ pd215 pd218 rfl
private theorem pd220 : PolDataGoal 0x3403005e05c02a0280 := polDataJoin _ pd214 pd219 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd221 : PolDataGoal 0x3403006005e02a0280 := polDataLeaf _ 11 0x1757d57f7543f7d4f53f0ccc333fd5f53dd334cfffd5d5d34ff54d3ffff (by decide +kernel)
private theorem pd222 : PolDataGoal 0x3403006005c02a0280 := polDataJoin _ pd220 pd221 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd223 : PolDataGoal 0x3203005d05c02b02a0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd224 : PolDataGoal 0x3103005e05d02b02a0 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd225 : PolDataGoal 0x3203105e05d02a82a0 := polDataLeaf _ 7 0x157f55ff5d34fc33d4df0cff4dccd733cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd226 : PolDataGoal 0x3203105e05d02b02a8 := polDataLeaf _ 8 0x15d34ff54dff53dc3cd70f3f4cd3ccd34f33cf (by decide +kernel)
private theorem pd227 : PolDataGoal 0x3203105e05d02b02a0 := polDataJoin _ pd225 pd226 rfl
private theorem pd228 : PolDataGoal 0x3203005e05d02b02a0 := polDataJoin _ pd224 pd227 rfl
private theorem pd229 : PolDataGoal 0x3203005e05c02b02a0 := polDataJoin _ pd223 pd228 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd230 : PolDataGoal 0x3203005d05c02c02b0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd231 : PolDataGoal 0x3103005e05d02c02b0 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd232 : PolDataGoal 0x3203105e05d02b82b0 := polDataLeaf _ 8 0x15f5d334cff574d3ff4d4fccd4f53f0f3f133ccd334cf33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd233 : PolDataGoal 0x3203105e05d02c02b8 := polDataLeaf _ 9 0x155fdf53d4fc3330ccff57d4f50ff1ccd33ff4cd33ccd3343cf33f0ccc333cf (by decide +kernel)
private theorem pd234 : PolDataGoal 0x3203105e05d02c02b0 := polDataJoin _ pd232 pd233 rfl
private theorem pd235 : PolDataGoal 0x3203005e05d02c02b0 := polDataJoin _ pd231 pd234 rfl
private theorem pd236 : PolDataGoal 0x3203005e05c02c02b0 := polDataJoin _ pd230 pd235 rfl
private theorem pd237 : PolDataGoal 0x3203005e05c02c02a0 := polDataJoin _ pd229 pd236 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd238 : PolDataGoal 0x3303205d05c02b02a0 := polDataLeaf _ 8 0x14d3f4d3cf537d34f3f0f357d373d5f5cfc3330ccfc33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd239 : PolDataGoal 0x3403305d05c02b02a0 := polDataLeaf _ 8 0x155fdf54dfd57fd70f35c3cff57d57f7534fcd5f0cfff (by decide +kernel)
private theorem pd240 : PolDataGoal 0x3403205d05c02b02a0 := polDataJoin _ pd238 pd239 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd241 : PolDataGoal 0x3403205e05d02b02a0 := polDataLeaf _ 10 0x1757d757d4f70fd5f5c4fffd5d5d34ff54dffff (by decide +kernel)
private theorem pd242 : PolDataGoal 0x3403205e05c02b02a0 := polDataJoin _ pd240 pd241 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd243 : PolDataGoal 0x3303205d05c02c02b0 := polDataLeaf _ 9 0x14f53f0f353d4fd334cfc33f335d334cfc33d74d3f133cfc3cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd244 : PolDataGoal 0x3403305d05c02b82b0 := polDataLeaf _ 8 0x1553d4ffd57ff57d713fd534ffd34f334d3ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd245 : PolDataGoal 0x3403305d05c02c02b8 := polDataLeaf _ 9 0x175743cd3fd5d353fff57d353f3d5f5c3fd334cf334cd3ccff (by decide +kernel)
private theorem pd246 : PolDataGoal 0x3403305d05c02c02b0 := polDataJoin _ pd244 pd245 rfl
private theorem pd247 : PolDataGoal 0x3403205d05c02c02b0 := polDataJoin _ pd243 pd246 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd248 : PolDataGoal 0x3303205e05d02b82b0 := polDataLeaf _ 8 0x15f55fdd53d4ff4d3cf57d4f53f0fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd249 : PolDataGoal 0x3303205e05d02c02b8 := polDataLeaf _ 9 0x155fdf550fdfd57fd747cd0cff4cd33cf5d0cf53fd3343cf3ff (by decide +kernel)
private theorem pd250 : PolDataGoal 0x3303205e05d02c02b0 := polDataJoin _ pd248 pd249 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd251 : PolDataGoal 0x3403305e05d02c02b0 := polDataLeaf _ 1 0x17 (by decide +kernel)
private theorem pd252 : PolDataGoal 0x3403205e05d02c02b0 := polDataJoin _ pd250 pd251 rfl
private theorem pd253 : PolDataGoal 0x3403205e05c02c02b0 := polDataJoin _ pd247 pd252 rfl
private theorem pd254 : PolDataGoal 0x3403205e05c02c02a0 := polDataJoin _ pd242 pd253 rfl
private theorem pd255 : PolDataGoal 0x3403005e05c02c02a0 := polDataJoin _ pd237 pd254 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd256 : PolDataGoal 0x3103005f05e02b02a0 := polDataLeaf _ 8 0x1757d73d5c3ff534fd34f3d5f4d3cfc3f5d43f50ffd5f4dcf573f0ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd257 : PolDataGoal 0x3203105f05e02b02a0 := polDataLeaf _ 7 0x1557f7f55ff (by decide +kernel)
private theorem pd258 : PolDataGoal 0x3203005f05e02b02a0 := polDataJoin _ pd256 pd257 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd259 : PolDataGoal 0x3203006005f02b02a0 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd260 : PolDataGoal 0x3203006005e02b02a0 := polDataJoin _ pd258 pd259 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd261 : PolDataGoal 0x3103005f05e02b82b0 := polDataLeaf _ 8 0x157f757d34f3d5f4dcff5d334fc33d74d3f4cd33cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd262 : PolDataGoal 0x3103005f05e02c02b8 := polDataLeaf _ 9 0x157f55ff5d34fd334cf3d4d4ff4d3cff53d4fc0ccfcd4f74cd33f0cfcf (by decide +kernel)
private theorem pd263 : PolDataGoal 0x3103005f05e02c02b0 := polDataJoin _ pd261 pd262 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd264 : PolDataGoal 0x3203105f05e02c02b0 := polDataLeaf _ 10 0x15d5d1f3433ff5753d4ffff57553d4ffd57fff (by decide +kernel)
private theorem pd265 : PolDataGoal 0x3203005f05e02c02b0 := polDataJoin _ pd263 pd264 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd266 : PolDataGoal 0x3203006005f02c02b0 := polDataLeaf _ 5 0x155fd57ff (by decide +kernel)
private theorem pd267 : PolDataGoal 0x3203006005e02c02b0 := polDataJoin _ pd265 pd266 rfl
private theorem pd268 : PolDataGoal 0x3203006005e02c02a0 := polDataJoin _ pd260 pd267 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd269 : PolDataGoal 0x3403206005e02c02a0 := polDataLeaf _ 4 0x157f55ff (by decide +kernel)
private theorem pd270 : PolDataGoal 0x3403006005e02c02a0 := polDataJoin _ pd268 pd269 rfl
private theorem pd271 : PolDataGoal 0x3403006005c02c02a0 := polDataJoin _ pd255 pd270 rfl
private theorem pd272 : PolDataGoal 0x3403006005c02c0280 := polDataJoin _ pd222 pd271 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd273 : PolDataGoal 0x3803406005c02c0280 := polDataLeaf _ 10 0x15d557f55fff55fff555fdff (by decide +kernel)
private theorem pd274 : PolDataGoal 0x3803006005c02c0280 := polDataJoin _ pd272 pd273 rfl
private theorem pd275 : PolDataGoal 0x3803006005802c0280 := polDataJoin _ pd211 pd274 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd276 : PolDataGoal 0x3403005c05803002c0 := polDataLeaf _ 7 0x3330333ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd277 : PolDataGoal 0x3803405a05802e02c0 := polDataLeaf _ 10 0x134f334d4fc3cf335d334fcd74d3f3c3cf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd278 : PolDataGoal 0x3603405b05a02d02c0 := polDataLeaf _ 8 0x1334cf3343cd3ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd279 : PolDataGoal 0x3503405c05b02d02c0 := polDataLeaf _ 8 0x143f54d3ff4d3ccd733f0cf55fd57fd70f35c4fcfc3331ccf3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd280 : PolDataGoal 0x3603505c05b02d02c0 := polDataLeaf _ 7 0x15f5d5f0cf473ff5753d4fff (by decide +kernel)
private theorem pd281 : PolDataGoal 0x3603405c05b02d02c0 := polDataJoin _ pd279 pd280 rfl
private theorem pd282 : PolDataGoal 0x3603405c05a02d02c0 := polDataJoin _ pd278 pd281 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd283 : PolDataGoal 0x3603405b05a02e02d0 := polDataLeaf _ 7 0x333133ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd284 : PolDataGoal 0x3603405c05b02e02d0 := polDataLeaf _ 9 0x15f5d334cff57d743cd5f3ff57c33d5f5cfc3cd5f5cf573f0ccd34f33f3f (by decide +kernel)
private theorem pd285 : PolDataGoal 0x3603405c05a02e02d0 := polDataJoin _ pd283 pd284 rfl
private theorem pd286 : PolDataGoal 0x3603405c05a02e02c0 := polDataJoin _ pd282 pd285 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd287 : PolDataGoal 0x3803605c05a02e02c0 := polDataLeaf _ 9 0x15f55fd57fd4d4ff4d3cf57d34f3ff57d57f757d370fd5f5c4cffff (by decide +kernel)
private theorem pd288 : PolDataGoal 0x3803405c05a02e02c0 := polDataJoin _ pd286 pd287 rfl
private theorem pd289 : PolDataGoal 0x3803405c05802e02c0 := polDataJoin _ pd277 pd288 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd290 : PolDataGoal 0x3803405a05803002e0 := polDataLeaf _ 9 0x3330ccd34f33ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd291 : PolDataGoal 0x3603405c05a02f02e0 := polDataLeaf _ 9 0x15f4d4fc3f57d4f7133ff4cd33ccd0f357cf33f0cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd292 : PolDataGoal 0x3603405c05a03002f0 := polDataLeaf _ 8 0x14d3f13cf57d34f3f0ccc4cf33f3 (by decide +kernel)
private theorem pd293 : PolDataGoal 0x3603405c05a03002e0 := polDataJoin _ pd291 pd292 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd294 : PolDataGoal 0x3803605c05a03002e0 := polDataLeaf _ 8 0x15f570fd5c4ffd7335c3cff57d5d34ff55ff5d34fcd4d3f0cfff (by decide +kernel)
private theorem pd295 : PolDataGoal 0x3803405c05a03002e0 := polDataJoin _ pd293 pd294 rfl
private theorem pd296 : PolDataGoal 0x3803405c05803002e0 := polDataJoin _ pd290 pd295 rfl
private theorem pd297 : PolDataGoal 0x3803405c05803002c0 := polDataJoin _ pd289 pd296 rfl
private theorem pd298 : PolDataGoal 0x3803005c05803002c0 := polDataJoin _ pd276 pd297 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd299 : PolDataGoal 0x3203005d05c02d02c0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd300 : PolDataGoal 0x3103005e05d02d02c0 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd301 : PolDataGoal 0x3203105d85d02c82c0 := polDataLeaf _ 2 0x33 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd302 : PolDataGoal 0x3203105e05d82c82c0 := polDataLeaf _ 8 0x17573d4ff57c33d5f0cfc3f543f50ffd5cf573f0ff0ccc333ccd7335ccf33f (by decide +kernel)
private theorem pd303 : PolDataGoal 0x3203105e05d02c82c0 := polDataJoin _ pd301 pd302 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd304 : PolDataGoal 0x3203105e05d02d02c8 := polDataLeaf _ 9 0x1757c33d5f0cff5ccd733cf5d5f5cf573fd0f343cf3f0ccc333f0cf (by decide +kernel)
private theorem pd305 : PolDataGoal 0x3203105e05d02d02c0 := polDataJoin _ pd303 pd304 rfl
private theorem pd306 : PolDataGoal 0x3203005e05d02d02c0 := polDataJoin _ pd300 pd305 rfl
private theorem pd307 : PolDataGoal 0x3203005e05c02d02c0 := polDataJoin _ pd299 pd306 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd308 : PolDataGoal 0x3203005d05c02e02d0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd309 : PolDataGoal 0x3103005e05d02e02d0 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd310 : PolDataGoal 0x3203105e05d02d82d0 := polDataLeaf _ 9 0x147f55ff5ccd33f0333cf55fd57fd0f343cfc7335ccf3f0f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd311 : PolDataGoal 0x3203105e05d02e02d8 := polDataLeaf _ 9 0x15cf53f0333f353d43fc3335ccfc33f33 (by decide +kernel)
private theorem pd312 : PolDataGoal 0x3203105e05d02e02d0 := polDataJoin _ pd310 pd311 rfl
private theorem pd313 : PolDataGoal 0x3203005e05d02e02d0 := polDataJoin _ pd309 pd312 rfl
private theorem pd314 : PolDataGoal 0x3203005e05c02e02d0 := polDataJoin _ pd308 pd313 rfl
private theorem pd315 : PolDataGoal 0x3203005e05c02e02c0 := polDataJoin _ pd307 pd314 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd316 : PolDataGoal 0x3303205d05c02d02c0 := polDataLeaf _ 10 0x7334cf334cd33ccf3343cd1f3ccd0cf53f0f3ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd317 : PolDataGoal 0x3403305d05c02c82c0 := polDataLeaf _ 8 0x1757d4f74cd33fd5f5d334cfff5353fd34f3d53d4ff4d3cfc3330ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd318 : PolDataGoal 0x3403305d05c02d02c8 := polDataLeaf _ 9 0x157f754f50ffd4f53f0fd5f53d4fc0ccfff5d334fc33d74d3f4cd33cfc3f (by decide +kernel)
private theorem pd319 : PolDataGoal 0x3403305d05c02d02c0 := polDataJoin _ pd317 pd318 rfl
private theorem pd320 : PolDataGoal 0x3403205d05c02d02c0 := polDataJoin _ pd316 pd319 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd321 : PolDataGoal 0x3303205d85d02c82c0 := polDataLeaf _ 8 0x15d5cf53ff553d43fff51fd57fd7334cfc0ccf3d74cd0f3f0ccd733cff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd322 : PolDataGoal 0x3303205e05d82c82c0 := polDataLeaf _ 5 0x155fd57ff (by decide +kernel)
private theorem pd323 : PolDataGoal 0x3303205e05d02c82c0 := polDataJoin _ pd321 pd322 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd324 : PolDataGoal 0x3303205d85d02d02c8 := polDataLeaf _ 8 0x15f5d0f347cff57d757c33d1cfff573d4fc0ccfcd4f50ff1ccd733f0cff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd325 : PolDataGoal 0x3303205e05d82d02c8 := polDataLeaf _ 8 0x17551fd57ffd557f7ff (by decide +kernel)
private theorem pd326 : PolDataGoal 0x3303205e05d02d02c8 := polDataJoin _ pd324 pd325 rfl
private theorem pd327 : PolDataGoal 0x3303205e05d02d02c0 := polDataJoin _ pd323 pd326 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd328 : PolDataGoal 0x3403305e05d02d02c0 := polDataLeaf _ 4 0x157f55ff (by decide +kernel)
private theorem pd329 : PolDataGoal 0x3403205e05d02d02c0 := polDataJoin _ pd327 pd328 rfl
private theorem pd330 : PolDataGoal 0x3403205e05c02d02c0 := polDataJoin _ pd320 pd329 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd331 : PolDataGoal 0x3303205d05c02e02d0 := polDataLeaf _ 10 0x3330ccc0ccf33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd332 : PolDataGoal 0x3403305d05c02d82d0 := polDataLeaf _ 8 0x157f55ff5d4f53fd334cf3d53d4ff4d3cff53dc3cd74cd33f3cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd333 : PolDataGoal 0x3403305d05c02e02d8 := polDataLeaf _ 8 0x154f7f55ff5d334cfc33d74d3f4cd33cff4d3ccd34f33cf (by decide +kernel)
private theorem pd334 : PolDataGoal 0x3403305d05c02e02d0 := polDataJoin _ pd332 pd333 rfl
private theorem pd335 : PolDataGoal 0x3403205d05c02e02d0 := polDataJoin _ pd331 pd334 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd336 : PolDataGoal 0x3303205d85d02d82d0 := polDataLeaf _ 8 0x15f53d43fc7334cff57d47f74cd33ff43cd1f3ccd5f0cf57c73f0f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd337 : PolDataGoal 0x3303205e05d82d82d0 := polDataLeaf _ 8 0x1757573d5cffd5d4f50ffff (by decide +kernel)
private theorem pd338 : PolDataGoal 0x3303205e05d02d82d0 := polDataJoin _ pd336 pd337 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd339 : PolDataGoal 0x3303205d85d02e02d8 := polDataLeaf _ 8 0x153d43ff4d4fc3f547f7d4f53f0333ff0ccd33ccd334cf33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd340 : PolDataGoal 0x3303205e05d82e02d8 := polDataLeaf _ 8 0x1757d743cd1f3fd5f5d5f0cf473fff (by decide +kernel)
private theorem pd341 : PolDataGoal 0x3303205e05d02e02d8 := polDataJoin _ pd339 pd340 rfl
private theorem pd342 : PolDataGoal 0x3303205e05d02e02d0 := polDataJoin _ pd338 pd341 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd343 : PolDataGoal 0x3403305e05d02e02d0 := polDataLeaf _ 7 0x1557f55fff55ff (by decide +kernel)
private theorem pd344 : PolDataGoal 0x3403205e05d02e02d0 := polDataJoin _ pd342 pd343 rfl
private theorem pd345 : PolDataGoal 0x3403205e05c02e02d0 := polDataJoin _ pd335 pd344 rfl
private theorem pd346 : PolDataGoal 0x3403205e05c02e02c0 := polDataJoin _ pd330 pd345 rfl
private theorem pd347 : PolDataGoal 0x3403005e05c02e02c0 := polDataJoin _ pd315 pd346 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd348 : PolDataGoal 0x3103005e85e02c82c0 := polDataLeaf _ 8 0x11f0cf433f0f3473d4fc3cf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd349 : PolDataGoal 0x3103005f05e82c82c0 := polDataLeaf _ 8 0x15d4f53ff553d43fff5d334cfc0ccf3d74cd3f4cd33cff (by decide +kernel)
private theorem pd350 : PolDataGoal 0x3103005f05e02c82c0 := polDataJoin _ pd348 pd349 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd351 : PolDataGoal 0x3103005e85e02d02c8 := polDataLeaf _ 8 0x1334cf3343cd0f3ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd352 : PolDataGoal 0x3103005f05e82d02c8 := polDataLeaf _ 8 0x15f5d1f0cf433ff57473d4fff53d4fc0ccfcd4f50ff4cd33f0cff (by decide +kernel)
private theorem pd353 : PolDataGoal 0x3103005f05e02d02c8 := polDataJoin _ pd351 pd352 rfl
private theorem pd354 : PolDataGoal 0x3103005f05e02d02c0 := polDataJoin _ pd350 pd353 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd355 : PolDataGoal 0x3203105f05e02c82c0 := polDataLeaf _ 9 0x15f5d5f55fd57fd334cff57d743cd0f3fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd356 : PolDataGoal 0x3203105f05e02d02c8 := polDataLeaf _ 9 0x15f55fd57fd55fd57ff573d4fc3330ccff57d43f50ff5ccd733fff (by decide +kernel)
private theorem pd357 : PolDataGoal 0x3203105f05e02d02c0 := polDataJoin _ pd355 pd356 rfl
private theorem pd358 : PolDataGoal 0x3203005f05e02d02c0 := polDataJoin _ pd354 pd357 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd359 : PolDataGoal 0x3203006005f02d02c0 := polDataLeaf _ 8 0x17555fd57ffd557f7ff (by decide +kernel)
private theorem pd360 : PolDataGoal 0x3203006005e02d02c0 := polDataJoin _ pd358 pd359 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd361 : PolDataGoal 0x3103005e85e02d82d0 := polDataLeaf _ 8 0xccf335ccd733ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd362 : PolDataGoal 0x3103005f05e82d82d0 := polDataLeaf _ 8 0x15f51fd57fd334cff57d74cd0f3ff4d0cfccd1cf53f0f3f (by decide +kernel)
private theorem pd363 : PolDataGoal 0x3103005f05e02d82d0 := polDataJoin _ pd361 pd362 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd364 : PolDataGoal 0x3103005f05e02e02d8 := polDataLeaf _ 9 0x15f53d4fc0ccff57d4f50ff0ccd33ff4cd33ccd3343cf33f0333cf (by decide +kernel)
private theorem pd365 : PolDataGoal 0x3103005f05e02e02d0 := polDataJoin _ pd363 pd364 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd366 : PolDataGoal 0x3203105f05e02d82d0 := polDataLeaf _ 9 0x15f55fd57fd7573d4ff47cd5f0cfc3f5d43f50ffd5f5cf573f0fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd367 : PolDataGoal 0x3203105f05e02e02d8 := polDataLeaf _ 9 0x155fdf550fd57ffd557f7fd743cd5f0cff4cd33cf5d1cf573fd3343cf3ff (by decide +kernel)
private theorem pd368 : PolDataGoal 0x3203105f05e02e02d0 := polDataJoin _ pd366 pd367 rfl
private theorem pd369 : PolDataGoal 0x3203005f05e02e02d0 := polDataJoin _ pd365 pd368 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd370 : PolDataGoal 0x3203006005f02e02d0 := polDataLeaf _ 10 0x1757574d3fd5d4f53fffd5d54f53ff553d4fffff (by decide +kernel)
private theorem pd371 : PolDataGoal 0x3203006005e02e02d0 := polDataJoin _ pd369 pd370 rfl
private theorem pd372 : PolDataGoal 0x3203006005e02e02c0 := polDataJoin _ pd360 pd371 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd373 : PolDataGoal 0x3403206005e02e02c0 := polDataLeaf _ 7 0x1557f7f55ff (by decide +kernel)
private theorem pd374 : PolDataGoal 0x3403006005e02e02c0 := polDataJoin _ pd372 pd373 rfl
private theorem pd375 : PolDataGoal 0x3403006005c02e02c0 := polDataJoin _ pd347 pd374 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd376 : PolDataGoal 0x3203005e05c03002e0 := polDataLeaf _ 13 0x3330333ccf33133ccd334cf33ccd3343cf334d0cfc3cf33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd377 : PolDataGoal 0x3303205d05c02f02e0 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd378 : PolDataGoal 0x3403305d05c02f02e0 := polDataLeaf _ 9 0x15c3f54d3ff4d3ccd34f33f0cf54d3fd534ffd70f35d334cfcfc3334d3ccf3f (by decide +kernel)
private theorem pd379 : PolDataGoal 0x3403205d05c02f02e0 := polDataJoin _ pd377 pd378 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd380 : PolDataGoal 0x3303205e05d02e82e0 := polDataLeaf _ 9 0x1757d4f53f4cd33fd5f5d334cfff5d353fd334f3d53d4ff4d3cfc3330333ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd381 : PolDataGoal 0x3303205e05d02f02e8 := polDataLeaf _ 8 0x1757d34f3d5f53d4fc3ff5d34fc33d74d3f133cfc3f (by decide +kernel)
private theorem pd382 : PolDataGoal 0x3303205e05d02f02e0 := polDataJoin _ pd380 pd381 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd383 : PolDataGoal 0x3403305e05d02f02e0 := polDataLeaf _ 7 0x1557f55fff555fd57fff (by decide +kernel)
private theorem pd384 : PolDataGoal 0x3403205e05d02f02e0 := polDataJoin _ pd382 pd383 rfl
private theorem pd385 : PolDataGoal 0x3403205e05c02f02e0 := polDataJoin _ pd379 pd384 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd386 : PolDataGoal 0x3403205d05c03002f0 := polDataLeaf _ 9 0x13433f0f3573d5cfc33313ccfcf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd387 : PolDataGoal 0x3303205e05d03002f0 := polDataLeaf _ 8 0x157f55ff44fcd4df0cff1ccd733cf55fdd5f4d3cf57d34f3fd7335c3cf3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd388 : PolDataGoal 0x3403305e05d03002f0 := polDataLeaf _ 7 0x15d4f50fff555fd57fff (by decide +kernel)
private theorem pd389 : PolDataGoal 0x3403205e05d03002f0 := polDataJoin _ pd387 pd388 rfl
private theorem pd390 : PolDataGoal 0x3403205e05c03002f0 := polDataJoin _ pd386 pd389 rfl
private theorem pd391 : PolDataGoal 0x3403205e05c03002e0 := polDataJoin _ pd385 pd390 rfl
private theorem pd392 : PolDataGoal 0x3403005e05c03002e0 := polDataJoin _ pd376 pd391 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd393 : PolDataGoal 0x3103005f05e02e82e0 := polDataLeaf _ 9 0x153d4ff4d3cf54f53fd0cf53f0ff0ccd334cf33f0cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd394 : PolDataGoal 0x3103005f05e02f02e8 := polDataLeaf _ 8 0x174d3f4cd33cf5353fd34f3f0f3 (by decide +kernel)
private theorem pd395 : PolDataGoal 0x3103005f05e02f02e0 := polDataJoin _ pd393 pd394 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd396 : PolDataGoal 0x3203105f05e02e82e0 := polDataLeaf _ 9 0x155fd57ff5753d4ffd54f53ffd43f74cd33f0cf5d3343cfc3331ccf3ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd397 : PolDataGoal 0x3203105f05e02f02e8 := polDataLeaf _ 8 0x155fd57ff574d3fd5d353ffd4f53f0f353d4fc4cfcff (by decide +kernel)
private theorem pd398 : PolDataGoal 0x3203105f05e02f02e0 := polDataJoin _ pd396 pd397 rfl
private theorem pd399 : PolDataGoal 0x3203005f05e02f02e0 := polDataJoin _ pd395 pd398 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd400 : PolDataGoal 0x3203006005f02f02e0 := polDataLeaf _ 10 0x1757d757d70fd5f5c4cfffd5d5f5d334ff574d3ffff (by decide +kernel)
private theorem pd401 : PolDataGoal 0x3203006005e02f02e0 := polDataJoin _ pd399 pd400 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd402 : PolDataGoal 0x3103005f05e03002f0 := polDataLeaf _ 8 0x17335c3cf335c4fcd74d3f0cfc3cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd403 : PolDataGoal 0x3203105f05e03002f0 := polDataLeaf _ 8 0x1755fd57ff57d73d5cfc33313ccff557f55ffd5c3f574d3ff4d3ccd34f33ff (by decide +kernel)
private theorem pd404 : PolDataGoal 0x3203005f05e03002f0 := polDataJoin _ pd402 pd403 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd405 : PolDataGoal 0x3203006005f03002f0 := polDataLeaf _ 9 0x1757d757c33d5f4d3cffd5f5d5f4dcf57d73fff (by decide +kernel)
private theorem pd406 : PolDataGoal 0x3203006005e03002f0 := polDataJoin _ pd404 pd405 rfl
private theorem pd407 : PolDataGoal 0x3203006005e03002e0 := polDataJoin _ pd401 pd406 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd408 : PolDataGoal 0x3403206005e03002e0 := polDataLeaf _ 7 0x1557f55fff555fd57fff (by decide +kernel)
private theorem pd409 : PolDataGoal 0x3403006005e03002e0 := polDataJoin _ pd407 pd408 rfl
private theorem pd410 : PolDataGoal 0x3403006005c03002e0 := polDataJoin _ pd392 pd409 rfl
private theorem pd411 : PolDataGoal 0x3403006005c03002c0 := polDataJoin _ pd375 pd410 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd412 : PolDataGoal 0x3803406005c02e02c0 := polDataLeaf _ 13 0x15f5d5f5d5d5c3f574d3fff5754d3fd534fffff57555fd57ffd557f7ffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd413 : PolDataGoal 0x3603405e05c02f02e0 := polDataLeaf _ 9 0x15f5d5f5d5f0cf57c73ff57d757d73d5f5cffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd414 : PolDataGoal 0x3603405e05c03002f0 := polDataLeaf _ 9 0x15f5d5f5d334cff57d74cd1f3fff (by decide +kernel)
private theorem pd415 : PolDataGoal 0x3603405e05c03002e0 := polDataJoin _ pd413 pd414 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd416 : PolDataGoal 0x3803605e05c03002e0 := polDataLeaf _ 1 0x17 (by decide +kernel)
private theorem pd417 : PolDataGoal 0x3803405e05c03002e0 := polDataJoin _ pd415 pd416 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd418 : PolDataGoal 0x3803406005e03002e0 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd419 : PolDataGoal 0x3803406005c03002e0 := polDataJoin _ pd417 pd418 rfl
private theorem pd420 : PolDataGoal 0x3803406005c03002c0 := polDataJoin _ pd412 pd419 rfl
private theorem pd421 : PolDataGoal 0x3803006005c03002c0 := polDataJoin _ pd411 pd420 rfl
private theorem pd422 : PolDataGoal 0x3803006005803002c0 := polDataJoin _ pd298 pd421 rfl
private theorem pd423 : PolDataGoal 0x380300600580300280 := polDataJoin _ pd275 pd422 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd424 : PolDataGoal 0x3c03805c05802a0280 := polDataLeaf _ 9 0x15f55fdd5f55fdd5f357c33ff57433d4ffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd425 : PolDataGoal 0x3a03805a05802b02a0 := polDataLeaf _ 7 0x155fdf5713fd5d37fd70f35c4fcff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd426 : PolDataGoal 0x3a03805a05802c02b0 := polDataLeaf _ 8 0x17553dfd57ff57d34f3d5f4d3c3fd34f334d3ccff (by decide +kernel)
private theorem pd427 : PolDataGoal 0x3a03805a05802c02a0 := polDataJoin _ pd425 pd426 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd428 : PolDataGoal 0x3c03a05a05802c02a0 := polDataLeaf _ 7 0x15d57f55fff55ff (by decide +kernel)
private theorem pd429 : PolDataGoal 0x3c03805a05802c02a0 := polDataJoin _ pd427 pd428 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd430 : PolDataGoal 0x3c03805c05a02c02a0 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd431 : PolDataGoal 0x3c03805c05802c02a0 := polDataJoin _ pd429 pd430 rfl
private theorem pd432 : PolDataGoal 0x3c03805c05802c0280 := polDataJoin _ pd424 pd431 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd433 : PolDataGoal 0x4003c05c05802c0280 := polDataLeaf _ 4 0x157f7 (by decide +kernel)
private theorem pd434 : PolDataGoal 0x4003805c05802c0280 := polDataJoin _ pd432 pd433 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd435 : PolDataGoal 0x4003806005c02c0280 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd436 : PolDataGoal 0x4003806005802c0280 := polDataJoin _ pd434 pd435 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd437 : PolDataGoal 0x3a03805a05802d02c0 := polDataLeaf _ 8 0x17574d3fd5d34fff5d34fc33d74d4ff4cd3cfc133ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd438 : PolDataGoal 0x3a03805a05802e02d0 := polDataLeaf _ 8 0x157f55ff57d34f0fd5f53d4fc4cfff4d4fc4cfcd74cd3f3c3f (by decide +kernel)
private theorem pd439 : PolDataGoal 0x3a03805a05802e02c0 := polDataJoin _ pd437 pd438 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd440 : PolDataGoal 0x3c03a05a05802e02c0 := polDataLeaf _ 9 0x15f5d5f53dc4cff574d3fff57574d3fd54f7fff (by decide +kernel)
private theorem pd441 : PolDataGoal 0x3c03805a05802e02c0 := polDataJoin _ pd439 pd440 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd442 : PolDataGoal 0x3c03805c05a02e02c0 := polDataLeaf _ 5 0x1755fdf (by decide +kernel)
private theorem pd443 : PolDataGoal 0x3c03805c05802e02c0 := polDataJoin _ pd441 pd442 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd444 : PolDataGoal 0x3a03805a05802f02e0 := polDataLeaf _ 7 0x157f55ff5d37c4f3d5f4d3cff4d3ccd34f33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd445 : PolDataGoal 0x3a03805a05803002f0 := polDataLeaf _ 7 0x15c4ff574dff5c4fcd74d3f3f0333cf (by decide +kernel)
private theorem pd446 : PolDataGoal 0x3a03805a05803002e0 := polDataJoin _ pd444 pd445 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd447 : PolDataGoal 0x3c03a05a05803002e0 := polDataLeaf _ 8 0x15f55fd57fd5f357c33ff57d57f55ff57d34f3d5f4d3cfff (by decide +kernel)
private theorem pd448 : PolDataGoal 0x3c03805a05803002e0 := polDataJoin _ pd446 pd447 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd449 : PolDataGoal 0x3c03805c05a03002e0 := polDataLeaf _ 5 0x1755fd57ff (by decide +kernel)
private theorem pd450 : PolDataGoal 0x3c03805c05803002e0 := polDataJoin _ pd448 pd449 rfl
private theorem pd451 : PolDataGoal 0x3c03805c05803002c0 := polDataJoin _ pd443 pd450 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd452 : PolDataGoal 0x4003c05c05803002c0 := polDataLeaf _ 7 0x15d57f55fff55ff (by decide +kernel)
private theorem pd453 : PolDataGoal 0x4003805c05803002c0 := polDataJoin _ pd451 pd452 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd454 : PolDataGoal 0x4003806005c03002c0 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd455 : PolDataGoal 0x4003806005803002c0 := polDataJoin _ pd453 pd454 rfl
private theorem pd456 : PolDataGoal 0x400380600580300280 := polDataJoin _ pd436 pd455 rfl
private theorem pd457 : PolDataGoal 0x400300600580300280 := polDataJoin _ pd423 pd456 rfl
private theorem pd458 : PolDataGoal 0x400300600500300280 := polDataJoin _ pd188 pd457 rfl
private theorem pd459 : PolDataGoal 0x400300600500300200 := polDataJoin _ pd159 pd458 rfl
private theorem pd460 : PolDataGoal 0x400200600500300200 := polDataJoin _ pd132 pd459 rfl
private theorem pd461 : PolDataGoal 0x400200600400300200 := polDataJoin _ pd63 pd460 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd462 : PolDataGoal 0x400200500400400300 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd463 : PolDataGoal 0x300200600500400300 := polDataLeaf _ 18 0x3330ccc0333ccf3313ccd34f33ccd353f3353d4fc3cf33ccf33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd464 : PolDataGoal 0x380300580500380300 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd465 : PolDataGoal 0x400380580500340300 := polDataLeaf _ 12 0x13473f134f33f357d73d5f5d34ffd34f0f353d43fd3343cfcfcf0333f3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd466 : PolDataGoal 0x400380580500380340 := polDataLeaf _ 7 0x4d3ccf33 (by decide +kernel)
private theorem pd467 : PolDataGoal 0x400380580500380300 := polDataJoin _ pd465 pd466 rfl
private theorem pd468 : PolDataGoal 0x400300580500380300 := polDataJoin _ pd464 pd467 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd469 : PolDataGoal 0x3403005c0580340300 := polDataLeaf _ 1 0x3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd470 : PolDataGoal 0x3803405c0580320300 := polDataLeaf _ 10 0x15f4d3cf57d0cf573f0733ff4cd33ccd1f3534fc33f0f3f0cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd471 : PolDataGoal 0x3803405c0580340320 := polDataLeaf _ 7 0x15f357c4f3f0333f3 (by decide +kernel)
private theorem pd472 : PolDataGoal 0x3803405c0580340300 := polDataJoin _ pd470 pd471 rfl
private theorem pd473 : PolDataGoal 0x3803005c0580340300 := polDataJoin _ pd469 pd472 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd474 : PolDataGoal 0x3203005e05c0320300 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd475 : PolDataGoal 0x3403205e05c0310300 := polDataLeaf _ 9 0x1534ff5753d4fff54fd334cfcd43f55ff4cd33f0333cff4d3ccd34f33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd476 : PolDataGoal 0x3403205e05c0320310 := polDataLeaf _ 7 0x143f54d3ff5ccd70f3f0333cf (by decide +kernel)
private theorem pd477 : PolDataGoal 0x3403205e05c0320300 := polDataJoin _ pd475 pd476 rfl
private theorem pd478 : PolDataGoal 0x3403005e05c0320300 := polDataJoin _ pd474 pd477 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd479 : PolDataGoal 0x3203005f05e0310300 := polDataLeaf _ 8 0x153d4ff4d3cf5d4f50ffd0cf57c73f0ff0ccc7335ccf33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd480 : PolDataGoal 0x3203006005f0310300 := polDataLeaf _ 8 0x1757d74cd33fd5f5d3343cfff (by decide +kernel)
private theorem pd481 : PolDataGoal 0x3203006005e0310300 := polDataJoin _ pd479 pd480 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd482 : PolDataGoal 0x3203006005e0320310 := polDataLeaf _ 8 0x17573d5f5c4cfff534fc33d4d3f4d3cfc3f (by decide +kernel)
private theorem pd483 : PolDataGoal 0x3203006005e0320300 := polDataJoin _ pd481 pd482 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd484 : PolDataGoal 0x3403206005e0320300 := polDataLeaf _ 7 0x1557f55fff555fd57fff (by decide +kernel)
private theorem pd485 : PolDataGoal 0x3403006005e0320300 := polDataJoin _ pd483 pd484 rfl
private theorem pd486 : PolDataGoal 0x3403006005c0320300 := polDataJoin _ pd478 pd485 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd487 : PolDataGoal 0x3403006005c0340320 := polDataLeaf _ 10 0x157f5557fff5d34fd334cf3d7473d5cff4cd13f3cff4d3ccd4f53f0733f3cf (by decide +kernel)
private theorem pd488 : PolDataGoal 0x3403006005c0340300 := polDataJoin _ pd486 pd487 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd489 : PolDataGoal 0x3803406005c0340300 := polDataLeaf _ 10 0x15f5d5c4ff57d74d3fff57d757d757c33d5f5cffd5f5d5f5cf57d70fffff (by decide +kernel)
private theorem pd490 : PolDataGoal 0x3803006005c0340300 := polDataJoin _ pd488 pd489 rfl
private theorem pd491 : PolDataGoal 0x380300600580340300 := polDataJoin _ pd473 pd490 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd492 : PolDataGoal 0x3803005c0580380340 := polDataLeaf _ 8 0x3335ccd0f3ccf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd493 : PolDataGoal 0x3403006005c0360340 := polDataLeaf _ 8 0x15d334ff54d4fff4d4fc3cd74cd3f0cff1334f33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd494 : PolDataGoal 0x3403006005c0380360 := polDataLeaf _ 7 0x14df13cf57d370ff0ccd34f33f3 (by decide +kernel)
private theorem pd495 : PolDataGoal 0x3403006005c0380340 := polDataJoin _ pd493 pd494 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd496 : PolDataGoal 0x3803406005c0380340 := polDataLeaf _ 8 0x155fdf50fd57fd7335c4fcff57d7537c4f3d5f4dcfff (by decide +kernel)
private theorem pd497 : PolDataGoal 0x3803006005c0380340 := polDataJoin _ pd495 pd496 rfl
private theorem pd498 : PolDataGoal 0x380300600580380340 := polDataJoin _ pd492 pd497 rfl
private theorem pd499 : PolDataGoal 0x380300600580380300 := polDataJoin _ pd491 pd498 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd500 : PolDataGoal 0x3c03805a0580320300 := polDataLeaf _ 8 0x15f4d4fc0ccff57d4f50ff5ccd70f3ff4d3c3cd5cf573f1ccd733f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd501 : PolDataGoal 0x3c03805c05a0320300 := polDataLeaf _ 5 0x1755fd57ff (by decide +kernel)
private theorem pd502 : PolDataGoal 0x3c03805c0580320300 := polDataJoin _ pd500 pd501 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd503 : PolDataGoal 0x3c03805c0580340320 := polDataLeaf _ 7 0x1755fd57ff57cd5f4d3cfc4d3ccff (by decide +kernel)
private theorem pd504 : PolDataGoal 0x3c03805c0580340300 := polDataJoin _ pd502 pd503 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd505 : PolDataGoal 0x4003c05c0580340300 := polDataLeaf _ 7 0x15d57f55fff5755fd57fff (by decide +kernel)
private theorem pd506 : PolDataGoal 0x4003805c0580340300 := polDataJoin _ pd504 pd505 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd507 : PolDataGoal 0x4003806005c0340300 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd508 : PolDataGoal 0x400380600580340300 := polDataJoin _ pd506 pd507 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd509 : PolDataGoal 0x400380600580380340 := polDataLeaf _ 9 0x15f54dfd57fd47f747cd3f0cf5d4f51ffd347cf3ff (by decide +kernel)
private theorem pd510 : PolDataGoal 0x400380600580380300 := polDataJoin _ pd508 pd509 rfl
private theorem pd511 : PolDataGoal 0x400300600580380300 := polDataJoin _ pd499 pd510 rfl
private theorem pd512 : PolDataGoal 0x400300600500380300 := polDataJoin _ pd468 pd511 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd513 : PolDataGoal 0x400300580500400380 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd514 : PolDataGoal 0x3803005c05803c0380 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd515 : PolDataGoal 0x3403006005c03c0380 := polDataLeaf _ 8 0xccf334dccd13f3ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd516 : PolDataGoal 0x3803406005c03a0380 := polDataLeaf _ 7 0x175370fd537ff5c4fcd5f13cfc0ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd517 : PolDataGoal 0x3803406005c03c03a0 := polDataLeaf _ 8 0x15f53dd334ff54dff4d4fc4cfcd74df13cff1334f33cf (by decide +kernel)
private theorem pd518 : PolDataGoal 0x3803406005c03c0380 := polDataJoin _ pd516 pd517 rfl
private theorem pd519 : PolDataGoal 0x3803006005c03c0380 := polDataJoin _ pd515 pd518 rfl
private theorem pd520 : PolDataGoal 0x3803006005803c0380 := polDataJoin _ pd514 pd519 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd521 : PolDataGoal 0x3803006005804003c0 := polDataLeaf _ 12 0x4cd3ccf3353dd3347cfcd753df4cd3cfc0ccd33ccfcf33 (by decide +kernel)
private theorem pd522 : PolDataGoal 0x380300600580400380 := polDataJoin _ pd520 pd521 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd523 : PolDataGoal 0x4003805c05803c0380 := polDataLeaf _ 9 0x1757cd4ff133cf547f7d37133ff13733ccd4df3473f0733f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd524 : PolDataGoal 0x4003806005c03c0380 := polDataLeaf _ 10 0x157f757d534ff55ff5d334fcd5f4d3cffd5d5d34ff55ffff (by decide +kernel)
private theorem pd525 : PolDataGoal 0x4003806005803c0380 := polDataJoin _ pd523 pd524 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd526 : PolDataGoal 0x4003805c05804003c0 := polDataLeaf _ 8 0x4cf3357cd4fc5ccfcf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd527 : PolDataGoal 0x3c03806005c03e03c0 := polDataLeaf _ 8 0x1754f74cd3fd54f7ff5d34fcd5f4dcfc4d3ccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd528 : PolDataGoal 0x3c03806005c04003e0 := polDataLeaf _ 8 0x15d34ff55ff5d334fcd53df4cd3cff134f33cf (by decide +kernel)
private theorem pd529 : PolDataGoal 0x3c03806005c04003c0 := polDataJoin _ pd527 pd528 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd530 : PolDataGoal 0x4003c06005c04003c0 := polDataLeaf _ 8 0x15f55fdd4df3573ff554dfdff (by decide +kernel)
private theorem pd531 : PolDataGoal 0x4003806005c04003c0 := polDataJoin _ pd529 pd530 rfl
private theorem pd532 : PolDataGoal 0x4003806005804003c0 := polDataJoin _ pd526 pd531 rfl
private theorem pd533 : PolDataGoal 0x400380600580400380 := polDataJoin _ pd525 pd532 rfl
private theorem pd534 : PolDataGoal 0x400300600580400380 := polDataJoin _ pd522 pd533 rfl
private theorem pd535 : PolDataGoal 0x400300600500400380 := polDataJoin _ pd513 pd534 rfl
private theorem pd536 : PolDataGoal 0x400300600500400300 := polDataJoin _ pd512 pd535 rfl
private theorem pd537 : PolDataGoal 0x400200600500400300 := polDataJoin _ pd463 pd536 rfl
private theorem pd538 : PolDataGoal 0x400200600400400300 := polDataJoin _ pd462 pd537 rfl
private theorem pd539 : PolDataGoal 0x400200600400400200 := polDataJoin _ pd461 pd538 rfl
private theorem pd540 : PolDataGoal 0x400000600400400200 := polDataJoin _ pd62 pd539 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd541 : PolDataGoal 0x200000800600400200 := polDataLeaf _ 9 0x14f53f30ccd334cf33cf50fdc3d334cf334d3cc33f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd542 : PolDataGoal 0x280200680600280200 := polDataLeaf _ 8 0x113cf573f0f0cf53dc3c33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd543 : PolDataGoal 0x300280680600240200 := polDataLeaf _ 7 0x155fdd5f4d3cf573ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd544 : PolDataGoal 0x300280680600280240 := polDataLeaf _ 11 0x155fdf5757d4f73d5cffd54f7fd4f7133f0cf5d34fd334cf3ff (by decide +kernel)
private theorem pd545 : PolDataGoal 0x300280680600280200 := polDataJoin _ pd543 pd544 rfl
private theorem pd546 : PolDataGoal 0x300200680600280200 := polDataJoin _ pd542 pd545 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd547 : PolDataGoal 0x300200700680280200 := polDataLeaf _ 5 0x1755fdf (by decide +kernel)
private theorem pd548 : PolDataGoal 0x300200700600280200 := polDataJoin _ pd546 pd547 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd549 : PolDataGoal 0x280200680600300280 := polDataLeaf _ 7 0x170f0cf5c3c33f3343c33d0f0cfccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd550 : PolDataGoal 0x2c02806406002c0280 := polDataLeaf _ 9 0x15f53d4fcf57d4f73f0f0cf573d5cfc3c33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd551 : PolDataGoal 0x3002c06406002a0280 := polDataLeaf _ 9 0x15f555fdfd57fd7433d4ff43c33d0f0cfcf54f7d0cf53f3ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd552 : PolDataGoal 0x2e02c06206002c02a0 := polDataLeaf _ 9 0x157f55ff43c33d0f0cff53d4fccd4f70f3cf5d0f0cf433fd70f35c3c33f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd553 : PolDataGoal 0x3002e06206002c02a0 := polDataLeaf _ 10 0x15d5d0f34ff57433d4ffff57553d4ffd57fff (by decide +kernel)
private theorem pd554 : PolDataGoal 0x3002c06206002c02a0 := polDataJoin _ pd552 pd553 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd555 : PolDataGoal 0x3002c06406202c02a0 := polDataLeaf _ 5 0x155fdf (by decide +kernel)
private theorem pd556 : PolDataGoal 0x3002c06406002c02a0 := polDataJoin _ pd554 pd555 rfl
private theorem pd557 : PolDataGoal 0x3002c06406002c0280 := polDataJoin _ pd551 pd556 rfl
private theorem pd558 : PolDataGoal 0x3002806406002c0280 := polDataJoin _ pd550 pd557 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd559 : PolDataGoal 0x3002806806402c0280 := polDataLeaf _ 7 0x175753d4ffd57ff (by decide +kernel)
private theorem pd560 : PolDataGoal 0x3002806806002c0280 := polDataJoin _ pd558 pd559 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd561 : PolDataGoal 0x2c02806406003002c0 := polDataLeaf _ 10 0x174d3f4cd33cf5d34fd334cf3f0f0cf54f53fd0f3433f3d5f433d0cfcfc3c33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd562 : PolDataGoal 0x2e02c06206002d02c0 := polDataLeaf _ 9 0x154f53ff55ff5c3cd0f0cff4d3ccd0cf53f33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd563 : PolDataGoal 0x2e02c06206002e02d0 := polDataLeaf _ 8 0x15d34ff574d4fff5ccd733f4cd33ccd334cf33cf (by decide +kernel)
private theorem pd564 : PolDataGoal 0x2e02c06206002e02c0 := polDataJoin _ pd562 pd563 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd565 : PolDataGoal 0x3002e06206002d02c0 := polDataLeaf _ 9 0x15f55fdd5f55fd57fd7334cff57d57f74cd33fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd566 : PolDataGoal 0x3002e06206002e02d0 := polDataLeaf _ 10 0x15f55fd57fd51fd57ff573d5c3fc3330ccff57d43f513ff5ccd733fff (by decide +kernel)
private theorem pd567 : PolDataGoal 0x3002e06206002e02c0 := polDataJoin _ pd565 pd566 rfl
private theorem pd568 : PolDataGoal 0x3002c06206002e02c0 := polDataJoin _ pd564 pd567 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd569 : PolDataGoal 0x3002c06406202e02c0 := polDataLeaf _ 5 0x1755fd57ff (by decide +kernel)
private theorem pd570 : PolDataGoal 0x3002c06406002e02c0 := polDataJoin _ pd568 pd569 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd571 : PolDataGoal 0x2e02c06206002f02e0 := polDataLeaf _ 8 0x15d34ff574d3ff4dccd733f133ccd334cf33cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd572 : PolDataGoal 0x2e02c06206003002f0 := polDataLeaf _ 7 0x15c3f5713ff0ccd34f33f0333cf (by decide +kernel)
private theorem pd573 : PolDataGoal 0x2e02c06206003002e0 := polDataJoin _ pd571 pd572 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd574 : PolDataGoal 0x3002e06206002f02e0 := polDataLeaf _ 9 0x15f55fd57fd753d4ff57c33d5f5cfc3f54f50ffd5cf573f0fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd575 : PolDataGoal 0x3002e06206003002f0 := polDataLeaf _ 9 0x15f55fd57fd74d4ff4cd33cf5d4f53fd0f343cf3ff (by decide +kernel)
private theorem pd576 : PolDataGoal 0x3002e06206003002e0 := polDataJoin _ pd574 pd575 rfl
private theorem pd577 : PolDataGoal 0x3002c06206003002e0 := polDataJoin _ pd573 pd576 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd578 : PolDataGoal 0x3002c06406203002e0 := polDataLeaf _ 8 0x17555fd57ffd557f7ff (by decide +kernel)
private theorem pd579 : PolDataGoal 0x3002c06406003002e0 := polDataJoin _ pd577 pd578 rfl
private theorem pd580 : PolDataGoal 0x3002c06406003002c0 := polDataJoin _ pd570 pd579 rfl
private theorem pd581 : PolDataGoal 0x3002806406003002c0 := polDataJoin _ pd561 pd580 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd582 : PolDataGoal 0x3002806806403002c0 := polDataLeaf _ 8 0x1757573d5cffd5d5cf53fff (by decide +kernel)
private theorem pd583 : PolDataGoal 0x3002806806003002c0 := polDataJoin _ pd581 pd582 rfl
private theorem pd584 : PolDataGoal 0x300280680600300280 := polDataJoin _ pd560 pd583 rfl
private theorem pd585 : PolDataGoal 0x300200680600300280 := polDataJoin _ pd549 pd584 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd586 : PolDataGoal 0x300200700680300280 := polDataLeaf _ 6 0x17574d3fd5d34fff (by decide +kernel)
private theorem pd587 : PolDataGoal 0x300200700600300280 := polDataJoin _ pd585 pd586 rfl
private theorem pd588 : PolDataGoal 0x300200700600300200 := polDataJoin _ pd548 pd587 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd589 : PolDataGoal 0x400300700600300200 := polDataLeaf _ 13 0x15d5d557f55fff55fff555fd57ffff555fdff (by decide +kernel)
private theorem pd590 : PolDataGoal 0x400200700600300200 := polDataJoin _ pd588 pd589 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd591 : PolDataGoal 0x400200800700300200 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd592 : PolDataGoal 0x400200800600300200 := polDataJoin _ pd590 pd591 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd593 : PolDataGoal 0x280200680600380300 := polDataLeaf _ 7 0x7334cf335ccd730cfccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd594 : PolDataGoal 0x2c0280640600340300 := polDataLeaf _ 9 0x13343cf335c4fc33d74d3f4cd33cfc3cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd595 : PolDataGoal 0x2e02c0620600320300 := polDataLeaf _ 7 0x10cf573f0f3573d5cfc0ccfc33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd596 : PolDataGoal 0x3002e0620600320300 := polDataLeaf _ 9 0x15f55fd57fd335c3cff57d57f55ff5d34fc33d74d3f4cd33cfff (by decide +kernel)
private theorem pd597 : PolDataGoal 0x3002c0620600320300 := polDataJoin _ pd595 pd596 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd598 : PolDataGoal 0x3002c0640620320300 := polDataLeaf _ 8 0x17554ffd543f50ffff (by decide +kernel)
private theorem pd599 : PolDataGoal 0x3002c0640600320300 := polDataJoin _ pd597 pd598 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd600 : PolDataGoal 0x3002c0640600340320 := polDataLeaf _ 9 0x1755fd57ff57d53f0fd5f50fd47fd334cffd34f334d3ccff (by decide +kernel)
private theorem pd601 : PolDataGoal 0x3002c0640600340300 := polDataJoin _ pd599 pd600 rfl
private theorem pd602 : PolDataGoal 0x300280640600340300 := polDataJoin _ pd594 pd601 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd603 : PolDataGoal 0x300280680640340300 := polDataLeaf _ 8 0x17574d0cffd5d5cf573fff (by decide +kernel)
private theorem pd604 : PolDataGoal 0x300280680600340300 := polDataJoin _ pd602 pd603 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd605 : PolDataGoal 0x2c0280640600380340 := polDataLeaf _ 7 0x3330ccd33ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd606 : PolDataGoal 0x3002c0640600380340 := polDataLeaf _ 8 0x17433d5cff5ccd713f3cf5d43f51ffd4df4d3cf57d34f3f0333ff (by decide +kernel)
private theorem pd607 : PolDataGoal 0x300280640600380340 := polDataJoin _ pd605 pd606 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd608 : PolDataGoal 0x300280680640380340 := polDataLeaf _ 6 0x175713fd5d34fff (by decide +kernel)
private theorem pd609 : PolDataGoal 0x300280680600380340 := polDataJoin _ pd607 pd608 rfl
private theorem pd610 : PolDataGoal 0x300280680600380300 := polDataJoin _ pd604 pd609 rfl
private theorem pd611 : PolDataGoal 0x300200680600380300 := polDataJoin _ pd593 pd610 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd612 : PolDataGoal 0x300200700680380300 := polDataLeaf _ 6 0x17574d3fd5d34fff (by decide +kernel)
private theorem pd613 : PolDataGoal 0x300200700600380300 := polDataJoin _ pd611 pd612 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd614 : PolDataGoal 0x280200680600400380 := polDataLeaf _ 4 0xccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd615 : PolDataGoal 0x3002806806003c0380 := polDataLeaf _ 10 0x157f757c4f3d4d4fcff4d4fc3cd43f55ff4cd33f04f33cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd616 : PolDataGoal 0x3002806806004003c0 := polDataLeaf _ 9 0x15f4d4fc4cff574d4fff1ccd70f3f03335ccf33cf (by decide +kernel)
private theorem pd617 : PolDataGoal 0x300280680600400380 := polDataJoin _ pd615 pd616 rfl
private theorem pd618 : PolDataGoal 0x300200680600400380 := polDataJoin _ pd614 pd617 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd619 : PolDataGoal 0x300200700680400380 := polDataLeaf _ 7 0x157f75353f3d5c3ff (by decide +kernel)
private theorem pd620 : PolDataGoal 0x300200700600400380 := polDataJoin _ pd618 pd619 rfl
private theorem pd621 : PolDataGoal 0x300200700600400300 := polDataJoin _ pd613 pd620 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd622 : PolDataGoal 0x400300700600380300 := polDataLeaf _ 13 0x15d5d5d5d34ff54dfff555fdfff5755fd557f55ffffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd623 : PolDataGoal 0x3803006806003c0380 := polDataLeaf _ 11 0x1555fdfdd55fdf57d353f3d5d34ffd34f335c4fcff557f757c73d5cffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd624 : PolDataGoal 0x3403006406003e03c0 := polDataLeaf _ 8 0x157f757d34f3d5c4fff4d4fc3cd74d3f133cfc3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd625 : PolDataGoal 0x3403006406004003e0 := polDataLeaf _ 8 0x14dc3f574d3ff4dccd71f3f04cf33cf (by decide +kernel)
private theorem pd626 : PolDataGoal 0x3403006406004003c0 := polDataJoin _ pd624 pd625 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd627 : PolDataGoal 0x3803406406003e03c0 := polDataLeaf _ 9 0x155fdd5f433d4fc4cff574d4ffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd628 : PolDataGoal 0x3803406406004003e0 := polDataLeaf _ 8 0x155fdf57d4f74cd3fd5d4f7fd3713f35d353fd334cf3ff (by decide +kernel)
private theorem pd629 : PolDataGoal 0x3803406406004003c0 := polDataJoin _ pd627 pd628 rfl
private theorem pd630 : PolDataGoal 0x3803006406004003c0 := polDataJoin _ pd626 pd629 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd631 : PolDataGoal 0x3803006806404003c0 := polDataLeaf _ 5 0x155fdf (by decide +kernel)
private theorem pd632 : PolDataGoal 0x3803006806004003c0 := polDataJoin _ pd630 pd631 rfl
private theorem pd633 : PolDataGoal 0x380300680600400380 := polDataJoin _ pd623 pd632 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd634 : PolDataGoal 0x400380680600400380 := polDataLeaf _ 7 0x1557f7f7 (by decide +kernel)
private theorem pd635 : PolDataGoal 0x400300680600400380 := polDataJoin _ pd633 pd634 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd636 : PolDataGoal 0x400300700680400380 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd637 : PolDataGoal 0x400300700600400380 := polDataJoin _ pd635 pd636 rfl
private theorem pd638 : PolDataGoal 0x400300700600400300 := polDataJoin _ pd622 pd637 rfl
private theorem pd639 : PolDataGoal 0x400200700600400300 := polDataJoin _ pd621 pd638 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd640 : PolDataGoal 0x400200800700400300 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd641 : PolDataGoal 0x400200800600400300 := polDataJoin _ pd639 pd640 rfl
private theorem pd642 : PolDataGoal 0x400200800600400200 := polDataJoin _ pd592 pd641 rfl
private theorem pd643 : PolDataGoal 0x400000800600400200 := polDataJoin _ pd541 pd642 rfl
private theorem pd644 : PolDataGoal 0x400000800400400200 := polDataJoin _ pd540 pd643 rfl
private theorem pd645 : PolDataGoal 0x400000800400400000 := polDataJoin _ pd61 pd644 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd646 : PolDataGoal 0x600400600400100000 := polDataLeaf _ 0 0x1 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd647 : PolDataGoal 0x500400500400200100 := polDataLeaf _ 10 0x154f7f75d0f34fd334f3d5f5cff573d4fc4cfc33d4df1cfc3f57d4f73f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd648 : PolDataGoal 0x600500500400200100 := polDataLeaf _ 10 0x15d5f5d1f353ff55fff7 (by decide +kernel)
private theorem pd649 : PolDataGoal 0x600400500400200100 := polDataJoin _ pd647 pd648 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd650 : PolDataGoal 0x600400600500200100 := polDataLeaf _ 8 0x1555fdfdf (by decide +kernel)
private theorem pd651 : PolDataGoal 0x600400600400200100 := polDataJoin _ pd649 pd650 rfl
private theorem pd652 : PolDataGoal 0x600400600400200000 := polDataJoin _ pd646 pd651 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd653 : PolDataGoal 0x800600600400200000 := polDataLeaf _ 1 0x17 (by decide +kernel)
private theorem pd654 : PolDataGoal 0x800400600400200000 := polDataJoin _ pd652 pd653 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd655 : PolDataGoal 0x800400800600200000 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd656 : PolDataGoal 0x800400800400200000 := polDataJoin _ pd654 pd655 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd657 : PolDataGoal 0x500400480400280200 := polDataLeaf _ 11 0x733ccf3343cd4fc3cd74d3f13cfc3cf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd658 : PolDataGoal 0x480400500480280200 := polDataLeaf _ 9 0x134f0f35d334fc33f0f354f7d370fd47fc4f334dc3cfc33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd659 : PolDataGoal 0x500480500480240200 := polDataLeaf _ 8 0x15f553dfdd713f13cf5373ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd660 : PolDataGoal 0x5004804c0480280240 := polDataLeaf _ 8 0x1747c33d4ff5ccd5f1cfcf57d43f71ccd33ff0333ccd3353f33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd661 : PolDataGoal 0x5004805004c0280240 := polDataLeaf _ 7 0x1757d4f713fd537ff (by decide +kernel)
private theorem pd662 : PolDataGoal 0x500480500480280240 := polDataJoin _ pd660 pd661 rfl
private theorem pd663 : PolDataGoal 0x500480500480280200 := polDataJoin _ pd659 pd662 rfl
private theorem pd664 : PolDataGoal 0x500400500480280200 := polDataJoin _ pd658 pd663 rfl
private theorem pd665 : PolDataGoal 0x500400500400280200 := polDataJoin _ pd657 pd664 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd666 : PolDataGoal 0x500400480400300280 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd667 : PolDataGoal 0x480400500480300280 := polDataLeaf _ 7 0x333ccf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd668 : PolDataGoal 0x5004805004802c0280 := polDataLeaf _ 9 0x15d33433ff553dff4dc3cd74df4cd3cff133ccd1cf51ff1733f0cfcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd669 : PolDataGoal 0x5004805004803002c0 := polDataLeaf _ 7 0x173357c4f3f0333f3 (by decide +kernel)
private theorem pd670 : PolDataGoal 0x500480500480300280 := polDataJoin _ pd668 pd669 rfl
private theorem pd671 : PolDataGoal 0x500400500480300280 := polDataJoin _ pd667 pd670 rfl
private theorem pd672 : PolDataGoal 0x500400500400300280 := polDataJoin _ pd666 pd671 rfl
private theorem pd673 : PolDataGoal 0x500400500400300200 := polDataJoin _ pd665 pd672 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd674 : PolDataGoal 0x580500480400240200 := polDataLeaf _ 9 0x1757d4f71ccd33fd54f7ff537c73d47fc4cf334dccff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd675 : PolDataGoal 0x580500440400280240 := polDataLeaf _ 7 0x4cf334dc4cfcf3 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd676 : PolDataGoal 0x580500480440280240 := polDataLeaf _ 8 0x15f5d334ff553dff57c73d47fc5ccfcd757c73d43ff4cd1f3cff (by decide +kernel)
private theorem pd677 : PolDataGoal 0x580500480400280240 := polDataJoin _ pd675 pd676 rfl
private theorem pd678 : PolDataGoal 0x580500480400280200 := polDataJoin _ pd674 pd677 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd679 : PolDataGoal 0x600580480400280200 := polDataLeaf _ 7 0x15f5d5f8f51fff55ff (by decide +kernel)
private theorem pd680 : PolDataGoal 0x600500480400280200 := polDataJoin _ pd678 pd679 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd681 : PolDataGoal 0x600500500480280200 := polDataLeaf _ 11 0x1757551fdfd57ffd57ff (by decide +kernel)
private theorem pd682 : PolDataGoal 0x600500500400280200 := polDataJoin _ pd680 pd681 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd683 : PolDataGoal 0x580500480400300280 := polDataLeaf _ 10 0x2baf339334cfe3d4d43ff4d3cfc133ccfcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd684 : PolDataGoal 0x600580480400300280 := polDataLeaf _ 7 0x1757d7bd5f5eff6edbbef56f5bfdb7bf (by decide +kernel)
private theorem pd685 : PolDataGoal 0x600500480400300280 := polDataJoin _ pd683 pd684 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd686 : PolDataGoal 0x5805005004802c0280 := polDataLeaf _ 9 0x15f55fdd74d47ff4cd3cf57d47f74cd5f1cffff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd687 : PolDataGoal 0x5805005004803002c0 := polDataLeaf _ 8 0x1754dfd57ff57d7bd6fe3353dc4cfcff (by decide +kernel)
private theorem pd688 : PolDataGoal 0x580500500480300280 := polDataJoin _ pd686 pd687 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd689 : PolDataGoal 0x600580500480300280 := polDataLeaf _ 4 0x157f7 (by decide +kernel)
private theorem pd690 : PolDataGoal 0x600500500480300280 := polDataJoin _ pd688 pd689 rfl
private theorem pd691 : PolDataGoal 0x600500500400300280 := polDataJoin _ pd685 pd690 rfl
private theorem pd692 : PolDataGoal 0x600500500400300200 := polDataJoin _ pd682 pd691 rfl
private theorem pd693 : PolDataGoal 0x600400500400300200 := polDataJoin _ pd673 pd692 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd694 : PolDataGoal 0x480400580500240200 := polDataLeaf _ 8 0x15d5f5d334ff55fff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd695 : PolDataGoal 0x480400580500280240 := polDataLeaf _ 9 0x155fdf553dfd57fd47f743cd1cff0ccd33cf543f7d0cf53f0333fff (by decide +kernel)
private theorem pd696 : PolDataGoal 0x480400580500280200 := polDataJoin _ pd694 pd695 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd697 : PolDataGoal 0x500480580500280200 := polDataLeaf _ 4 0x157f7 (by decide +kernel)
private theorem pd698 : PolDataGoal 0x500400580500280200 := polDataJoin _ pd696 pd697 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd699 : PolDataGoal 0x500400600580280200 := polDataLeaf _ 2 0x15f (by decide +kernel)
private theorem pd700 : PolDataGoal 0x500400600500280200 := polDataJoin _ pd698 pd699 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd701 : PolDataGoal 0x4804005405002c0280 := polDataLeaf _ 9 0x150fdf4d3cf57d74cd3ff537cd5f3c3cd0cf53f4dccd733f3f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd702 : PolDataGoal 0x4804005805402c0280 := polDataLeaf _ 9 0x1757d7574d3fd537ffd557f7ff (by decide +kernel)
private theorem pd703 : PolDataGoal 0x4804005805002c0280 := polDataJoin _ pd701 pd702 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd704 : PolDataGoal 0x4804005405003002c0 := polDataLeaf _ 8 0x174d3f35d353fc33f0ccc7335ccf33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd705 : PolDataGoal 0x4804005805403002c0 := polDataLeaf _ 10 0x157f757d57f55ff5d34fcd5f13cffd5f55fdd5f4d3cf57d7133ffff (by decide +kernel)
private theorem pd706 : PolDataGoal 0x4804005805003002c0 := polDataJoin _ pd704 pd705 rfl
private theorem pd707 : PolDataGoal 0x480400580500300280 := polDataJoin _ pd703 pd706 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd708 : PolDataGoal 0x500480580500300280 := polDataLeaf _ 8 0x15d5c4ff54dfff555fdff (by decide +kernel)
private theorem pd709 : PolDataGoal 0x500400580500300280 := polDataJoin _ pd707 pd708 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd710 : PolDataGoal 0x500400600580300280 := polDataLeaf _ 5 0x1755fd57ff (by decide +kernel)
private theorem pd711 : PolDataGoal 0x500400600500300280 := polDataJoin _ pd709 pd710 rfl
private theorem pd712 : PolDataGoal 0x500400600500300200 := polDataJoin _ pd700 pd711 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd713 : PolDataGoal 0x600500600500300200 := polDataLeaf _ 4 0x157f7 (by decide +kernel)
private theorem pd714 : PolDataGoal 0x600400600500300200 := polDataJoin _ pd712 pd713 rfl
private theorem pd715 : PolDataGoal 0x600400600400300200 := polDataJoin _ pd693 pd714 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd716 : PolDataGoal 0x500400500400400300 := polDataLeaf _ 0 0x0 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd717 : PolDataGoal 0x600500480400380300 := polDataLeaf _ 9 0x175b6fdb6fbd6dbf6dbeff6edbbef5d6dbf6dbef5b7db7bfdbb6efbf8ceb33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd718 : PolDataGoal 0x580500500480380300 := polDataLeaf _ 8 0x1757d7bd5f5eff57db6fbd5f6dbefe38ff5d5ef57bfd5f6dbef57d7bf8e3ff (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd719 : PolDataGoal 0x600580500480380300 := polDataLeaf _ 4 0x157f55ff (by decide +kernel)
private theorem pd720 : PolDataGoal 0x600500500480380300 := polDataJoin _ pd718 pd719 rfl
private theorem pd721 : PolDataGoal 0x600500500400380300 := polDataJoin _ pd717 pd720 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd722 : PolDataGoal 0x600500480400400380 := polDataLeaf _ 9 0x175bd5f6ff6dbebf5d5f5ef56fd6fbfdbb6efbfacce33f (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd723 : PolDataGoal 0x600500500480400380 := polDataLeaf _ 9 0x157f55ff5d6f5bfd6f57bf8e3fd757bd5eff57d7bd5f5befebff (by decide +kernel)
private theorem pd724 : PolDataGoal 0x600500500400400380 := polDataJoin _ pd722 pd723 rfl
private theorem pd725 : PolDataGoal 0x600500500400400300 := polDataJoin _ pd721 pd724 rfl
private theorem pd726 : PolDataGoal 0x600400500400400300 := polDataJoin _ pd716 pd725 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd727 : PolDataGoal 0x480400580500340300 := polDataLeaf _ 10 0x157f55ff57d34f0fd5f53d4fd7335c4fcfff13ccd3713f3cf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd728 : PolDataGoal 0x480400580500380340 := polDataLeaf _ 7 0x147f55ff57cd5f13cff3 (by decide +kernel)
private theorem pd729 : PolDataGoal 0x480400580500380300 := polDataJoin _ pd727 pd728 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd730 : PolDataGoal 0x500480580500380300 := polDataLeaf _ 7 0x15f55fd57fd3347cff57d57f757cd1cfff (by decide +kernel)
private theorem pd731 : PolDataGoal 0x500400580500380300 := polDataJoin _ pd729 pd730 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd732 : PolDataGoal 0x500400600580380300 := polDataLeaf _ 5 0x1755fd57ff (by decide +kernel)
private theorem pd733 : PolDataGoal 0x500400600500380300 := polDataJoin _ pd731 pd732 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd734 : PolDataGoal 0x480400580500400380 := polDataLeaf _ 9 0x174cd3f4cd3cf537d373f3353d4fc5ccfcf (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd735 : PolDataGoal 0x500480580500400380 := polDataLeaf _ 7 0x155fdf5d334cff57d57f55ff4cd33ff (by decide +kernel)
private theorem pd736 : PolDataGoal 0x500400580500400380 := polDataJoin _ pd734 pd735 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd737 : PolDataGoal 0x500400600580400380 := polDataLeaf _ 10 0x1757d57f754f53fd34f3d5f5c4fffd5537f7ff (by decide +kernel)
private theorem pd738 : PolDataGoal 0x500400600500400380 := polDataJoin _ pd736 pd737 rfl
private theorem pd739 : PolDataGoal 0x500400600500400300 := polDataJoin _ pd733 pd738 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd740 : PolDataGoal 0x600500600500400300 := polDataLeaf _ 7 0x1555fff5755fd57fff (by decide +kernel)
private theorem pd741 : PolDataGoal 0x600400600500400300 := polDataJoin _ pd739 pd740 rfl
private theorem pd742 : PolDataGoal 0x600400600400400300 := polDataJoin _ pd726 pd741 rfl
private theorem pd743 : PolDataGoal 0x600400600400400200 := polDataJoin _ pd715 pd742 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd744 : PolDataGoal 0x800600600400400200 := polDataLeaf _ 10 0x15f5555fff57d55fd57ffff57d555fdfd57fff (by decide +kernel)
private theorem pd745 : PolDataGoal 0x800400600400400200 := polDataJoin _ pd743 pd744 rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pd746 : PolDataGoal 0x800400800600400200 := polDataLeaf _ 8 0x175755fdfd5d7ff (by decide +kernel)
private theorem pd747 : PolDataGoal 0x800400800400400200 := polDataJoin _ pd745 pd746 rfl
private theorem pd748 : PolDataGoal 0x800400800400400000 := polDataJoin _ pd656 pd747 rfl
private theorem pd749 : PolDataGoal 0x800000800400400000 := polDataJoin _ pd645 pd748 rfl
private theorem pd750 : PolDataGoal 0x800000800000400000 := polDataJoin _ pd50 pd749 rfl
theorem polNumberCertificate : ∃ plan, polRun plan polInitial = true := by
  obtain ⟨plan,h⟩ := pd750
  exact ⟨plan,iRunInitial plan h⟩
end

theorem exactPhysicalFromCertificate (certificate : ∃ plan, polRun plan polInitial = true)
    {b : Nat} (hb : 0<b) : Mesh.physicalBlock b := by
  obtain ⟨plan,accepted⟩ := certificate
  apply Mesh.physical_of_table hb
  apply tables_of_bounds _ (fun _ hn => exactPolicySites hn) hb
  intro n _
  apply Grid.rootReduce
  · intro u half
    apply Grid.finiteCanonical u half
    intro a ha hb q s v hq hs hv
    exact polUpperOf plan accepted ha hb hq hs hv anaHeight anaHeightEq anaHeightBounds.2.le
  · apply mul_nonneg _ (sq_nonneg _)
    have lb := polCut anaHeight anaHeightEq anaHeightBounds.2.le
    change 0 ≤ polCubic anaHeight
    linarith

end PEqualNP.Outside.L_lib_2485

theorem PEqualNP.Outside.L_lib_2485 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b : Nat, 0 < b →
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
       let r := 2*t+z-3
       let w : ℝ := (75 - Real.sqrt 5209)/4
       let c : ℝ := -1/12+13*w/8-75*w^2/64+w^3/48
       ∃ Q : Nat, (∀ q : Nat, works q ↔ Q ≤ q) ∧
         3+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2) ≤ (Q : ℝ) ∧
         (Q : ℝ) ≤ 4+(1-c)*(r : ℝ)*(n : ℝ)^2)) := by
  intro b hb
  exact PEqualNP.Outside.L_lib_2485.exactPhysicalFromCertificate PEqualNP.Outside.L_lib_2485.polNumberCertificate hb
