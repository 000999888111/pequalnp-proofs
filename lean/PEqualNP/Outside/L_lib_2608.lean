import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2608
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
def tableBound (b : Nat) (error : ℝ) := ∀ t z : Nat, 2≤t →
  let n := b+1
  let r := 2*t+z-3
  let w : ℝ := (75 - Real.sqrt 5209)/4
  let c : ℝ := -1/12+13*w/8-75*w^2/64+w^3/48
  ∃ Q : Nat, (∀ q : Nat, canRead b t z q (idealsDrawn b) ↔ Q≤q) ∧
    3+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2) ≤ (Q : ℝ) ∧
    (Q : ℝ) ≤ 4+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2+error)

def tableGoal := ∃ K : ℝ, 0<K ∧ ∃ E : Nat → ℝ,
  (∀ N : Nat, ∃ b : Nat, N≤b ∧ 0<b ∧ E b≤30000) ∧
  ∀ b : Nat, 0<b → 0≤E b ∧ E b≤K*((b:ℝ)+2)^(2/3:ℝ) ∧ tableBound b (E b)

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

noncomputable def physicalBlock (b : Nat) (error : ℝ) : Prop := by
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
           (Q : ℝ) ≤ 4+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2+error))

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

theorem physical_of_table {b : Nat} (hb : 0<b) (error : ℝ) (table : tableBound b error) :
    physicalBlock b error := by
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

theorem mesh_target_from_tables : Mesh.tableGoal → (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : ℝ, 0 < K ∧ ∃ E : Nat → ℝ,
  (∀ N : Nat, ∃ b : Nat, N ≤ b ∧ 0 < b ∧ E b ≤ 30000) ∧
  ∀ b : Nat, 0 < b → 0 ≤ E b ∧ E b ≤ K*((b : ℝ)+2)^(2/3 : ℝ) ∧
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
         (Q : ℝ) ≤ 4+(r : ℝ)*((n : ℝ)^2-c*((n : ℝ)+1)^2+E b))) := by
  rintro ⟨K,pos,E,often,allb⟩
  refine ⟨K,pos,E,often,?_⟩
  intro b hb
  obtain ⟨lo,up,table⟩ := allb b hb
  exact ⟨lo,up,Mesh.physical_of_table hb _ table⟩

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

section

noncomputable def anaHeight : ℝ := (75 - Real.sqrt 5209)/4
noncomputable def anaF (y : ℝ) := 4/3-7*y/6+y^2/48
noncomputable def anaAlpha : ℝ := -7/3+anaHeight/12

theorem anaHeightBounds : 0 < anaHeight ∧ anaHeight < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
  have hn := Real.sqrt_nonneg (5209:ℝ)
  unfold anaHeight
  constructor <;> nlinarith

theorem anaHeightEq : 2*anaHeight^2-75*anaHeight+52=0 := by
  unfold anaHeight
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)]

theorem anaAlphaEq : 24*anaAlpha^2+37*anaAlpha-40=0 := by
  unfold anaAlpha
  nlinarith [anaHeightEq]

private theorem anaDisc (r : ℚ) : (r:ℝ)^2 ≠ 5209 := by
  have hi : Irrational (Real.sqrt (5209:ℝ)) := by
    simpa using (irrational_sqrt_natCast_iff (n:=5209)).mpr (by decide +kernel)
  intro he
  have hsq := congrArg Real.sqrt he
  rw [Real.sqrt_sq_eq_abs, ← Rat.cast_abs] at hsq
  exact hi.ne_rat |r| hsq.symm

private theorem anaAlphaNZ (r : ℚ) :
    24*r.num^2+37*r.num*(r.den:ℤ)-40*(r.den:ℤ)^2 ≠ 0 := by
  intro eq
  have eq' : 24*(r.num:ℝ)^2+37*(r.num:ℝ)*(r.den:ℝ)-40*(r.den:ℝ)^2 = 0 := by exact_mod_cast eq
  apply anaDisc (48*r+37)
  push_cast
  rw [Rat.cast_def]
  field_simp
  nlinarith

private theorem anaHeightNZ (r : ℚ) :
    2*r.num^2-75*r.num*(r.den:ℤ)+52*(r.den:ℤ)^2 ≠ 0 := by
  intro eq
  have eq' : 2*(r.num:ℝ)^2-75*(r.num:ℝ)*(r.den:ℝ)+52*(r.den:ℝ)^2 = 0 := by exact_mod_cast eq
  apply anaDisc (4*r-75)
  push_cast
  rw [Rat.cast_def]
  field_simp
  nlinarith

private theorem anaNumeratorBound (r : ℚ) (a b c : ℤ) (x : ℝ)
    (root : (a:ℝ)*x^2+(b:ℝ)*x+c=0)
    (nz : a*r.num^2+b*r.num*(r.den:ℤ)+c*(r.den:ℤ)^2 ≠ 0)
    (factor : |(a:ℝ)*((r:ℝ)+x)+b| ≤ 200) :
    1 ≤ (r.den:ℝ)^2 * |x-(r:ℝ)| * 200 := by
  let d : ℝ := r.den
  have den : d ≠ 0 := by dsimp [d]; exact_mod_cast r.den_nz
  have eq : (r.num:ℝ) = (r:ℝ)*d := by rw [Rat.cast_def]; exact (div_mul_cancel₀ _ den).symm
  have h := Int.one_le_abs nz
  have h' : (1:ℝ) ≤ |(a:ℝ)*(r.num:ℝ)^2+(b:ℝ)*(r.num:ℝ)*d+(c:ℝ)*d^2| := by dsimp [d]; exact_mod_cast h
  have iden : (a:ℝ)*(r.num:ℝ)^2+(b:ℝ)*(r.num:ℝ)*d+(c:ℝ)*d^2 =
      d^2 * ((r:ℝ)-x) * ((a:ℝ)*((r:ℝ)+x)+b) := by rw [eq]; linear_combination d^2 * root
  rw [iden, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left factor (mul_nonneg (sq_nonneg _) (abs_nonneg _)))

private theorem anaDirichlet (x : ℝ)
    (bad : ∀ r : ℚ, |x-(r:ℝ)| ≤ 1 → 1 ≤ (r.den:ℝ)^2 * |x-(r:ℝ)| * 200)
    (m : ℕ) (hm : 0 < m) : ∃ r : ℚ, r.den ≤ m ∧
      (m:ℝ)+1 ≤ 200*(r.den:ℝ) ∧ |x-(r:ℝ)| * ((m:ℝ)+1) * r.den ≤ 1 := by
  obtain ⟨r, close, small⟩ := Real.exists_rat_abs_sub_le_and_den_le x hm
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have dpos : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have d1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  have cl := (le_div_iff₀ (mul_pos (by linarith : (0:ℝ) < m+1) dpos)).mp close
  have cl' : |x-(r:ℝ)| ≤ 1 := by
    refine close.trans ((div_le_iff₀ (mul_pos (by linarith : (0:ℝ) < m+1) dpos)).mpr ?_)
    nlinarith [mul_nonneg mpos.le dpos.le]
  have lo := bad r cl'
  refine ⟨r, small, ?_, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left cl (show 0 ≤ (r.den:ℝ)*200 by positivity),
    mul_le_mul_of_nonneg_left lo (show 0 ≤ (m:ℝ)+1 by positivity)]

private theorem anaHeightDir (m : ℕ) (hm : 0 < m) : ∃ r : ℚ, r.den ≤ m ∧
    (m:ℝ)+1 ≤ 200*(r.den:ℝ) ∧ |anaHeight-(r:ℝ)| * ((m:ℝ)+1)*r.den ≤ 1 := by
  apply anaDirichlet _ _ m hm
  intro r close
  apply anaNumeratorBound r 2 (-75) 52 anaHeight (by push_cast; linarith [anaHeightEq])
    (by simpa only [Int.reduceNeg, neg_mul, sub_eq_add_neg] using anaHeightNZ r)
  rw [abs_le] at close ⊢
  push_cast
  have := anaHeightBounds
  constructor <;> linarith

private theorem anaAlphaDir (m : ℕ) (hm : 0 < m) : ∃ r : ℚ, r.den ≤ m ∧
    (m:ℝ)+1 ≤ 200*(r.den:ℝ) ∧ |anaAlpha-(r:ℝ)| * ((m:ℝ)+1)*r.den ≤ 1 := by
  apply anaDirichlet _ _ m hm
  intro r close
  apply anaNumeratorBound r 24 37 (-40) anaAlpha (by push_cast; linarith [anaAlphaEq])
    (by simpa only [Int.reduceNeg, neg_mul, sub_eq_add_neg] using anaAlphaNZ r)
  rw [abs_le] at close ⊢
  push_cast
  unfold anaAlpha at close ⊢
  have := anaHeightBounds
  constructor <;> linarith

private theorem anaGrid (r : ℚ) (β : ℝ) : ∃ k j : ℤ,
    0 ≤ k ∧ k < (r.den:ℤ) ∧ |β + (k:ℝ)*(r:ℝ) - j| *(r.den:ℝ) ≤ 1 := by
  have cop : IsCoprime r.num (r.den:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using r.reduced
  obtain ⟨u,v,bez⟩ := cop
  let L : ℤ := round (-β*(r.den:ℝ))
  let k : ℤ := (u*L) % (r.den:ℤ)
  let e : ℤ := (u*L) / (r.den:ℤ)
  let j : ℤ := -v*L-r.num*e
  have dpos : 0 < (r.den:ℤ) := by exact_mod_cast r.pos
  have dr : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have kl : 0 ≤ k := Int.emod_nonneg _ dpos.ne'
  have ku : k < (r.den:ℤ) := Int.emod_lt_of_pos _ dpos
  have decomp : k + (r.den:ℤ)*e = u*L := Int.emod_add_mul_ediv _ _
  have keq : k*r.num-L = (r.den:ℤ)*j := by dsimp [j]; linear_combination r.num*decomp + L*bez
  refine ⟨k,j,kl,ku,?_⟩
  have keq' : (k:ℝ)*(r.num:ℝ)-(L:ℝ)=(r.den:ℝ)*(j:ℝ) := by exact_mod_cast keq
  have rd : (r:ℝ)*(r.den:ℝ)=r.num := by rw [Rat.cast_def, div_mul_cancel₀ _ dr.ne']
  rw [← abs_of_pos dr, ← abs_mul]
  have clean : (β + (k:ℝ)*(r:ℝ) - j)*(r.den:ℝ) = -(-β*(r.den:ℝ)-(L:ℝ)) := by
    linear_combination k*rd + keq'
  rw [clean, abs_neg]
  exact (abs_sub_round _).trans (by norm_num)

theorem anaRotation (m : ℕ) (hm : 0 < m) (β : ℝ) : ∃ k j : ℤ,
    0 ≤ k ∧ k ≤ (m:ℤ) ∧ |β+(k:ℝ)*anaAlpha-j| *((m:ℝ)+1) ≤ 201 := by
  obtain ⟨r,small,big,close⟩ := anaAlphaDir m hm
  obtain ⟨k,j,lo,hi,grid⟩ := anaGrid r β
  have d : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have mi : 0 < (m:ℝ)+1 := by positivity
  have hi' : (k:ℝ) ≤ (r.den:ℝ) := by exact_mod_cast hi.le
  have lo' : 0 ≤ (k:ℝ) := by exact_mod_cast lo
  have grid' : |β+(k:ℝ)*(r:ℝ)-j| *((m:ℝ)+1) ≤ 200 := by
    nlinarith [mul_le_mul_of_nonneg_left big (abs_nonneg (β+(k:ℝ)*(r:ℝ)-j))]
  have terr : |(k:ℝ)*(anaAlpha-(r:ℝ))| *((m:ℝ)+1) ≤ 1 := by
    rw [abs_mul, abs_of_nonneg lo']
    nlinarith [mul_le_mul_of_nonneg_right hi' (mul_nonneg (abs_nonneg (anaAlpha-(r:ℝ))) mi.le)]
  refine ⟨k,j,lo,hi.le.trans (by exact_mod_cast small),?_⟩
  have id : β+(k:ℝ)*anaAlpha-j = (β+(k:ℝ)*(r:ℝ)-j) + (k:ℝ)*(anaAlpha-(r:ℝ)) := by ring
  rw [id]
  exact (mul_le_mul_of_nonneg_right (abs_add_le ..) mi.le).trans (by linarith)

theorem anaSubsequence (N : ℕ) : ∃ q : ℕ, N ≤ q ∧ 4 ≤ q ∧ ∃ p : ℤ,
    0 ≤ p ∧ p ≤ (q:ℤ) ∧ |(p:ℝ)/(q:ℝ)-anaHeight| *(q:ℝ)^2 ≤ 1 ∧
    |((192*p:ℤ):ℝ)-anaHeight*(192*q:ℝ)| *(q:ℝ) ≤ 192 ∧
    |((152*(q:ℤ)-74*p:ℤ):ℝ)-(192*q:ℝ)*anaF ((p:ℝ)/(q:ℝ))| *(q:ℝ) ≤ 150 := by
  let m := 200*(N+4)
  obtain ⟨r,small,big,close⟩ := anaHeightDir m (by dsimp [m]; omega)
  have large : N+4 ≤ r.den := by
    have : (m:ℤ)+1 ≤ 200*(r.den:ℤ) := by exact_mod_cast big
    dsimp [m] at this
    omega
  have d : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have mpos : 0 < (m:ℝ)+1 := by positivity
  have rd : (r.num:ℝ)/(r.den:ℝ) = (r:ℝ) := (Rat.cast_def _).symm
  have rd' : (r.num:ℝ)=(r:ℝ)*(r.den:ℝ) := (div_eq_iff d.ne').mp rd
  have hd : (r.den:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le small)
  have d4 : 4 ≤ (r.den:ℝ) := by exact_mod_cast (show 4 ≤ r.den by omega)
  have close' : |(r:ℝ)-anaHeight| *(r.den:ℝ)^2 ≤ 1 := by
    rw [abs_sub_comm]
    nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg (abs_nonneg (anaHeight-(r:ℝ))) d.le)]
  have hroot := anaHeightBounds
  have fine : |(r:ℝ)-anaHeight| ≤ 1/16 := by
    nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith : -(r.den:ℝ) ≤ 4) d4)
        (abs_nonneg ((r:ℝ)-anaHeight))]
  have hh : 1/16 < anaHeight ∧ anaHeight < 15/16 := by
    unfold anaHeight
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
    have := Real.sqrt_nonneg (5209:ℝ)
    constructor <;> nlinarith
  have fine' := abs_le.mp fine
  have rlo : 0 ≤ (r:ℝ) := by linarith
  have rhi : (r:ℝ) ≤ 1 := by linarith
  refine ⟨r.den,by omega,by omega,r.num,?_,?_,by rwa [rd],?_,?_⟩
  · exact_mod_cast (show 0 ≤ (r.num:ℝ) by rw [rd']; positivity)
  · exact_mod_cast (show (r.num:ℝ) ≤ (r.den:ℝ) by rw [rd']; nlinarith [mul_le_mul_of_nonneg_right rhi d.le])
  · push_cast
    rw [rd']
    have id : 192*((r:ℝ)*(r.den:ℝ))-anaHeight*(192*r.den) = 192*((r:ℝ)-anaHeight)*(r.den:ℝ) := by ring
    rw [id, abs_mul, abs_mul, abs_of_pos d, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 192)]
    nlinarith
  · push_cast
    rw [rd, rd']
    have id : 152*(r.den:ℝ)-74*((r:ℝ)*r.den)-(192*r.den)*anaF r =
        -2*(r.den:ℝ)*((r:ℝ)-anaHeight)*(2*((r:ℝ)+anaHeight)-75) := by
      unfold anaF
      linear_combination -2*(r.den:ℝ)*anaHeightEq
    rw [id, abs_mul, abs_mul, abs_mul, abs_of_pos d]
    norm_num
    have smallFactor : |2*((r:ℝ)+anaHeight)-75| ≤ 75 := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left smallFactor
      (mul_nonneg (sq_nonneg (r.den:ℝ)) (abs_nonneg ((r:ℝ)-anaHeight)))]

theorem anaUniform (S : ℕ) (hS : 0 < S) : ∃ X Y : ℤ, Even Y ∧
    |(Y:ℝ)-anaHeight*S| ≤ 3*(S:ℝ)^(1/3:ℝ) ∧
    |(X:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/(S:ℝ))| *(S:ℝ)^(1/3:ℝ) ≤ 202 := by
  let H := (S:ℝ)^(1/3:ℝ)
  have sp : 0 < (S:ℝ) := by exact_mod_cast hS
  have H1 : 1 ≤ H := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ S by omega)) (by norm_num)
  have H0 : 0 ≤ H := by linarith
  have Hcube : H^3=(S:ℝ) := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul sp.le]
    norm_num
  let m := ⌊H⌋₊
  have m1 : 0 < m := (Nat.one_le_floor_iff _).mpr H1
  have mH : (m:ℝ) ≤ H := Nat.floor_le H0
  have Hm : H ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one H).le
  let u : ℤ := round (anaHeight*S/2)
  let y₀ : ℤ := 2*u
  have base : |(y₀:ℝ)-anaHeight*S| ≤ 1 := by
    have he : (y₀:ℝ)-anaHeight*S = -(2*(anaHeight*S/2-(u:ℝ))) := by dsimp [y₀]; push_cast; ring
    rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub_round (anaHeight*S/2)]
  let β := (S:ℝ)*anaF anaHeight+anaAlpha/2*((y₀:ℝ)-anaHeight*S)
  obtain ⟨k,j,lo,up,flat⟩ := anaRotation m m1 β
  let Y : ℤ := y₀+2*k
  let δ := (Y:ℝ)-anaHeight*S
  have kr : (0:ℝ) ≤ k := by exact_mod_cast lo
  have kH : (k:ℝ) ≤ H := (show (k:ℝ) ≤ (m:ℝ) by exact_mod_cast up).trans mH
  have d3 : |δ| ≤ 3*H := by
    have eid : δ = ((y₀:ℝ)-anaHeight*S)+2*(k:ℝ) := by dsimp [δ,Y]; push_cast; ring
    rw [eid]
    have tri := abs_add_le ((y₀:ℝ)-anaHeight*S) (2*(k:ℝ))
    rw [abs_of_nonneg (mul_nonneg (by norm_num) kr)] at tri
    linarith
  refine ⟨j,Y,⟨u+k,by dsimp [Y,y₀]; ring⟩,d3,?_⟩
  have quad : (S:ℝ)*anaF ((Y:ℝ)/(S:ℝ)) =
      (β+(k:ℝ)*anaAlpha)+δ^2/(48*S) := by
    dsimp [β,δ,Y,anaF,anaAlpha]
    push_cast
    field_simp
    ring
  have d2 : δ^2 ≤ (3*H)^2 := sq_le_sq' (abs_le.mp d3).1 (abs_le.mp d3).2
  have curve : (δ^2/(48*S))*H ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 48*S)]
    nlinarith [mul_le_mul_of_nonneg_right d2 H0]
  have flat' : |β+(k:ℝ)*anaAlpha-j| *H ≤ 201 :=
    (mul_le_mul_of_nonneg_left Hm (abs_nonneg _)).trans flat
  change |(j:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/(S:ℝ))| *H ≤ 202
  rw [quad, abs_sub_comm]
  have tr : |(β+(k:ℝ)*anaAlpha)+δ^2/(48*S)-j| ≤ |β+(k:ℝ)*anaAlpha-j|+δ^2/(48*S) := by
    rw [show (β+(k:ℝ)*anaAlpha)+δ^2/(48*S)-j=(β+(k:ℝ)*anaAlpha-j)+δ^2/(48*S) by ring]
    apply (abs_add_le ..).trans
    apply add_le_add_right
    exact (abs_of_nonneg (by positivity)).le
  exact (mul_le_mul_of_nonneg_right tr H0).trans (by linarith)

noncomputable def anaC (y : ℝ) := -1/12+13*y/8-75*y^2/64+y^3/48

theorem anaOptIdentity (y : ℝ) :
    anaC anaHeight - anaC y = (y-anaHeight)^2*(225-8*anaHeight-4*y)/192 := by
  unfold anaC
  linear_combination (anaHeight-y)/32*anaHeightEq

theorem anaOptGap {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) :
    0 ≤ anaC anaHeight - anaC y ∧ anaC anaHeight - anaC y ≤ 2*(y-anaHeight)^2 := by
  rw [anaOptIdentity]
  have hb := anaHeightBounds
  have lf : 0 ≤ 225-8*anaHeight-4*y := by linarith
  have uf : 225-8*anaHeight-4*y ≤ 384 := by linarith
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left uf (sq_nonneg (y-anaHeight))]

theorem anaFHeight : anaF anaHeight = (76-37*anaHeight)/96 := by
  unfold anaF
  linear_combination anaHeightEq/96

private theorem anaTheta : 1-anaF anaHeight = 11+37*anaAlpha/8 := by
  rw [anaFHeight]
  unfold anaAlpha
  ring

private theorem anaFCLip {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |anaF y-anaF anaHeight| ≤ 2*|y-anaHeight| := by
  have e : anaF y-anaF anaHeight = (y-anaHeight)*((y+anaHeight)/48-7/6) := by unfold anaF; ring
  have hb := anaHeightBounds
  have b : |(y+anaHeight)/48-7/6| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [e,abs_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left b (abs_nonneg _)

private theorem anaCube {S : ℝ} (hs : 0 < S) :
    (S^(1/3:ℝ))^3=S := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num

set_option maxHeartbeats 4000000 in
theorem anaCorner (S : ℕ) (X Y : ℤ) (hs : 1000000000000000000 ≤ S)
    (nearY : |(Y:ℝ)-anaHeight*S| ≤ 3*(S:ℝ)^(1/3:ℝ))
    (nearX : |(X:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/(S:ℝ))| * (S:ℝ)^(1/3:ℝ) ≤ 202) :
    ∃ U V : ℤ, (69/100*(S:ℝ) ≤ Y ∧ (Y:ℝ) ≤ 72/100*(S:ℝ)) ∧
      (47/100*(S:ℝ) ≤ X ∧ (X:ℝ) ≤ 56/100*(S:ℝ)) ∧ 2/3*(S:ℝ) ≤ (U:ℝ) ∧ (U:ℝ) ≤ 5/6*(S:ℝ) ∧
      49/100*(S:ℝ) ≤ (V:ℝ) ∧ (V:ℝ) ≤ 51/100*(S:ℝ) ∧
      (S-X:ℝ)*S/4-6000*((S:ℝ)^(1/3:ℝ))^2 ≤ ((U:ℝ)-X)*V ∧
      (S-X:ℝ)*S/4-6000*((S:ℝ)^(1/3:ℝ))^2 ≤ ((S:ℝ)-U)*(S-V) := by
  let H := (S:ℝ)^(1/3:ℝ)
  have sp : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hcube : H^3=(S:ℝ) := anaCube sp
  have h0 : 0 ≤ H := Real.rpow_nonneg sp.le _
  have h6 : 1000000 ≤ H := by
    have v : (1000000:ℝ)^3 ≤ H^3 := by rw [hcube]; exact_mod_cast hs
    exact (pow_le_pow_iff_left₀ (by norm_num) h0 (by decide : 3≠0)).mp v
  have h1 : 1 ≤ H := by linarith
  have small : 100000*H ≤ (S:ℝ) := by
    rw [← hcube]
    nlinarith [mul_nonneg (show 0 ≤ H-100000 by linarith) (sq_nonneg H),
      mul_nonneg (show 0 ≤ H-1 by linarith) h0]
  have hh : 7/10 < anaHeight ∧ anaHeight < 71/100 := by
    unfold anaHeight
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
    have := Real.sqrt_nonneg (5209:ℝ)
    constructor <;> nlinarith
  let y := (Y:ℝ)/(S:ℝ)
  have sy : y*(S:ℝ)=(Y:ℝ) := div_mul_cancel₀ _ sp.ne'
  change |(Y:ℝ)-anaHeight*S| ≤ 3*H at nearY
  change |(X:ℝ)-(S:ℝ)*anaF y| * H ≤ 202 at nearX
  have yb : 69/100 ≤ y ∧ y ≤ 72/100 := by
    have ny := abs_le.mp nearY
    apply And.intro
    · apply (le_div_iff₀ sp).mpr
      nlinarith [mul_le_mul_of_nonneg_right hh.1.le sp.le]
    · apply (div_le_iff₀ sp).mpr
      nlinarith [mul_le_mul_of_nonneg_right hh.2.le sp.le]
  have fx : 48/100 ≤ anaF y ∧ anaF y ≤ 55/100 := by
    unfold anaF
    constructor <;> nlinarith [sq_nonneg y, mul_nonneg (by linarith : 0 ≤ 1-y) (by linarith : 0 ≤ y)]
  have nx : |(X:ℝ)-(S:ℝ)*anaF y| ≤ 202 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg ((X:ℝ)-S*anaF y))]
  have xb : 47/100*(S:ℝ) ≤ (X:ℝ) ∧ (X:ℝ) ≤ 56/100*(S:ℝ) := by
    have h := abs_le.mp nx
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left fx.1 sp.le, mul_le_mul_of_nonneg_left fx.2 sp.le]
  let θ := 1-(X:ℝ)/(S:ℝ)
  have thetaS : θ*(S:ℝ)=(S:ℝ)-(X:ℝ) := by dsimp [θ]; field_simp
  have θb : 0 ≤ θ ∧ θ ≤ 1 := by constructor <;> nlinarith [thetaS]
  have dist : |θ-(1-anaF anaHeight)| *(S:ℝ) ≤ 208*H := by
    rw [← abs_of_pos sp, ← abs_mul]
    have id : (θ-(1-anaF anaHeight))*(S:ℝ) = -((X:ℝ)-S*anaF y)+(anaF anaHeight-anaF y)*S := by
      linear_combination thetaS
    rw [id]
    have tri := abs_add_le (-((X:ℝ)-S*anaF y)) ((anaF anaHeight-anaF y)*S)
    rw [abs_neg,abs_mul,abs_of_pos sp,abs_sub_comm (anaF anaHeight)] at tri
    have lip := mul_le_mul_of_nonneg_right (anaFCLip (by linarith : 0 ≤ y) (by linarith : y ≤ 1)) sp.le
    have ys : |y-anaHeight| *(S:ℝ) = |(Y:ℝ)-anaHeight*S|  := by
      calc
        _ = |y-anaHeight| * |(S:ℝ)| := by rw [abs_of_pos sp]
        _ = _ := by rw [← abs_mul]; congr 1; linarith
    nlinarith only [lip,ys,nearY,nx,h1,tri]
  let U₀ : ℤ := round (((S:ℝ)+X)/2)
  let V₀ : ℤ := round ((S:ℝ)/2)
  let u := (U₀:ℝ)-((S:ℝ)+X)/2
  let v := (V₀:ℝ)-(S:ℝ)/2
  have vu : |u| ≤ 1/2 := (by dsimp [u,U₀]; rw [abs_sub_comm]; exact abs_sub_round _)
  have vv : |v| ≤ 1/2 := (by dsimp [v,V₀]; rw [abs_sub_comm]; exact abs_sub_round _)
  let m := ⌊H⌋₊
  have m1 : 0 < m := (Nat.one_le_floor_iff _).mpr h1
  obtain ⟨k,j,kl,ku,rr⟩ := anaRotation m m1 ((u+θ*v)/37)
  let U : ℤ := U₀-88*k-37*j
  let V : ℤ := V₀+8*k
  let du := (U:ℝ)-((S:ℝ)+X)/2
  let dv := (V:ℝ)-(S:ℝ)/2
  have k0 : (0:ℝ) ≤ k := by exact_mod_cast kl
  have kh : (k:ℝ) ≤ H := (show (k:ℝ) ≤ m by exact_mod_cast ku).trans (Nat.floor_le h0)
  have de : dv=v+8*(k:ℝ) := by dsimp [dv,v,V]; push_cast; ring
  have db : |dv| ≤ 9*H := by
    rw [de]
    have tr := abs_add_le v (8*(k:ℝ))
    rw [abs_of_nonneg (by positivity : 0 ≤ 8*(k:ℝ))] at tr
    linarith
  let e := (u+θ*v)/37+(k:ℝ)*anaAlpha-j
  have er : |e| * H ≤ 201 :=
    (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one H).le (abs_nonneg e)).trans rr
  have eq : du+θ*dv=37*e+8*(k:ℝ)*(θ-(1-anaF anaHeight)) := by
    dsimp only [du,U,e,u]
    rw [de,anaTheta]
    push_cast
    ring
  have devi : |du+θ*dv| * H ≤ 9101 := by
    have tr := abs_add_le (37*e) (8*(k:ℝ)*(θ-(1-anaF anaHeight)))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 37), abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*k)] at tr
    have xx : |θ-(1-anaF anaHeight)| * H^2 ≤ 208 := by
      rw [← hcube] at dist
      apply (le_of_mul_le_mul_right ?_ (by linarith : 0 < H))
      nlinarith only [dist]
    rw [eq]
    nlinarith only [er, xx, mul_le_mul_of_nonneg_right tr h0,
      mul_le_mul_of_nonneg_right kh (mul_nonneg (abs_nonneg (θ-(1-anaF anaHeight))) h0)]
  have ub : |du| ≤ 10*H := by
    have dm : |du+θ*dv| ≤ 1 := by
      nlinarith only [devi, mul_le_mul_of_nonneg_left (by linarith only [h6] : (9101:ℝ) ≤ H) (abs_nonneg (du+θ*dv))]
    have := abs_add_le (du+θ*dv) (-(θ*dv))
    rw [abs_neg, abs_mul, abs_of_nonneg θb.1, add_neg_cancel_right] at this
    nlinarith only [this, dm, db, h1, mul_le_mul_of_nonneg_right θb.2 (abs_nonneg dv)]
  have ur := abs_le.mp ub
  have vr := abs_le.mp db
  have ed : (S:ℝ)*du+((S:ℝ)-X)*dv=(S:ℝ)*(du+θ*dv) := by linear_combination -dv*thetaS
  have eb : |(S:ℝ)*du+((S:ℝ)-X)*dv| ≤ 9101*H^2 := by
    rw [ed,abs_mul,abs_of_pos sp,← hcube]
    nlinarith only [mul_le_mul_of_nonneg_right devi (sq_nonneg H)]
  have cross : -(90*H^2) ≤ du*dv := by
    have b := mul_le_mul ub db (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b
    nlinarith only [(abs_le.mp b).1]
  refine ⟨U,V,?_,xb,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨by nlinarith only [sy,mul_le_mul_of_nonneg_right yb.1 sp.le],
      by nlinarith only [sy,mul_le_mul_of_nonneg_right yb.2 sp.le]⟩
  · dsimp only [du] at ur; linarith only [ur.1,ur.2,xb.1,xb.2,small]
  · dsimp only [du] at ur; linarith only [ur.1,ur.2,xb.1,xb.2,small]
  · dsimp only [dv] at vr; linarith only [vr.1,vr.2,small]
  · dsimp only [dv] at vr; linarith only [vr.1,vr.2,small]
  · have id : ((U:ℝ)-X)*V=(S-X:ℝ)*S/4 + ((S:ℝ)*du+((S:ℝ)-X)*dv)/2+du*dv := by dsimp [du,dv]; ring
    rw [id]
    nlinarith only [(abs_le.mp eb).1,sq_nonneg H,cross]
  · have id : ((S:ℝ)-U)*(S-V)=(S-X:ℝ)*S/4 - ((S:ℝ)*du+((S:ℝ)-X)*dv)/2+du*dv := by dsimp [du,dv]; ring
    rw [id]
    nlinarith only [(abs_le.mp eb).2,sq_nonneg H,cross]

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

def AnaCounts {S : ℕ} (p : AnaLayout S) (E : ℝ) : Prop :=
  let need := anaC anaHeight*(S:ℝ)^2-E
  need ≤ (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧
  need ≤ (p.X:ℝ)*p.Y+((S:ℝ)-p.U)*(S-p.V) ∧
  need ≤ (p.A:ℝ)*(S-p.A)+((S:ℝ)-p.X)*(S-p.Y)+((S:ℝ)-p.A)*p.Y/4

private theorem anaF1 (s x y : ℝ) (hs : s≠0) :
    x*y+(s-x)*s/4 = anaC (y/s)*s^2+(x-s*anaF (y/s))*(y-s/4) := by
  unfold anaC anaF
  field_simp
  ring

private theorem anaF2 (s a x y : ℝ) (hs : s≠0) :
    a*(s-a)+(s-x)*(s-y)+(s-a)*y/4 =
    anaC (y/s)*s^2-(a-(s/2-y/8))^2-(x-s*anaF (y/s))*(s-y) := by
  unfold anaC anaF
  field_simp
  ring

theorem anaMakeLayout {S : ℕ} {A X Y U V M L : ℤ} (hs : 1000 ≤ S)
    (yb : 69/100*(S:ℝ) ≤ Y ∧ (Y:ℝ) ≤ 72/100*(S:ℝ))
    (xb : 47/100*(S:ℝ) ≤ X ∧ (X:ℝ) ≤ 56/100*(S:ℝ))
    (ub : 2/3*(S:ℝ) ≤ U ∧ (U:ℝ) ≤ 5/6*(S:ℝ))
    (vb : 49/100*(S:ℝ) ≤ V ∧ (V:ℝ) ≤ 51/100*(S:ℝ))
    (openNear : |(A:ℝ)-((S:ℝ)/2-Y/8)| ≤ 1)
    (mixX : 2*M=(S:ℤ)+A) (mixY : 2*L=Y)
    (corner : ℝ)
    (cr1 : (S-X:ℝ)*S/4-corner ≤ ((U:ℝ)-X)*V)
    (cr2 : (S-X:ℝ)*S/4-corner ≤ ((S:ℝ)-U)*(S-V)) :
    ∃ layout : AnaLayout S, AnaCounts layout
      (2*((Y:ℝ)-anaHeight*S)^2+(S:ℝ)*|(X:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/S)| +1+max 0 corner) := by
  have sp : (1000:ℝ) ≤ S := by exact_mod_cast hs
  have a := abs_le.mp openNear
  have mx : 2*(M:ℝ)=(S:ℝ)+A := by exact_mod_cast mixX
  have my : 2*(L:ℝ)=(Y:ℝ) := by exact_mod_cast mixY
  have horiz : 0 < A ∧ A < X ∧ X < U ∧ U < S ∧ X < M ∧ M < S := by
    repeat' constructor
    all_goals apply (Int.cast_lt (R:=ℝ)).mp; push_cast; linarith only [sp,a.1,a.2,xb.1,xb.2,yb.1,yb.2,ub.1,ub.2,mx]
  have vert : 0 < L ∧ L < (S:ℤ)-A ∧ 0 < V ∧ V < (S:ℤ)-A ∧ (S:ℤ)-A < Y ∧ Y < S := by
    repeat' constructor
    all_goals apply (Int.cast_lt (R:=ℝ)).mp; push_cast; linarith only [sp,a.1,a.2,yb.1,yb.2,vb.1,vb.2,my]
  refine ⟨⟨A,X,Y,U,V,M,L,horiz,vert,mixX,mixY⟩,?_⟩
  let s : ℝ := S
  let y := (Y:ℝ)/s
  let δ := (X:ℝ)-s*anaF y
  have s0 : 0 < s := by dsimp [s]; linarith only [sp]
  have sy : y*s=(Y:ℝ) := div_mul_cancel₀ _ s0.ne'
  have yb' : 0 ≤ y ∧ y ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith only [yb.1,sp]) s0.le
    · apply (div_le_iff₀ s0).mpr; dsimp [s]; linarith only [yb.2,sp]
  have gap := mul_le_mul_of_nonneg_right (anaOptGap yb'.1 yb'.2).2 (sq_nonneg s)
  have id : ((Y:ℝ)-anaHeight*s)^2=(y-anaHeight)^2*s^2 := by rw [← sy]; ring
  rw [mul_assoc 2, ← id] at gap
  have δb := abs_le.mp (le_refl |δ|)
  have t1 : |(Y:ℝ)-s/4| ≤ s := by rw [abs_le]; dsimp [s]; constructor <;> linarith only [sp,yb.1,yb.2]
  have t2 : |s-(Y:ℝ)| ≤ s := by rw [abs_le]; dsimp [s]; constructor <;> linarith only [sp,yb.1,yb.2]
  have d1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg δ)
  have d2 := mul_le_mul_of_nonneg_left t2 (abs_nonneg δ)
  rw [← abs_mul] at d1 d2
  have f1 := anaF1 s X Y s0.ne'
  have f2 := anaF2 s A X Y s0.ne'
  change (X:ℝ)*Y+(s-X)*s/4=anaC y*s^2+δ*(Y-s/4) at f1
  change (A:ℝ)*(s-A)+(s-X)*(s-Y)+(s-A)*Y/4=
    anaC y*s^2-((A:ℝ)-(s/2-Y/8))^2-δ*(s-Y) at f2
  have ao : ((A:ℝ)-(s/2-Y/8))^2 ≤ 1 := by simpa using sq_le_sq' a.1 a.2
  have mq := le_max_right (0:ℝ) corner
  have mp := le_max_left (0:ℝ) corner
  change (s-X:ℝ)*s/4-corner ≤ ((U:ℝ)-X)*V at cr1
  change (s-X:ℝ)*s/4-corner ≤ (s-U)*(s-V) at cr2
  let need := anaC anaHeight*s^2-(2*((Y:ℝ)-anaHeight*s)^2+s*|δ| +1+max 0 corner)
  change need ≤ _ ∧ need ≤ _ ∧ need ≤ _
  dsimp only [need]
  constructor
  · nlinarith only [gap,f1,cr1,mq,(abs_le.mp d1).1]
  constructor
  · nlinarith only [gap,f1,cr2,mq,(abs_le.mp d1).1]
  · nlinarith only [gap,f2,ao,mp,(abs_le.mp d2).2]

theorem anaMakeA (S : ℕ) (Y : ℤ) : ∃ A M : ℤ,
    |(A:ℝ)-((S:ℝ)/2-Y/8)| ≤ 1 ∧ 2*M=(S:ℤ)+A := by
  let w := ((S:ℝ)/2 + ((S:ℝ)/2-(Y:ℝ)/8)/2)
  let M : ℤ := round w
  refine ⟨2*M-S,M,?_,by ring⟩
  push_cast
  have id : 2*(M:ℝ)-S-((S:ℝ)/2-(Y:ℝ)/8)= -2*(w-(M:ℝ)) := by dsimp [w]; ring
  rw [id,abs_mul]
  norm_num
  linarith [abs_sub_round w]

theorem anaCountsMono {S : ℕ} {layout : AnaLayout S} {e e' : ℝ}
    (h : AnaCounts layout e) (hi : e ≤ e') : AnaCounts layout e' := by
  dsimp only [AnaCounts] at h ⊢
  exact ⟨by linarith only [h.1,hi],by linarith only [h.2.1,hi],by linarith only [h.2.2,hi]⟩

theorem anaUniformLayout (S : ℕ) (hs : 1000000000000000000 ≤ S) :
    ∃ layout : AnaLayout S, AnaCounts layout (6500*(S:ℝ)^(2/3:ℝ)) := by
  have sn : 0 < S := by omega
  have sp : 0 < (S:ℝ) := by exact_mod_cast sn
  obtain ⟨X,Y,ev,ny,nx⟩ := anaUniform S sn
  obtain ⟨U,V,yb,xb,ul,uh,vl,vh,cr1,cr2⟩ := anaCorner S X Y hs ny nx
  obtain ⟨A,M,aa,mx⟩ := anaMakeA S Y
  obtain ⟨L,he⟩ := ev
  obtain ⟨layout,hl⟩ := anaMakeLayout (A:=A) (M:=M) (L:=L) (hs:=by omega) yb xb
    ⟨ul,uh⟩ ⟨vl,vh⟩ aa mx (by omega) _ cr1 cr2
  refine ⟨layout,anaCountsMono hl ?_⟩
  let H := (S:ℝ)^(1/3:ℝ)
  have h1 : 1 ≤ H := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ S by omega)) (by norm_num)
  have h3 : H^3=(S:ℝ) := by dsimp [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul sp.le]; norm_num
  have h2 : H^2=(S:ℝ)^(2/3:ℝ) := by dsimp [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul sp.le]; norm_num
  change |(Y:ℝ)-anaHeight*S| ≤ 3*H at ny
  change |(X:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/S)| * H ≤ 202 at nx
  have ny2 := sq_le_sq' (abs_le.mp ny).1 (abs_le.mp ny).2
  have nx2 := mul_le_mul_of_nonneg_right nx (sq_nonneg H)
  change 2*((Y:ℝ)-anaHeight*S)^2+(S:ℝ)*|(X:ℝ)-(S:ℝ)*anaF ((Y:ℝ)/S)| +1+max 0 (6000*H^2) ≤ _
  rw [max_eq_right (by positivity), ← h2, ← h3]
  rw [← h3] at ny2 nx2
  nlinarith only [ny2,nx2,sq_le_sq' (by linarith only [h1] : -H ≤ 1) h1]

theorem anaSubLayout (N : ℕ) : ∃ S : ℕ, N ≤ S ∧ 1000000000000000000 ≤ S ∧
    ∃ layout : AnaLayout S, AnaCounts layout 30000 := by
  obtain ⟨q,ql,q4,p,pl,pu,approx,ny,nx⟩ := anaSubsequence (N+1000000000000000000)
  let S : ℕ := 192*q
  let Y : ℤ := 192*p
  let X : ℤ := 152*(q:ℤ)-74*p
  let A : ℤ := 96*(q:ℤ)-24*p
  let U : ℤ := 172*(q:ℤ)-37*p
  let V : ℤ := 96*(q:ℤ)
  let M : ℤ := 144*(q:ℤ)-12*p
  let L : ℤ := 96*p
  have qbig : (1000000000000000000:ℝ) ≤ q := by exact_mod_cast (show 1000000000000000000 ≤ q by omega)
  have qp : 0 < (q:ℝ) := by linarith only [qbig]
  have hs : 1000000000000000000 ≤ S := by dsimp [S]; omega
  have sr : (S:ℝ)=192*(q:ℝ) := by dsimp [S]; push_cast; rfl
  have yr : (Y:ℝ)=192*(p:ℝ) := by dsimp [Y]; push_cast; rfl
  have xr : (X:ℝ)=152*(q:ℝ)-74*(p:ℝ) := by dsimp [X]; push_cast; rfl
  have ar : (A:ℝ)=96*(q:ℝ)-24*(p:ℝ) := by dsimp [A]; push_cast; rfl
  have ur : (U:ℝ)=172*(q:ℝ)-37*(p:ℝ) := by dsimp [U]; push_cast; rfl
  have vr : (V:ℝ)=96*(q:ℝ) := by dsimp [V]; push_cast; rfl
  have hh : 7/10 < anaHeight ∧ anaHeight < 71/100 := by
    unfold anaHeight
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
    have := Real.sqrt_nonneg (5209:ℝ)
    constructor <;> nlinarith
  have ny' : |(Y:ℝ)-anaHeight*S| ≤ 1 := by
    rw [sr,yr]
    push_cast at ny
    nlinarith only [ny, mul_le_mul_of_nonneg_right (by linarith only [qbig] : (192:ℝ) ≤ q)
      (abs_nonneg (192*(p:ℝ)-anaHeight*(192*q)))]
  have yp := abs_le.mp ny'
  rw [yr,sr] at yp
  have p1 : 69/100*(q:ℝ) ≤ p ∧ (p:ℝ) ≤ 72/100*(q:ℝ) := by
    constructor <;> nlinarith only [yp.1,yp.2,qbig,
      mul_le_mul_of_nonneg_right hh.1.le qp.le,mul_le_mul_of_nonneg_right hh.2.le qp.le]
  have yb : 69/100*(S:ℝ) ≤ Y ∧ (Y:ℝ) ≤ 72/100*(S:ℝ) := by rw [yr,sr]; constructor <;> linarith only [p1.1,p1.2]
  have xb : 47/100*(S:ℝ) ≤ X ∧ (X:ℝ) ≤ 56/100*(S:ℝ) := by rw [xr,sr]; constructor <;> linarith only [p1.1,p1.2,qp]
  have ub : 2/3*(S:ℝ) ≤ U ∧ (U:ℝ) ≤ 5/6*(S:ℝ) := by rw [ur,sr]; constructor <;> linarith only [p1.1,p1.2,qp]
  have vb : 49/100*(S:ℝ) ≤ V ∧ (V:ℝ) ≤ 51/100*(S:ℝ) := by rw [vr,sr]; constructor <;> linarith only [qp]
  have ao : |(A:ℝ)-((S:ℝ)/2-Y/8)| ≤ 1 := by rw [ar,sr,yr]; ring_nf; norm_num
  have mx : 2*M=(S:ℤ)+A := by dsimp [M,S,A]; ring
  have my : 2*L=Y := by dsimp [L,Y]; ring
  have c1 : (S-X:ℝ)*S/4-0 ≤ ((U:ℝ)-X)*V := by rw [sr,xr,ur,vr]; ring_nf; rfl
  have c2 : (S-X:ℝ)*S/4-0 ≤ ((S:ℝ)-U)*(S-V) := by rw [sr,xr,ur,vr]; ring_nf; rfl
  obtain ⟨layout,hl⟩ := anaMakeLayout (hs:=by omega) yb xb ub vb ao mx my 0 c1 c2
  refine ⟨S,by dsimp [S]; omega,hs,layout,anaCountsMono hl ?_⟩
  have he : (Y:ℝ)/(S:ℝ)=(p:ℝ)/(q:ℝ) := by rw [yr,sr]; field_simp
  have ys := sq_le_sq' (abs_le.mp ny').1 (abs_le.mp ny').2
  push_cast at nx
  rw [he,sr,xr,max_self]
  rw [sr] at ys
  nlinarith only [ys,nx]

theorem anaError : ∃ E : ℕ → ℝ,
    (∀ N : ℕ, ∃ S : ℕ, N ≤ S ∧ 1000000000000000000 ≤ S ∧ E S ≤ 30000) ∧
    (∀ S : ℕ, 0 < S → 0 ≤ E S ∧ E S ≤ (10:ℝ)^36*(S:ℝ)^(2/3:ℝ)) ∧
    (∀ S : ℕ, S < 1000000000000000000 → E S=(S:ℝ)^2) ∧
    (∀ S : ℕ, 1000000000000000000 ≤ S → ∃ layout : AnaLayout S, AnaCounts layout (E S)) := by
  classical
  let E (S : ℕ) : ℝ := if S < 1000000000000000000 then (S:ℝ)^2 else
    if ∃ l : AnaLayout S, AnaCounts l 30000 then 30000 else 6500*(S:ℝ)^(2/3:ℝ)
  refine ⟨E,?_,?_,?_,?_⟩
  · intro N
    obtain ⟨S,sn,sh,l,hl⟩ := anaSubLayout N
    exact ⟨S,sn,sh,by simp [E,not_lt.mpr sh,show ∃ l : AnaLayout S, AnaCounts l 30000 from ⟨l,hl⟩]⟩
  · intro S sh
    have po : 1 ≤ (S:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ S by omega)) (by norm_num)
    by_cases small : S < 1000000000000000000
    · simp only [E,small,ite_true]
      have sr : (S:ℝ) ≤ 1000000000000000000 := by exact_mod_cast small.le
      constructor
      · positivity
      · nlinarith only [sq_le_sq' (by linarith only [Nat.cast_nonneg (α:=ℝ) S] : -(1000000000000000000:ℝ) ≤ S) sr,po]
    · simp only [E,small,ite_false]
      split <;> constructor <;> first | positivity | nlinarith only [po]
  · intro S small; simp [E,small]
  · intro S big
    simp only [E,not_lt.mpr big,ite_false]
    split
    · assumption
    · exact anaUniformLayout S big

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

private theorem anaPositive {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) {E : ℝ} (hc : AnaCounts p E)
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : anaR hn p ∈ yes)
    (hq : anaQ hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then anaU hn p else anaM hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℝ) ≤ (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2+E := by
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
  dsimp only [AnaCounts] at hc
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
    nlinarith only [hR,hc.2.2,fyn]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNyes yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(m.1.val-r.1.val)*(m.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av6,av7,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.2.2,fym]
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

private theorem anaSiteFacts {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) :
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

def anaSite {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) : List Bool → AnaGrid n
  | [] => anaR hn p
  | [true] => anaQ hn p
  | [false] => anaDual (anaQ hn p)
  | true :: q :: _ => if q then anaU hn p else anaM hn p
  | false :: q :: _ => anaDual (if !q then anaU hn p else anaM hn p)

theorem anaPolicySites {n : ℕ} (hn : 2 ≤ n) (p : AnaLayout (n+1)) {E : ℝ} (hc : AnaCounts p E) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2+E := by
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
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := anaSiteFacts pos p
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
  change ((anaFree yes no).card:ℝ) ≤ _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2
    exact anaPositive pos p hc yes no (y 1) (y 2) a0 a1 a2
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2
    rw [← anaDualCard yes no]
    apply anaPositive pos p hc (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2

theorem anaCoeffLe : anaC anaHeight ≤ 1 := by
  have hh : 7/10 < anaHeight ∧ anaHeight < 71/100 := by
    unfold anaHeight
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)
    have := Real.sqrt_nonneg (5209:ℝ)
    constructor <;> nlinarith
  unfold anaC
  nlinarith [mul_nonneg (sq_nonneg anaHeight) (show 0 ≤ 1-anaHeight by linarith),
    sq_le_sq' (show -anaHeight ≤ 7/10 by linarith) hh.1.le]

private theorem anaTiny {n : ℕ} (hn : 2 ≤ n) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2+((n:ℝ)+1)^2 := by
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let site (xs : List Bool) : AnaGrid n :=
    match xs.length with
    | 0 => (z,z)
    | 1 => (z,o)
    | _ => (o,z)
  refine ⟨site,?_⟩
  intro y
  constructor
  · have reads (f : Fin 3 → AnaGrid n) : List.ofFn f = [f 0,f 1,f 2] := by rfl
    rw [reads]
    simp [Leaf.query,site,z,o]
  · have card := Finset.card_le_univ (Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y))
    simp only [Fintype.card_prod,Fintype.card_fin,← pow_two] at card
    have b : (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2 := by exact_mod_cast card
    nlinarith only [b,mul_le_mul_of_nonneg_right anaCoeffLe (sq_nonneg ((n:ℝ)+1))]

theorem anaAllSites : ∃ E : ℕ → ℝ,
    (∀ N : ℕ, ∃ b : ℕ, N ≤ b ∧ 0 < b ∧ E b ≤ 30000) ∧
    ∀ b : ℕ, 0 < b → 0 ≤ E b ∧ E b ≤ (10:ℝ)^36*((b:ℝ)+2)^(2/3:ℝ) ∧
      ∃ site : List Bool → AnaGrid (b+1), ∀ y : Fin 3 → Bool,
        (List.ofFn (Leaf.query site y)).Nodup ∧
        (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
          ≤ ((b:ℝ)+1)^2-anaC anaHeight*((b:ℝ)+2)^2+E b := by
  obtain ⟨e,sub,bound,small,large⟩ := anaError
  refine ⟨fun b => e (b+2),?_,?_⟩
  · intro N
    obtain ⟨S,hN,hs,he⟩ := sub (N+2)
    exact ⟨S-2,by omega,by omega,by simpa only [Nat.sub_add_cancel (by omega : 2 ≤ S)] using he⟩
  intro b hb
  have bs := bound (b+2) (by omega)
  push_cast at bs
  refine ⟨bs.1,bs.2,?_⟩
  by_cases big : 1000000000000000000 ≤ b+2
  · obtain ⟨p,hp⟩ := large (b+2) big
    obtain ⟨site,good⟩ := anaPolicySites (n:=b+1) (by omega) p hp
    refine ⟨site,?_⟩
    intro y
    refine ⟨(good y).1,?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,show (b:ℝ)+1+1=(b:ℝ)+2 by ring] using (good y).2
  · dsimp only
    rw [small (b+2) (by omega)]
    obtain ⟨site,good⟩ := anaTiny (n:=b+1) (by omega)
    refine ⟨site,?_⟩
    intro y
    refine ⟨(good y).1,?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show (b:ℝ)+1+1=(b:ℝ)+2 by ring] using (good y).2

end

theorem tables_of_universal (universal : ∀ n : ℕ, 0 < n →
    (polValue (Finset.univ : Finset (Grid.Cell n)) Grid.down Grid.up 3 ∅ ∅ : ℝ) ≤
      anaC anaHeight*((n:ℝ)+1)^2) : Mesh.tableGoal := by
  classical
  obtain ⟨E,seq,allb⟩ := anaAllSites
  refine ⟨(10:ℝ)^36,by positivity,E,seq,?_⟩
  intro b hb
  obtain ⟨nonneg,eb,site,hsite⟩ := allb b hb
  refine ⟨nonneg,eb,?_⟩
  intro t z ht
  let n := b+1
  let r := 2*t+z-3
  let W := (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2
  let R (q : ℕ) := Leaf.recover (Mesh.small b) (Mesh.large b) Mesh.bAt Mesh.fAt t z q
  change ∃ Q : ℕ, (∀ q, Mesh.canRead b t z q (Mesh.idealsDrawn b) ↔ Q≤q) ∧
     3+(r:ℝ)*W ≤ (Q:ℝ) ∧ (Q:ℝ) ≤ 4+(r:ℝ)*(W+E b)
  have monotone {q q' : ℕ} (hq : R q) (le : q≤q') : R q' := Leaf.recover_mono hq le
  have upper (y : Fin 3 → Bool) : ((Leaf.uncertain site y).card:ℝ) ≤ W+E b := by
    have e := (hsite y).2
    dsimp only [W,n]
    push_cast
    change _ ≤ ((b:ℝ)+1)^2-anaC anaHeight*((b:ℝ)+1+1)^2+E b
    rw [show (b:ℝ)+1+1=(b:ℝ)+2 by ring]
    exact e
  let U := 4+(r:ℝ)*(W+E b)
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
  · exact (show (Q:ℝ) ≤ (⌊U⌋₊:ℝ) by exact_mod_cast Nat.find_min' ex feasible).trans (Nat.floor_le U0)

theorem tablesFromPolicyBound
    (ub : ∀ a : ℚ, 0≤a → a≤1/2 → ∀ q s v : PolPt, polUnit q → polUnit s → polUnit v →
      ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q v) : ℚ):ℝ) ≤ anaC anaHeight) :
    Mesh.tableGoal := by
  apply tables_of_universal
  intro n _
  apply Grid.rootReduce
  · intro u half
    exact Grid.finiteCanonical u half _ ub
  · apply mul_nonneg _ (sq_nonneg _)
    have lb := polCut anaHeight anaHeightEq anaHeightBounds.2.le
    change 0 ≤ polCubic anaHeight
    linarith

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

theorem fastUpper {a : ℚ} {q s t : PolPt} (bound : polBoxBound polInitial)
    (a0 : 0 ≤ a) (a1 : a ≤ 1/2) (uq : polUnit q) (us : polUnit s) (ut : polUnit t)
    (h : ℝ) (hh : 2*h^2-75*h+52=0) (h₁ : h ≤ 1) :
    ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤ polCubic h := by
  rcases le_total (48714/100000 : ℚ) (min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t)) with high|low
  · obtain ⟨above,_,left,right⟩ := bound ⟨a0,a1,uq.1,uq.2.1,uq.2.2.1,uq.2.2.2⟩ us ut high
    have byh := above.2
    change 1-a ≤ q.2 at byh
    have y : (1/4 : ℚ) ≤ q.2 := by linarith
    have lo : (1/4 : ℝ) ≤ (q.2 : ℝ) := by
      have hc := (Rat.cast_le (K:=ℝ)).mpr y
      norm_num at hc
      exact hc
    have hi : (q.2 : ℝ) ≤ 1 := by exact_mod_cast uq.2.2.2
    have mb : ((min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) : ℚ) : ℝ) ≤
        min (polYY q.1 q.2) (polYN a q.1 q.2) := by
      unfold polYY polYN
      exact_mod_cast (min_le_min left right)
    exact mb.trans ((polOpening a q.1 q.2 lo hi).trans (polPointwise h q.2 hh h₁ hi))
  · have small : (48714/100000:ℝ) < polCubic (53/75) := by norm_num [polCubic]
    have lifted := (Rat.cast_le (K:=ℝ)).mpr low
    push_cast at lifted
    exact lifted.trans (small.le.trans (polPointwise h (53/75) hh h₁ (by norm_num)))

theorem tablesFromFast : Mesh.tableGoal := by
  apply tablesFromPolicyBound
  intro a ha hb q s v hq hs hv
  exact fastUpper (a:=a) (q:=q) (s:=s) (t:=v) (by exact @fastNumberCertificate)
    ha hb hq hs hv anaHeight anaHeightEq anaHeightBounds.2.le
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

theorem locateTangent {S E X Y : ℝ} (hS : 0<S) (dy : (Y-locHeight*S)^2 ≤ E)
    (dx : |X-S*polSecond (Y/S)| ≤ 4*E/S) :
    |X-(S*polSecond locHeight+(-7/6+locHeight/24)*(Y-locHeight*S))| ≤ 5*E/S := by
  let line := S*polSecond locHeight+(-7/6+locHeight/24)*(Y-locHeight*S)
  have quad : S*polSecond (Y/S)-line = (Y-locHeight*S)^2/(48*S) := by
    unfold line polSecond
    field_simp
    ring
  have delta : 0≤S*polSecond (Y/S)-line := by rw [quad]; positivity
  have err : 0≤E := (sq_nonneg _).trans dy
  change |X-line| ≤ _
  calc
    _ = |(X-S*polSecond (Y/S))+(S*polSecond (Y/S)-line)| := by congr 1; ring
    _ ≤ |X-S*polSecond (Y/S)|+|S*polSecond (Y/S)-line| := abs_add_le .. 
    _ ≤ 4*E/S+E/(48*S) := by
      rw [abs_of_nonneg delta,quad]
      exact add_le_add dx (div_le_div_of_nonneg_right dy (by positivity))
    _ ≤ 5*E/S := by
      apply (le_div_iff₀ hS).mpr
      field_simp
      linarith only [err]


noncomputable def sepSlope : ℝ := -7/6+((75-Real.sqrt 5209)/4)/24

private theorem sepDisc (u : ℚ) : (u:ℝ)^2 ≠ 5209 := by
  have hi : Irrational (Real.sqrt (5209:ℝ)) := by
    simpa using (irrational_sqrt_natCast_iff (n:=5209)).mpr (by decide +kernel)
  intro eq
  have e := congrArg Real.sqrt eq
  rw [Real.sqrt_sq_eq_abs,← Rat.cast_abs] at e
  exact hi.ne_rat |u| e.symm

theorem slopeGap (m l : ℤ) (hm : m ≠ 0) (near : |(l:ℝ)-sepSlope*(m:ℝ)| ≤ 1) :
    1 ≤ 121*|(m:ℝ)| * |(l:ℝ)-sepSlope*(m:ℝ)| := by
  let z : ℤ := 48*l^2+37*l*m-20*m^2
  have zz : z ≠ 0 := by
    intro eq
    have e : 48*(l:ℝ)^2+37*(l:ℝ)*(m:ℝ)-20*(m:ℝ)^2=0 := by exact_mod_cast eq
    apply sepDisc ((96*(l:ℚ)+37*(m:ℚ))/(m:ℚ))
    push_cast
    field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast hm]
    linear_combination 192*e
  have zl : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (Int.one_le_abs zz)
  have ml : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (Int.one_le_abs hm)
  let d := (l:ℝ)-sepSlope*(m:ℝ)
  let s := Real.sqrt 5209
  have ss : s^2=5209 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sb : s ≤ 73 := by nlinarith
  have fact : (z:ℝ) = d*(48*d-s*(m:ℝ)) := by
    dsimp [z,d,s,sepSlope]
    push_cast
    dsimp [s] at ss
    linear_combination (m:ℝ)^2/192*ss
  have upper : |48*d-s*(m:ℝ)| ≤ 121*|(m:ℝ)| := by
    calc
      |48*d-s*(m:ℝ)| ≤ |48*d|+|s*(m:ℝ)| := abs_sub _ _
      _ = 48*|d|+s*|(m:ℝ)| := by rw [abs_mul,abs_mul,abs_of_nonneg s0]; norm_num
      _ ≤ 48*1+73*|(m:ℝ)| := add_le_add (mul_le_mul_of_nonneg_left near (by norm_num))
        (mul_le_mul_of_nonneg_right sb (abs_nonneg _))
      _ ≤ 121*|(m:ℝ)| := by linarith
  rw [fact,abs_mul] at zl
  change 1 ≤ 121*|(m:ℝ)| * |d|
  rw [mul_comm (121*|(m:ℝ)|)]
  exact zl.trans (mul_le_mul_of_nonneg_left upper (abs_nonneg d))

namespace Mesh
noncomputable def budget (S t z : ℕ) : ℕ := by
  classical
  let b := S-2
  exact if h : ∃ v : ℕ, ∀ q, canRead b t z q (idealsDrawn b) ↔ v≤q then h.choose else 0

theorem budgetSpec {b t z : ℕ} (hb : 0<b) (ht : 2≤t) (q : ℕ) :
    canRead b t z q (idealsDrawn b) ↔ budget (b+2) t z ≤ q := by
  classical
  obtain ⟨_,_,_,_,allb⟩ := tablesFromFast
  obtain ⟨_,_,table⟩ := allb b hb
  obtain ⟨v,good,_,_⟩ := table t z ht
  have ex : ∃ v : ℕ, ∀ q, canRead b t z q (idealsDrawn b) ↔ v≤q := ⟨v,good⟩
  simpa only [budget,Nat.add_sub_cancel,dif_pos ex] using ex.choose_spec q

theorem physicalBudget {b : ℕ} (hb : 0<b) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
       ∀ q : Nat, works q ↔ budget (b+2) t z ≤ q)) := by
  classical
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
    intro q
    have core := (physical_game_iff b t z q).trans (budgetSpec hb ht q)
    convert core using 1
    simp only [canRead,fits,legal,path,probes,profileOK,spent,← ok_on_view,← fixed_fin,side,agree]
    congr!
end Mesh


namespace Mesh
noncomputable def density : ℝ := (5209*Real.sqrt 5209-375203)/1536

theorem densityEq : anaC anaHeight = density := by
  unfold anaC anaHeight density
  linear_combination -(Real.sqrt 5209)/3072 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)

end Mesh


namespace Leaf
variable {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]

noncomputable def bankCore (r : ℕ) (free : Finset X) : List X :=
  free.toList.flatMap (fun x => List.replicate r x)

theorem coreLength (r : ℕ) (free : Finset X) : (bankCore r free).length = r*free.card := by
  simp [bankCore,List.length_flatMap,Nat.mul_comm]

theorem coreCount {r : ℕ} {free : Finset X} {x : X} (hx : x∈free) :
    (bankCore r free).count x = r := by
  have a := repeatCount (r:=r) (e:=x) hx
  change (x :: bankCore r free).count x = r + (if x=x then 1 else 0) at a
  simpa using a

theorem mixedPenalty (bot top : X) (least : ∀ y, bot ≤ y) (greatest : ∀ y, y ≤ top)
    {yes no I : Finset X} (hy : yes.Nonempty) (hn : no.Nonempty)
    (fi : fits (lower yes) (upper no) I) : penalty bot top I = 2 := by
  obtain ⟨ii,sy,sn⟩ := (fits_iff yes no I).mp fi
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hn
  have inBot := ii (least a) (sy ha)
  have outTop : top ∉ I := fun mem => (Finset.disjoint_left.mp sn hb) (ii (greatest b) mem)
  simp [penalty,inBot,outTop]

theorem mixedBank (base full : X → A) (sep : ∀ x, base x ≠ full x)
    (bot top : X) (least : ∀ y, bot ≤ y) (greatest : ∀ y, y ≤ top)
    (t z : ℕ) (ht : 2≤t) {yes no I J : Finset X}
    (hy : yes.Nonempty) (hn : no.Nonempty) (fi : fits (lower yes) (upper no) I)
    (fj : fits (lower yes) (upper no) J) (diff : I≠J) :
    let bank := bankCore (2*t+z-3) (upper no \ lower yes)
    ∀ ans, terminalLegal t z (penalty bot top I) bank (encode base full I) ans →
      ¬ terminalLegal t z (penalty bot top J) bank (encode base full J) ans := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, ¬ (x∈I ↔ x∈J) := by by_contra! all; exact diff (Finset.ext all)
  apply terminalSeparate _ _ _ _ _ _ _ x ((encode_ne base full sep).mpr hx)
  rw [coreCount (forkFree fi fj hx), mixedPenalty bot top least greatest hy hn fi,
    mixedPenalty bot top least greatest hy hn fj]
  omega

end Leaf

namespace Leaf
open scoped Classical
variable {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]

def mixed (site : List Bool → X) (y : Fin 3 → Bool) : Prop :=
  (yesSites site y).Nonempty ∧ (noSites site y).Nonempty

theorem recoverByLeaf (bot top : X) (least : ∀ x, bot≤x) (greatest : ∀ x, x≤top)
    (base full : X → A) (sep : ∀ x, base x ≠ full x) (t z q : ℕ) (ht : 2≤t)
    (site : List Bool → X) (nd : ∀ y, (List.ofFn (query site y)).Nodup)
    (cost : ∀ y, compatible site y →
      3+(2*t+z-3)*(uncertain site y).card+(if mixed site y then 0 else 1) ≤ q) :
    recover bot top base full t z q := by
  classical
  let bank y := if mixed site y then bankCore (2*t+z-3) (uncertain site y)
    else repeatBank (2*t+z-3) (uncertain site y) (extra bot top (yesSites site y))
  refine ⟨site,bank,nd,?_,?_⟩
  · intro I ii y tr
    have fi := (fits_iff _ _ _).mpr ⟨ii,tr⟩
    have h := cost y (fi.2.1.trans fi.2.2)
    by_cases mix : mixed site y
    · simpa [bank,mix,coreLength] using h
    · simp [bank,mix,repeatLength] at h ⊢
      omega
  · intro I J ii ij y si sj ans lp lq
    by_contra diff
    have fi := (fits_iff _ _ _).mpr ⟨ii,si⟩
    have fj := (fits_iff _ _ _).mpr ⟨ij,sj⟩
    by_cases mix : mixed site y
    · simp only [bank,if_pos mix] at lp lq
      exact mixedBank base full sep bot top least greatest t z ht mix.1 mix.2 fi fj diff ans lp lq
    · simp only [bank,if_neg mix] at lp lq
      exact terminalUpper base full sep bot top least greatest t z ht _ _ (readSites site y)
        I J fi fj diff ans lp lq
end Leaf

noncomputable def readP {S : ℕ} (p : AnaLayout S) : ℝ :=
  (p.X:ℝ)*p.Y+((S:ℝ)-p.X)*S/4
noncomputable def readM {S : ℕ} (p : AnaLayout S) : ℝ :=
  (p.A:ℝ)*(S-p.A)+((S:ℝ)-p.X)*(S-p.Y)+((S:ℝ)-p.A)*p.Y/4

theorem sharpPositive {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) (centerX : 2*p.U=(n:ℤ)+1+p.X) (centerY : 2*p.V=(n:ℤ)+1)
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : anaR hn p ∈ yes)
    (hq : anaQ hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then anaU hn p else anaM hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℝ) ≤ (n:ℝ)^2-(if qbit then readP p else readM p) := by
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
  have ux : 2*(p.U:ℝ)=(n:ℝ)+1+p.X := by exact_mod_cast centerX
  have vy : 2*(p.V:ℝ)=(n:ℝ)+1 := by exact_mod_cast centerY
  have yplus : ((p.U:ℝ)-p.X)*p.V=(((n:ℝ)+1)-p.X)*((n:ℝ)+1)/4 := by
    linear_combination (p.V:ℝ)/2*ux+((n:ℝ)+1-p.X)/4*vy
  have yminus : (((n:ℝ)+1)-p.U)*(((n:ℝ)+1)-p.V)=(((n:ℝ)+1)-p.X)*((n:ℝ)+1)/4 := by
    linear_combination -(((n:ℝ)+1)-p.V)/2*ux-((n:ℝ)+1-p.X)/4*vy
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
    simp only [Bool.false_eq_true,ite_false,ite_true,readM,readP,Nat.cast_add,Nat.cast_one] at ⊢
    nlinarith only [hR,fyn]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNyes yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(m.1.val-r.1.val)*(m.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av6,av7,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,readM,readP,Nat.cast_add,Nat.cast_one] at ⊢
    nlinarith only [hR,fym]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYno yes no (q:=q) (z:=u) hq hz (by omega)
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(n-u.1.val)*(n-u.2.val):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av10,av11,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,readM,readP,Nat.cast_add,Nat.cast_one] at ⊢
    nlinarith only [hR,yminus]
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYyes yes no (q:=q) (z:=u) hq hz
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(u.1.val-q.1.val)*(u.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av12,av13,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,readM,readP,Nat.cast_add,Nat.cast_one] at ⊢
    nlinarith only [hR,yplus]

theorem sharpSiteFacts {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) :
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

theorem sharpSites {n : ℕ} (hn : 2 ≤ n) (p : AnaLayout (n+1)) (cx : 2*p.U=(n:ℤ)+1+p.X) (cy : 2*p.V=(n:ℤ)+1) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2-(if y 0=y 1 then readP p else readM p) := by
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
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := sharpSiteFacts pos p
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
  change ((anaFree yes no).card:ℝ) ≤ _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2
    have g := sharpPositive pos p cx cy yes no (y 1) (y 2) a0 a1 a2
    cases e : y 1 <;> simpa [a,e] using g
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2
    rw [← anaDualCard yes no]
    have adapt : (if false=y 1 then readP p else readM p) = (if !(y 1) then readP p else readM p) := by
      cases e : y 1 <;> simp [a,e]
    rw [adapt]
    apply sharpPositive pos p cx cy (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2

namespace Leaf
theorem mixedOfBits {X : Type*} [DecidableEq X] (site : List Bool → X)
    (y : Fin 3 → Bool) (neq : y 0 ≠ y 1) : mixed site y := by
  have yes {i : Fin 3} (h : y i = true) : (yesSites site y).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)⟩
  have no {i : Fin 3} (h : y i = false) : (noSites site y).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)⟩
  cases a : y 0 <;> cases b : y 1
  · exact (neq (a.trans b.symm)).elim
  · exact ⟨yes b,no a⟩
  · exact ⟨yes a,no b⟩
  · exact (neq (a.trans b.symm)).elim
end Leaf

namespace Mesh
theorem centeredPrice {b t z : ℕ} (hb : 0<b) (ht : 2≤t) (p : AnaLayout (b+1+1))
    (cx : 2*p.U=((b+1:ℕ):ℤ)+1+p.X) (cy : 2*p.V=((b+1:ℕ):ℤ)+1) :
    let r : ℝ := ((2*t+z-3:ℕ):ℝ)
    (budget (b+2) t z:ℝ) ≤ 4+r*(((b+1:ℕ):ℝ)^2-readP p)+max 0 (r*(readP p-readM p)-1) := by
  classical
  let r := 2*t+z-3
  let K := max 0 ((r:ℝ)*(readP p-readM p)-1)
  let U := 4+(r:ℝ)*(((b+1:ℕ):ℝ)^2-readP p)+K
  obtain ⟨site,hs⟩ := sharpSites (by omega : 2≤b+1) p cx cy
  have price (y : Fin 3 → Bool) :
      ((3+r*(Leaf.uncertain site y).card+(if Leaf.mixed site y then 0 else 1):ℕ):ℝ) ≤ U := by
    have step := (hs y).2
    change ((Leaf.uncertain site y).card:ℝ) ≤ _ at step
    by_cases eq : y 0=y 1
    · rw [if_pos eq] at step
      have bound := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg r (α:=ℝ))
      push_cast at bound
      have kn : 0≤K := le_max_left _ _
      dsimp only [U]
      split <;> push_cast <;> linarith only [bound,kn]
    · rw [if_neg eq] at step
      have bound := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg r (α:=ℝ))
      push_cast at bound
      have kl : (r:ℝ)*(readP p-readM p)-1≤K := le_max_right _ _
      rw [if_pos (Leaf.mixedOfBits _ _ eq)]
      dsimp only [U]
      push_cast
      linarith only [bound,kl]
  have u0 : 0≤U := (Nat.cast_nonneg _).trans (price (fun _ => false))
  have q : budget (b+2) t z ≤ ⌊U⌋₊ := by
    apply (budgetSpec hb ht _).mp
    apply (mesh_recover ..).mpr
    apply Leaf.recoverByLeaf (small b) (large b) smallest largest bAt fAt sepAt t z _ ht site (fun y => (hs y).1)
    intro y _
    exact (Nat.le_floor_iff u0).mpr (price y)
  exact ((Nat.cast_le (α:=ℝ)).mpr q).trans (Nat.floor_le u0)
end Mesh

namespace Leaf
variable {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]

omit [Fintype X] [PartialOrder X] in
theorem singleCount (t z : ℕ) (ht : 2≤t) (bank : List X) (x : X) (I J : X → A)
    (i j : ℕ) (hi : i≤2) (hj : j≤2) (only : ∀ y, I y≠J y → y=x)
    (sep : ∀ ans, terminalLegal t z i bank I ans → ¬terminalLegal t z j bank J ans) :
    2*t+z+1-i-j ≤ bank.count x := by
  by_contra! short
  have cap : bank.count x≤z+(t-i)+(t-j) := by omega
  obtain ⟨ans,len,eras,u,v⟩ := exists_ans_of_count_le I J (fun o => decide (o=none)) (by simp)
    (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2)) (by simp) x only bank z (t-i) (t-j) cap
  exact sep ans ⟨len,eras,by omega⟩ ⟨len,eras,by omega⟩

omit [Fintype X] [PartialOrder X] in
theorem sumSurcharge (r : ℕ) (free : Finset X) (bank : List X) {e : X} (he : e∈free)
    (all : ∀ x∈free, r≤bank.count x) (extra : r+1≤bank.count e) :
    r*free.card+1 ≤ bank.length := by
  classical
  have hl : ∀ x∈free, r+(if x=e then 1 else 0)≤bank.count x := by
    intro x hx
    by_cases eq : x=e
    · subst x; simpa using extra
    · simpa [eq] using all x hx
  have sum := Finset.sum_le_sum hl
  calc
    _ = ∑ x∈free, (r+(if x=e then 1 else 0)) := by simp [Finset.sum_add_distrib,he,Nat.mul_comm]
    _ ≤ _ := sum
    _ ≤ _ := listCountBound free bank

theorem extremePair (bot top : X) (least : ∀ y, bot≤y) (greatest : ∀ y, y≤top)
    (yes no : Finset X) {e : X}
    (pure : (yes=∅ ∧ e=bot) ∨ (no=∅ ∧ e=top)) (he : e∈upper no \ lower yes) :
    ∃ I J : Finset X, fits (lower yes) (upper no) I ∧ fits (lower yes) (upper no) J ∧
      e∉I ∧ e∈J ∧ (∀ x, x≠e → (x∈I ↔ x∈J)) ∧
      penalty bot top I+penalty bot top J≤3 := by
  classical
  obtain ⟨eu,el⟩ := Finset.mem_sdiff.mp he
  rcases pure with ⟨rfl,eq⟩|⟨rfl,eq⟩
  · subst e
    have emp : lower (∅ : Finset X)=∅ := by ext; simp [lower]
    rw [emp]
    have si : ideal ({bot} : Finset X) := by
      intro x y xy hy
      have hy' : y=bot := Finset.mem_singleton.mp hy
      exact Finset.mem_singleton.mpr (le_antisymm (hy' ▸ xy) (least x))
    refine ⟨∅,{bot},⟨fun _ _ _ m => (Finset.notMem_empty _ m).elim,by simp,by simp⟩,
      ⟨si,by simp,Finset.singleton_subset_iff.mpr eu⟩,by simp,by simp,?_,?_⟩
    · intro x hx; simp [hx]
    · have h := penalty_le bot top ({bot} : Finset X)
      simp [penalty] at ⊢
      split <;> omega
  · subst e
    have univ : upper (∅ : Finset X)=Finset.univ := by ext; simp [upper]
    rw [univ]
    let I := (Finset.univ : Finset X).erase top
    have ii : ideal I := by
      intro x y xy hy
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      rintro rfl
      exact (Finset.mem_erase.mp hy).1 (le_antisymm (greatest y) xy)
    have inside : lower yes ⊆ I := by
      intro x h
      exact Finset.mem_erase.mpr ⟨fun eq => el (eq ▸ h),Finset.mem_univ _⟩
    refine ⟨I,Finset.univ,⟨ii,inside,Finset.subset_univ _⟩,
      ⟨fun _ _ _ _ => Finset.mem_univ _,Finset.subset_univ _,Finset.Subset.rfl⟩,
      by simp [I],Finset.mem_univ _,?_,?_⟩
    · intro x hx; simp [I,hx]
    · have h := penalty_le bot top I
      have u : penalty bot top (Finset.univ : Finset X) = 1 := by simp [penalty]
      omega
end Leaf

namespace Leaf
open scoped Classical in
noncomputable def pureTip {X : Type*} [DecidableEq X] (bot top : X)
    (site : List Bool → X) (y : Fin 3 → Bool) : ℕ :=
  if (yesSites site y=∅ ∧ bot∉noSites site y) ∨
    (noSites site y=∅ ∧ top∉yesSites site y) then 1 else 0

theorem recoverLowerPure {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot≤x) (greatest : ∀ x, x≤top) (base full : X → A)
    (t z q : ℕ) (ht : 2≤t) (ok : recover bot top base full t z q) :
    ∃ site : List Bool → X, (∀ y, (List.ofFn (query site y)).Nodup) ∧
      ∀ y, compatible site y →
        3+(2*t+z-3)*(uncertain site y).card+pureTip bot top site y≤q := by
  classical
  obtain ⟨site,bank,nd,total,sep⟩ := ok
  refine ⟨site,nd,?_⟩
  intro y inc
  let Yes := yesSites site y
  let No := noSites site y
  let free := uncertain site y
  have fl : fits (lower Yes) (upper No) (lower Yes) := ⟨lower_ideal Yes,Finset.Subset.rfl,inc⟩
  have ab := (fits_iff Yes No _).mp fl
  have bound := total _ ab.1 y ab.2
  have cut (x : X) (I J : Finset X) (fi : fits (lower Yes) (upper No) I)
      (fj : fits (lower Yes) (upper No) J) (ni : x∉I) (mj : x∈J)
      (only : ∀ v, v≠x → (v∈I ↔ v∈J)) :
      2*t+z+1-penalty bot top I-penalty bot top J ≤ (bank y).count x := by
    obtain ⟨ii,si⟩ := (fits_iff Yes No _).mp fi
    obtain ⟨ij,sj⟩ := (fits_iff Yes No _).mp fj
    apply singleCount t z ht (bank y) x (encode base full I) (encode base full J) _ _
      (penalty_le _ _ _) (penalty_le _ _ _)
    · intro v dif
      by_contra neq
      exact dif (by simp only [encode,only v neq])
    · intro ans lp lq
      exact ni ((sep I J ii ij y si sj ans lp lq).symm ▸ mj)
  have all x (mem : x∈free) : 2*t+z-3≤(bank y).count x := by
    obtain ⟨I,J,fi,fj,ni,mj,only⟩ := adjacent (lower_ideal Yes) (upper_ideal No) inc mem
    have h := cut x I J fi fj ni mj only
    have ip := penalty_le bot top I
    have jp := penalty_le bot top J
    omega
  have ordinary : (2*t+z-3)*free.card≤(bank y).length := calc
    _ = ∑ _x∈free,(2*t+z-3) := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈free,(bank y).count x := Finset.sum_le_sum all
    _ ≤ _ := listCountBound _ _
  have extra (e : X) (pure : (Yes=∅ ∧ e=bot) ∨ (No=∅ ∧ e=top)) (he : e∈free) :
      (2*t+z-3)*free.card+1≤(bank y).length := by
    obtain ⟨I,J,fi,fj,ni,mj,only,edge⟩ := extremePair bot top least greatest Yes No pure he
    apply sumSurcharge _ free (bank y) he all
    have h := cut e I J fi fj ni mj only
    omega
  change 3+(2*t+z-3)*free.card+pureTip bot top site y≤q
  unfold pureTip
  split
  · next condition =>
      rcases condition with ⟨emp,hb⟩ | ⟨emp,ht'⟩
      · have heq : Yes=∅ := emp
        have he : bot∈free := by
          change bot∈upper No \ lower Yes
          rw [heq]
          apply Finset.mem_sdiff.mpr
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp [lower]⟩
          rintro ⟨v,hv,hle⟩
          exact hb ((le_antisymm hle (least v)) ▸ hv)
        have h := extra bot (Or.inl ⟨heq,rfl⟩) he
        omega
      · have heq : No=∅ := emp
        have he : top∈free := by
          change top∈upper No \ lower Yes
          rw [heq]
          refine Finset.mem_sdiff.mpr ⟨by simp [upper],?_⟩
          intro h
          obtain ⟨v,hv,hle⟩ := (Finset.mem_filter.mp h).2
          exact ht' ((le_antisymm (greatest v) hle) ▸ hv)
        have h := extra top (Or.inr ⟨heq,rfl⟩) he
        omega
  · omega
theorem pureTip_true {X : Type*} [DecidableEq X] (bot top : X) (site : List Bool → X)
    (avoid : ∀ i, query site (fun _ => true) i ≠ top) :
    pureTip bot top site (fun _ => true)=1 := by
  classical
  have yes : top∉yesSites site (fun _ => true) := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact avoid i hi
  have no : noSites site (fun _ => true)=∅ := by simp [noSites]
  simp [pureTip,no,yes]

theorem pureTip_false {X : Type*} [DecidableEq X] (bot top : X) (site : List Bool → X)
    (avoid : ∀ i, query site (fun _ => false) i ≠ bot) :
    pureTip bot top site (fun _ => false)=1 := by
  classical
  have no : bot∉noSites site (fun _ => false) := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact avoid i hi
  have yes : yesSites site (fun _ => false)=∅ := by simp [yesSites]
  simp [pureTip,no,yes]

end Leaf

namespace Grid
open Finset

def three (a b c : Bool) : Fin 3 → Bool := ![a,b,c]

def forcedDn {n : ℕ} (p q s : Cell n) (a b c : Bool) : Finset (Cell n) :=
  addDown (addDown (addDown ∅ p a) q b) s c

def forcedUp {n : ℕ} (p q s : Cell n) (a b c : Bool) : Finset (Cell n) :=
  addUp (addUp (addUp ∅ p a) q b) s c

theorem prefixSets {n : ℕ} (site : List Bool → Cell n) (a b c : Bool) :
    let y := three a b c
    let p := site []
    let q := site [a]
    let s := site [a,b]
    Leaf.lower (Leaf.yesSites site y)=forcedDn p q s a b c ∧
    Leaf.upper (Leaf.noSites site y)=(forcedUp p q s a b c)ᶜ := by
  let y := three a b c
  have triple {P : Fin 3 → Prop} : (∃ i,P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
    constructor
    · rintro ⟨i,h⟩; fin_cases i <;> tauto
    · rintro (h|h|h); exact ⟨0,h⟩; exact ⟨1,h⟩; exact ⟨2,h⟩
  have q0 : Leaf.query site y 0=site [] := rfl
  have q1 : Leaf.query site y 1=site [a] := rfl
  have q2 : Leaf.query site y 2=site [a,b] := rfl
  have aa : y 0=a := rfl
  have bb : y 1=b := rfl
  have cc : y 2=c := rfl
  change Leaf.lower (Leaf.yesSites site y)=_ ∧ Leaf.upper (Leaf.noSites site y)=_
  constructor
  · ext x
    rw [memYesClose,triple,q0,q1,q2,aa,bb,cc]
    cases a <;> cases b <;> cases c <;> simp [forcedDn,addDown,memDown] <;> tauto
  · ext x
    rw [memNoClose,triple,q0,q1,q2,aa,bb,cc]
    cases a <;> cases b <;> cases c <;> simp [forcedUp,addUp,memUp] <;> tauto

end Grid

namespace Grid
def queryPrice (b r q : ℕ) (site : List Bool → Cell (b+1)) : Prop :=
  (∀ y, (List.ofFn (Leaf.query site y)).Nodup) ∧ ∀ y, Leaf.compatible site y →
    3+r*(Leaf.uncertain site y).card+Leaf.pureTip (Mesh.small b) (Mesh.large b) site y≤q

def flipSite {n : ℕ} (site : List Bool → Cell n) := fun l => flipAxis (site l)
def oppSite {n : ℕ} (site : List Bool → Cell n) := fun (l : List Bool) => opposite (site (l.map Bool.not))
def oppBits (y : Fin 3 → Bool) := fun i => !(y i)
theorem queryFlip {n : ℕ} (site : List Bool → Cell n) (y : Fin 3 → Bool) (i : Fin 3) :
    Leaf.query (flipSite site) y i = flipAxis (Leaf.query site y i) := rfl
theorem queryOpp {n : ℕ} (site : List Bool → Cell n) (y : Fin 3 → Bool) (i : Fin 3) :
    Leaf.query (oppSite site) y i = opposite (Leaf.query site (oppBits y) i) := by
  fin_cases i <;> rfl

theorem tipFormula {X : Type*} [DecidableEq X] (lo hi : X) (s : List Bool → X) (y : Fin 3 → Bool) :
    Leaf.pureTip lo hi s y=
      if ((¬∃ i, y i=true) ∧ (¬∃ i, y i=false ∧ Leaf.query s y i=lo)) ∨
         ((¬∃ i, y i=false) ∧ (¬∃ i, y i=true ∧ Leaf.query s y i=hi)) then 1 else 0 := by
  classical
  unfold Leaf.pureTip
  congr 1
  simp [Leaf.yesSites,Leaf.noSites,Finset.ext_iff]
  
theorem markedFlip {b : ℕ} (u : Cell (b+1)) :
    (flipAxis u=Mesh.small b ↔ u=Mesh.small b) ∧ (flipAxis u=Mesh.large b ↔ u=Mesh.large b) := by
  have lo : flipAxis (Mesh.small b)=Mesh.small b := rfl
  have hi : flipAxis (Mesh.large b)=Mesh.large b := rfl
  constructor
  · rw [←lo]; exact flipAxis.injective.eq_iff
  · rw [←hi]; exact flipAxis.injective.eq_iff

theorem markedOpp {b : ℕ} (u : Cell (b+1)) :
    (opposite u=Mesh.small b ↔ u=Mesh.large b) ∧ (opposite u=Mesh.large b ↔ u=Mesh.small b) := by
  have lo : opposite (Mesh.small b)=Mesh.large b := by simp [Mesh.small,Mesh.large,opposite]
  have hi : opposite (Mesh.large b)=Mesh.small b := by simp [Mesh.small,Mesh.large,opposite]
  constructor
  · rw [←hi]; exact opposite.injective.eq_iff
  · rw [←lo]; exact opposite.injective.eq_iff

theorem tipsFlip {b : ℕ} (s : List Bool → Cell (b+1)) (y : Fin 3 → Bool) :
    Leaf.pureTip (Mesh.small b) (Mesh.large b) (flipSite s) y=
    Leaf.pureTip (Mesh.small b) (Mesh.large b) s y := by
  rw [tipFormula,tipFormula]
  simp only [queryFlip,(markedFlip _).1,(markedFlip _).2]

theorem tipsOpp {b : ℕ} (s : List Bool → Cell (b+1)) (y : Fin 3 → Bool) :
    Leaf.pureTip (Mesh.small b) (Mesh.large b) (oppSite s) y=
    Leaf.pureTip (Mesh.small b) (Mesh.large b) s (oppBits y) := by
  rw [tipFormula,tipFormula]
  simp only [queryOpp,(markedOpp _).1,(markedOpp _).2,oppBits,Bool.not_eq_true',Bool.not_eq_false']
  simp only [or_comm]

theorem flipOrder {n : ℕ} (u v : Cell n) : flipAxis u ≤ flipAxis v ↔ u≤v := by
  simp [Prod.le_def,flipAxis,and_comm]
theorem oppOrder {n : ℕ} (u v : Cell n) : opposite u ≤ opposite v ↔ v≤u := by
  simp [Prod.le_def,opposite]
theorem flipNodes {n : ℕ} (s : List Bool → Cell n) (y : Fin 3 → Bool) (u : Cell n) :
    (flipAxis u ∈ Leaf.lower (Leaf.yesSites (flipSite s) y) ↔ u∈Leaf.lower (Leaf.yesSites s y)) ∧
    (flipAxis u ∈ Leaf.upper (Leaf.noSites (flipSite s) y) ↔ u∈Leaf.upper (Leaf.noSites s y)) := by
  simp only [memYesClose,memNoClose,queryFlip,flipOrder,and_self,iff_self]
theorem oppNodes {n : ℕ} (s : List Bool → Cell n) (y : Fin 3 → Bool) (u : Cell n) :
    (opposite u ∈ Leaf.lower (Leaf.yesSites (oppSite s) y) ↔ u∉Leaf.upper (Leaf.noSites s (oppBits y))) ∧
    (opposite u ∈ Leaf.upper (Leaf.noSites (oppSite s) y) ↔ u∉Leaf.lower (Leaf.yesSites s (oppBits y))) := by
  classical
  simp only [memYesClose,memNoClose,queryOpp,oppOrder,oppBits,Bool.not_eq_true',Bool.not_eq_false',
    not_not,iff_self,and_self]

theorem flipPrice {b r q : ℕ} {s : List Bool → Cell (b+1)} (hp : queryPrice b r q s) :
    queryPrice b r q (flipSite s) := by
  classical
  constructor
  · intro y
    rw [show Leaf.query (flipSite s) y = flipAxis ∘ Leaf.query s y from funext (queryFlip s y),←List.map_ofFn]
    exact (hp.1 y).map flipAxis.injective
  · intro y hc
    have compatible : Leaf.compatible s y := by
      intro u hu
      exact (flipNodes s y u).2.mp (hc ((flipNodes s y u).1.mpr hu))
    have eq : (Leaf.uncertain s y).image flipAxis=Leaf.uncertain (flipSite s) y := by
      apply imageDomain
      intro u
      simp only [Leaf.uncertain,Finset.mem_sdiff, (flipNodes s y u).1,(flipNodes s y u).2]
    have card := Finset.card_image_of_injective (Leaf.uncertain s y) flipAxis.injective
    rw [eq] at card
    rw [card,tipsFlip]
    exact hp.2 y compatible

theorem oppPrice {b r q : ℕ} {s : List Bool → Cell (b+1)} (hp : queryPrice b r q s) :
    queryPrice b r q (oppSite s) := by
  classical
  constructor
  · intro y
    rw [show Leaf.query (oppSite s) y = opposite ∘ Leaf.query s (oppBits y) from funext (queryOpp s y),←List.map_ofFn]
    exact (hp.1 (oppBits y)).map opposite.injective
  · intro y hc
    have compatible : Leaf.compatible s (oppBits y) := by
      intro u hu
      by_contra h
      exact (oppNodes s y u).2.mp (hc ((oppNodes s y u).1.mpr h)) hu
    have eq : (Leaf.uncertain s (oppBits y)).image opposite=Leaf.uncertain (oppSite s) y := by
      apply imageDomain
      intro u
      simp only [Leaf.uncertain,Finset.mem_sdiff, (oppNodes s y u).1,(oppNodes s y u).2,not_not]
      exact and_comm
    have card := Finset.card_image_of_injective (Leaf.uncertain s (oppBits y)) opposite.injective
    rw [eq] at card
    rw [card,tipsOpp]
    exact hp.2 (oppBits y) compatible

theorem orientPrice {b r q : ℕ} {site : List Bool → Cell (b+1)} (hp : queryPrice b r q site) :
    ∃ s : List Bool → Cell (b+1), queryPrice b r q s ∧
      (s []).1.val≤(s []).2.val ∧ (s []).1.val+(s []).2.val+2≤(b+1)+1 := by
  have sorted (s : List Bool → Cell (b+1)) (h : queryPrice b r q s)
      (light : (s []).1.val+(s []).2.val+2≤(b+1)+1) :
      ∃ z : List Bool → Cell (b+1), queryPrice b r q z ∧
        (z []).1.val≤(z []).2.val ∧ (z []).1.val+(z []).2.val+2≤(b+1)+1 := by
    by_cases ord : (s []).1.val≤(s []).2.val
    · exact ⟨s,h,ord,light⟩
    · refine ⟨flipSite s,flipPrice h,?_,?_⟩
      · change (s []).2.val≤(s []).1.val
        omega
      · change (s []).2.val+(s []).1.val+2≤_
        omega
  by_cases light : (site []).1.val+(site []).2.val+2≤(b+1)+1
  · exact sorted site hp light
  · apply sorted (oppSite site) (oppPrice hp)
    change (b+1-((site []).1.val+1))+(b+1-((site []).2.val+1))+2≤_
    have h1 := (site []).1.isLt
    have h2 := (site []).2.isLt
    omega
end Grid

namespace Grid
theorem orientedBudget {b t z : ℕ} (hb : 0<b) (ht : 2≤t) :
    ∃ s : List Bool → Cell (b+1), queryPrice b (2*t+z-3) (Mesh.budget (b+2) t z) s ∧
      (s []).1.val≤(s []).2.val ∧ (s []).1.val+(s []).2.val+2≤(b+1)+1 := by
  let q := Mesh.budget (b+2) t z
  have rc := (Mesh.mesh_recover b t z q).mp ((Mesh.budgetSpec hb ht q).mpr le_rfl)
  obtain ⟨s,nd,prices⟩ := Leaf.recoverLowerPure (Mesh.small b) (Mesh.large b)
    Mesh.smallest Mesh.largest Mesh.bAt Mesh.fAt t z q ht rc
  exact orientPrice (site:=s) ⟨nd,prices⟩
end Grid

namespace Pell2608
def squareUnit (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1^2+5209*v.2^2,2*v.1*v.2)
def limbs (xs : List ℤ) : ℤ := xs.foldl (fun a x => a*10000000000+x) 0
def unit : ℤ × ℤ :=
  (squareUnit^[7]) ((limbs [29, 5561004658, 1729929607, 6606117078, 1727916361, 1335775025, 809701351, 1360181195, 1719514725, 9404568608, 9413004647, 3211424801]),
  (limbs [4095151333, 1334705594, 4689026339, 5167489331, 9364513532, 5788419999, 8893502447, 577074531, 7073980813, 833772415, 8309918120]))
def K : ℤ := (unit.1-1)/(5209*3072)
def V : ℤ := unit.2/3072
set_option maxRecDepth 4000 in
theorem unitData :
    (1+5209*3072*K)^2-5209*(3072*V)^2=1 ∧ 0<K ∧ 0<V := by
  decide +kernel

structure Coords where
  S : ℤ
  A : ℤ
  X : ℤ
  Y : ℤ
deriving Repr
def b (c : Coords) := 384*c.X+148*c.Y-304*c.S
def d (c : Coords) := 8*c.A-4*c.S+c.Y
def T (c : Coords) := 48*c.S*c.X-64*c.S^2+56*c.S*c.Y-c.Y^2+(d c)^2
def Z (c : Coords) := 5209*c.S+b c
def W (c : Coords) := 75*c.S-4*c.Y
theorem normal (c : Coords) : (Z c)^2-5209*(W c)^2 = (b c)^2+83344*(T c-(d c)^2) := by
  unfold Z W T d b
  ring

def step (c : Coords) : Coords :=
  let s := K*Z c+V*W c
  let w := V*Z c+5209*K*W c
  ⟨c.S+3072*s, c.A+96*(w-59*s), c.X+296*w-19768*s, c.Y+768*(75*s-w)⟩

theorem stepBD (c : Coords) : b (step c)=b c ∧ d (step c)=d c := by
  simp only [b,d,step]
  constructor <;> ring

theorem stepZW (c : Coords) :
    Z (step c)=(1+5209*3072*K)*Z c+5209*(3072*V)*W c ∧
    W (step c)=(3072*V)*Z c+(1+5209*3072*K)*W c := by
  constructor
  · unfold Z
    rw [(stepBD c).1]
    simp only [step, Z]
    ring
  · simp only [W,step]
    ring

theorem stepT (c : Coords) : T (step c)=T c := by
  have ha := normal (step c)
  rw [(stepZW c).1,(stepZW c).2,(stepBD c).1,(stepBD c).2] at ha
  have h := unitData.1
  have eq : 83344*(T (step c)-T c)=0 := by
    linear_combination (norm := ring_nf) ((-1:ℤ)*ha+(normal c)+((Z c)^2-5209*(W c)^2)*h)
  omega

def allEven (c : Coords) : Prop := Even c.S ∧ Even c.A ∧ Even c.X ∧ Even c.Y
theorem stepEven (c : Coords) (hc : allEven c) : allEven (step c) := by
  rcases hc with ⟨⟨s,hs⟩,⟨a,ha⟩,⟨x,hx⟩,⟨y,hy⟩⟩
  let j := K*Z c+V*W c
  let k := V*Z c+5209*K*W c
  refine ⟨⟨s+1536*j,?_⟩,⟨a+48*(k-59*j),?_⟩,⟨x+148*k-9884*j,?_⟩,⟨y+384*(75*j-k),?_⟩⟩
  all_goals dsimp only [step,j,k]; linarith

theorem large (seed : Coords) (he : allEven seed) (hs : 0≤ seed.S)
    (hz : 0<Z seed) (hw : 0<W seed) (n : ℕ) :
    ∃ c : Coords, (n:ℤ)≤c.S ∧ 0<Z c ∧ 0<W c ∧ allEven c ∧
      b c=b seed ∧ d c=d seed ∧ T c=T seed := by
  induction n with
  | zero => exact ⟨seed,hs,hz,hw,he,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨c,hc,hz',hw',he',hb,hd,ht⟩ := ih
    obtain ⟨_,hK,hV⟩ := unitData
    have hp : 0<K*Z c+V*W c := by positivity
    have grow : c.S<(step c).S := by dsimp only [step]; omega
    obtain ⟨h1,h2⟩ := stepZW c
    have zpos : 0<Z (step c) := by rw [h1]; positivity
    have wpos : 0<W (step c) := by rw [h2]; positivity
    exact ⟨step c, by omega, zpos, wpos, stepEven c he', (stepBD c).1.trans hb,
      (stepBD c).2.trans hd, (stepT c).trans ht⟩

def seed (j : Bool) : Coords := if j then ⟨62,26,32,44⟩ else ⟨2788,1148,1448,1970⟩
theorem seeds (j : Bool) : allEven (seed j) ∧ 0≤(seed j).S ∧ 0<Z (seed j) ∧
    0<W (seed j) ∧ b (seed j)=(if j then -48 else 40) ∧
    d (seed j)=(if j then 4 else 2) ∧ T (seed j)=(if j then 64 else 0) := by
  cases j <;> norm_num [allEven, seed, b,d,T,Z,W]

theorem widths (c : Coords) (hs : 1000≤c.S) (hw : 0<W c)
    (hb : -48≤b c ∧ b c≤48) (hd : 0≤d c ∧ d c≤4) (ht : 0≤T c ∧ T c≤64) :
    69*c.S ≤100*c.Y ∧ 100*c.Y≤72*c.S ∧
    47*c.S ≤100*c.X ∧ 100*c.X≤56*c.S ∧
    40*c.S ≤100*c.A ∧ 100*c.A≤43*c.S := by
  have sqbound : (W c)^2=5209*c.S^2+2*(b c)*c.S+16*((d c)^2-T c) := by
    have h := normal c
    unfold Z at h
    nlinarith only [h]
  have hlo : 7212*c.S≤100*W c := by
    by_contra! hh
    have hp := mul_self_lt_mul_self (by positivity : 0≤100*W c) hh
    nlinarith only [sqbound,hp,mul_nonneg (show 0≤b c+48 by omega) (show 0≤c.S by omega),
      sq_nonneg (d c),ht.2,mul_nonneg (show 0≤c.S-1000 by omega) (show 0≤c.S by omega),hs]
  have hhi : 100*W c≤7224*c.S := by
    by_contra! hh
    have hp := mul_self_lt_mul_self (by positivity : 0≤7224*c.S) hh
    have hdd := mul_self_le_mul_self hd.1 hd.2
    nlinarith only [sqbound,hp,mul_nonneg (show 0≤48-b c by omega) (show 0≤c.S by omega),
      hdd,ht.1,mul_nonneg (show 0≤c.S-1000 by omega) (show 0≤c.S by omega),hs]
  unfold W at hlo hhi
  unfold b at hb
  unfold d at hd
  omega

theorem recurrent (n : ℕ) (j : Bool) :
    ∃ c : Coords, (n:ℤ)≤c.S ∧ 1000≤c.S ∧ allEven c ∧
      69*c.S≤100*c.Y ∧ 100*c.Y≤72*c.S ∧ 47*c.S≤100*c.X ∧ 100*c.X≤56*c.S ∧
      40*c.S≤100*c.A ∧ 100*c.A≤43*c.S ∧
      b c=(if j then -48 else 40) ∧ d c=(if j then 4 else 2) ∧ T c=(if j then 64 else 0) := by
  obtain ⟨ev,hs,hz,hw,hb,hd,ht⟩ := seeds j
  obtain ⟨c,hc,_,hw',he,hhb,hhd,hht⟩ := large (seed j) ev hs hz hw (n+1000)
  have b' := hhb.trans hb
  have d' := hhd.trans hd
  have t' := hht.trans ht
  have hb' : -48≤b c ∧ b c≤48 := by cases j <;> simp_all
  have hd' : 0≤d c ∧ d c≤4 := by cases j <;> simp_all
  have ht' : 0≤T c ∧ T c≤64 := by cases j <;> simp_all
  obtain ⟨y1,y2,x1,x2,a1,a2⟩ := widths c (by omega) hw' hb' hd' ht'
  exact ⟨c,by omega,by omega,he,y1,y2,x1,x2,a1,a2,b',d',t'⟩
end Pell2608

namespace Pell2608.Residual
theorem rb : (72.17:ℝ) < Real.sqrt 5209 ∧ Real.sqrt 5209 < 72.18 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cost_le (r : ℝ) (hr : 0 < r) (b0 d0 b d : ℝ)
    (h : 0 ≤ 3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2)) :
    b0^2/(1024*r)+((75-r)/4-1/4)*d0^2/48 ≤ b^2/(1024*r)+((75-r)/4-1/4)*d^2/48 := by
  have e : b^2/(1024*r)+((75-r)/4-1/4)*d^2/48 - (b0^2/(1024*r)+((75-r)/4-1/4)*d0^2/48)
      = (3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2))/(3072*r) := by
    field_simp
    ring
  have : 0 ≤ (3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2))/(3072*r) := div_nonneg h (by positivity)
  linarith

theorem int0 (δ m P : ℤ) (h3 : (40*δ+64*m)^2-(2*δ)^2 = 3*P)
    (hA : (2*δ)^2 ≤ 4 → 3*((40*δ+64*m)^2-1600)+2128*((2*δ)^2-4) < 0)
    (hB : 4 ≤ (2*δ)^2 → 3*((40*δ+64*m)^2-1600)+2096*((2*δ)^2-4) < 0) :
    δ = 0 ∧ m = 0 := by
  have hbd : -1 ≤ δ ∧ δ ≤ 1 ∧ -116 ≤ 40*δ+64*m ∧ 40*δ+64*m ≤ 116 := by
    rcases le_total ((2*δ)^2) 4 with h | h
    · have h' := hA h
      refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
    · have h' := hB h
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
  obtain ⟨h1, h2, h4, h5⟩ := hbd
  have hm1 : m ≤ 3 := by omega
  have hm2 : -3 ≤ m := by omega
  interval_cases δ <;> interval_cases m <;> norm_num at hA <;> norm_num at hB <;>
    norm_num at h3 <;> omega

theorem int1 (δ m P : ℤ) (h3 : (40*δ+64*m)^2-(2*δ)^2+64 = 3*P)
    (hA : (2*δ)^2 ≤ 16 → 3*((40*δ+64*m)^2-2304)+2128*((2*δ)^2-16) < 0)
    (hB : 16 ≤ (2*δ)^2 → 3*((40*δ+64*m)^2-2304)+2096*((2*δ)^2-16) < 0) :
    (δ = 1 ∧ m = -1) ∨ (δ = -1 ∧ m = 1) := by
  have hbd : -2 ≤ δ ∧ δ ≤ 2 ∧ -116 ≤ 40*δ+64*m ∧ 40*δ+64*m ≤ 116 := by
    rcases le_total ((2*δ)^2) 16 with h | h
    · have h' := hA h
      refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
    · have h' := hB h
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
  obtain ⟨h1, h2, h4, h5⟩ := hbd
  have hm1 : m ≤ 3 := by omega
  have hm2 : -3 ≤ m := by omega
  interval_cases δ <;> interval_cases m <;> norm_num at hA <;> norm_num at hB <;>
    norm_num at h3 <;> omega

theorem irr (k S : ℤ) (hS : 0 < S) (hk : 0 < k) (h : k^2 = 5209*S^2) : False := by
  have hirr : Irrational (Real.sqrt 5209) := by
    have := Nat.Prime.irrational_sqrt (p := 5209) (by norm_num)
    simpa using this
  apply hirr.ne_rational k S
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h' : ((k:ℝ)/S)^2 = 5209 := by
    rw [div_pow, div_eq_iff (by positivity)]
    exact_mod_cast h
  rw [← h', Real.sqrt_sq (by positivity)]

theorem m11 (Z k : ℤ) (h : Z^2 - 5209*k^2 = 5001216) : False := by
  have key : ∀ u v : ZMod 11, u^2 - 6*v^2 = 0 → u = 0 ∧ v = 0 := by decide
  have hc : ((Z:ZMod 11))^2 - 6*((k:ZMod 11))^2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 11) h
    push_cast at this
    have e1 : (5209 : ZMod 11) = 6 := by decide
    have e2 : (5001216 : ZMod 11) = 0 := by decide
    rw [e1, e2] at this
    exact this
  obtain ⟨hu, hv⟩ := key _ _ hc
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hu hv
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := hv
  have : 121*(z^2 - 5209*w^2) = 5001216 := by linear_combination h
  omega

theorem norm_id (S X Y b d : ℤ) (hb : b = 384*X+148*Y-304*S) :
    (5209*S+b)^2 - 5209*(75*S-4*Y)^2 = b^2 + 83344*(48*S*X-64*S^2+56*S*Y-Y^2+d^2 - d^2) := by
  subst hb
  ring

theorem part0 (S A X Y b d : ℤ) (h1 : 0 < A) (h2 : A < S) (_h3 : 0 < X) (_h4 : X < S)
    (_h5 : 0 < Y) (h6 : Y < S) (e1 : Even S) (e2 : Even A) (e3 : Even X) (e4 : Even Y)
    (hb : b = 384*X+148*Y-304*S) (hd : d = 8*A-4*S+Y)
    (him : 48*S*X-64*S^2+56*S*Y-Y^2+d^2 = 0) :
    ((40:ℤ):ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*((2:ℤ):ℝ)^2/48 ≤
    (b:ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*(d:ℝ)^2/48 := by
  obtain ⟨hr1, hr2⟩ := rb
  have hrr : Real.sqrt 5209 ^ 2 = 5209 := Real.sq_sqrt (by norm_num)
  apply cost_le _ (by linarith)
  by_contra hQ
  have hQ' := not_le.mp hQ
  push_cast at hQ'
  obtain ⟨s, hs⟩ := e1
  obtain ⟨a, ha⟩ := e2
  obtain ⟨x, hx⟩ := e3
  obtain ⟨y, hy⟩ := e4
  have hd2 : d = 2*(8*a-4*s+y) := by rw [hd, hs, ha, hy]; ring
  have hb2 : b = 40*(8*a-4*s+y)+64*(12*x+4*y-7*s-5*a) := by rw [hb, hs, hx, hy]; ring
  have hP : b^2 - d^2 = 3*(16*S*X-21*S^2+18*S*Y+2*(Y-S)*(128*X+49*Y-101*S)
      +3*(128*X+49*Y-101*S)^2) := by
    rw [hb]; linear_combination (-1:ℤ)*him
  have hA : d^2 ≤ 4 → 3*(b^2-1600)+2128*(d^2-4) < 0 := by
    intro hle
    have hle' : ((d:ℝ))^2 ≤ 4 := by exact_mod_cast hle
    have hc : (133 - (74*Real.sqrt 5209 - Real.sqrt 5209^2))*((d:ℝ)^2-4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-1600)+2128*((d:ℝ)^2-4) < 0 := by linarith
    exact_mod_cast this
  have hB : 4 ≤ d^2 → 3*(b^2-1600)+2096*(d^2-4) < 0 := by
    intro hle
    have hle' : (4:ℝ) ≤ ((d:ℝ))^2 := by exact_mod_cast hle
    have hc : 0 ≤ ((74*Real.sqrt 5209 - Real.sqrt 5209^2) - 131)*((d:ℝ)^2-4) :=
      mul_nonneg (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-1600)+2096*((d:ℝ)^2-4) < 0 := by linarith
    exact_mod_cast this
  rw [hb2, hd2] at hA hB hP
  obtain ⟨hδ, hm⟩ := int0 _ _ _ hP hA hB
  have hb0 : b = 0 := by rw [hb2, hδ, hm]; ring
  have hd0 : d = 0 := by rw [hd2, hδ]; ring
  have hn := norm_id S X Y b d hb
  rw [him, hb0, hd0] at hn
  have hk : (75*S-4*Y)^2 = 5209*S^2 := by linarith
  exact irr (75*S-4*Y) S (by linarith) (by linarith) hk

theorem part1 (S A X Y b d : ℤ) (_h1 : 0 < A) (_h2 : A < S) (_h3 : 0 < X) (_h4 : X < S)
    (_h5 : 0 < Y) (_h6 : Y < S) (e1 : Even S) (e2 : Even A) (e3 : Even X) (e4 : Even Y)
    (hb : b = 384*X+148*Y-304*S) (hd : d = 8*A-4*S+Y)
    (him : 48*S*X-64*S^2+56*S*Y-Y^2+d^2 = 64) :
    ((48:ℤ):ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*((4:ℤ):ℝ)^2/48 ≤
    (b:ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*(d:ℝ)^2/48 := by
  obtain ⟨hr1, hr2⟩ := rb
  have hrr : Real.sqrt 5209 ^ 2 = 5209 := Real.sq_sqrt (by norm_num)
  apply cost_le _ (by linarith)
  by_contra hQ
  have hQ' := not_le.mp hQ
  push_cast at hQ'
  obtain ⟨s, hs⟩ := e1
  obtain ⟨a, ha⟩ := e2
  obtain ⟨x, hx⟩ := e3
  obtain ⟨y, hy⟩ := e4
  have hd2 : d = 2*(8*a-4*s+y) := by rw [hd, hs, ha, hy]; ring
  have hb2 : b = 40*(8*a-4*s+y)+64*(12*x+4*y-7*s-5*a) := by rw [hb, hs, hx, hy]; ring
  have hP : b^2 - d^2 + 64 = 3*(16*S*X-21*S^2+18*S*Y+2*(Y-S)*(128*X+49*Y-101*S)
      +3*(128*X+49*Y-101*S)^2) := by
    rw [hb]; linear_combination (-1:ℤ)*him
  have hA : d^2 ≤ 16 → 3*(b^2-2304)+2128*(d^2-16) < 0 := by
    intro hle
    have hle' : ((d:ℝ))^2 ≤ 16 := by exact_mod_cast hle
    have hc : (133 - (74*Real.sqrt 5209 - Real.sqrt 5209^2))*((d:ℝ)^2-16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-2304)+2128*((d:ℝ)^2-16) < 0 := by linarith
    exact_mod_cast this
  have hB : 16 ≤ d^2 → 3*(b^2-2304)+2096*(d^2-16) < 0 := by
    intro hle
    have hle' : (16:ℝ) ≤ ((d:ℝ))^2 := by exact_mod_cast hle
    have hc : 0 ≤ ((74*Real.sqrt 5209 - Real.sqrt 5209^2) - 131)*((d:ℝ)^2-16) :=
      mul_nonneg (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-2304)+2096*((d:ℝ)^2-16) < 0 := by linarith
    exact_mod_cast this
  rw [hb2, hd2] at hA hB hP
  have hn := norm_id S X Y b d hb
  rw [him] at hn
  rcases int1 _ _ _ hP hA hB with ⟨hδ, hm⟩ | ⟨hδ, hm⟩
  · have hb0 : b = -24 := by rw [hb2, hδ, hm]; ring
    have hd0 : d = 2 := by rw [hd2, hδ]; ring
    rw [hb0, hd0] at hn
    exact m11 _ _ (by rw [hn]; norm_num)
  · have hb0 : b = 24 := by rw [hb2, hδ, hm]; ring
    have hd0 : d = -2 := by rw [hd2, hδ]; ring
    rw [hb0, hd0] at hn
    exact m11 _ _ (by rw [hn]; norm_num)


end Pell2608.Residual

namespace Pell2608
noncomputable def lam : ℝ := Real.sqrt 5209
noncomputable def hh : ℝ := (75-lam)/4
noncomputable def alpha : ℝ := (4*hh-1)/3
noncomputable def G (b d : ℤ) : ℝ := (b:ℝ)^2/(1024*lam)+(hh-1/4)*(d:ℝ)^2/48
noncomputable def threshold (r : ℕ) : ℝ :=
  if r=1 then 9/(4*lam)+1/4-hh else 25/(16*lam)+(hh-1/4)/12

theorem values : G 40 2=25/(16*lam)+(hh-1/4)/12 ∧
    G 48 4-alpha=9/(4*lam)+1/4-hh := by
  unfold G alpha
  norm_num
  constructor <;> ring

theorem coefficients :
    0.60 < alpha ∧ alpha < 0.62 ∧
    0.05 < G 40 2 ∧ G 40 2 < 0.065 ∧ -0.43 < G 48 4-alpha ∧ G 48 4-alpha < -0.42 := by
  have hl := Residual.rb
  change (72.17:ℝ)<lam ∧ lam<72.18 at hl
  have hp : 0<lam := by linarith
  have hl' : 0.0138<1/lam := (lt_div_iff₀ hp).2 (by linarith)
  have hu' : 1/lam<0.0139 := (div_lt_iff₀ hp).2 (by linarith)
  rw [values.1,values.2]
  unfold alpha hh
  have r1 : 25/(16*lam)=(25/16:ℝ)*(1/lam) := by ring
  have r2 : 9/(4*lam)=(9/4:ℝ)*(1/lam) := by ring
  rw [r1,r2]
  constructor <;> [linarith; skip]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem comparison {r : ℕ} (hr : 1≤r) (j : ℤ) (g : ℝ) (hg : 0≤g)
    (h0 : j=0 → G 40 2≤g) (h1 : j=1 → G 48 4≤g) :
    threshold r ≤ g-alpha*j+max 0 ((j:ℝ)-1/(r:ℝ)) := by
  obtain ⟨ha,ha',h0a,h0b,h1a,h1b⟩ := coefficients
  have gr : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have mx0 := le_max_left (0:ℝ) ((j:ℝ)-1/(r:ℝ))
  have mx1 := le_max_right (0:ℝ) ((j:ℝ)-1/(r:ℝ))
  by_cases er : r=1
  · subst r
    simp only [Nat.cast_one,div_one] at mx1 mx0 ⊢
    simp only [threshold, ↓reduceIte, ←values.2]
    by_cases e0 : j=0
    · have h := h0 e0
      subst j
      norm_num at *
      linarith
    by_cases e1 : j=1
    · have h := h1 e1
      subst j
      norm_num at *
      linarith
    by_cases hj : j≤-1
    · have neg : (j:ℝ) ≤ -1 := by exact_mod_cast hj
      nlinarith [mul_nonneg (show 0≤alpha by linarith) (show 0≤-1-(j:ℝ) by linarith)]
    · have pos : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2≤j by omega)
      nlinarith [mul_nonneg (show 0≤1-alpha by linarith) (show 0≤(j:ℝ)-2 by linarith)]
  · simp only [threshold,er, ↓reduceIte, ←values.1]
    have rr : (2:ℝ)≤r := by exact_mod_cast (show 2≤r by omega)
    have half : 1/(r:ℝ)≤1/2 := (div_le_iff₀ gr).2 (by linarith)
    by_cases e0 : j=0
    · have h := h0 e0
      subst j
      norm_num at *
      linarith
    by_cases e1 : j=1
    · have h := h1 e1
      subst j
      norm_num at *
      linarith [le_max_right (0:ℝ) (1-(r:ℝ)⁻¹)]
    by_cases hj : j≤-1
    · have neg : (j:ℝ) ≤ -1 := by exact_mod_cast hj
      nlinarith [mul_nonneg (show 0≤alpha by linarith) (show 0≤-1-(j:ℝ) by linarith)]
    · have pos : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2≤j by omega)
      nlinarith [mul_nonneg (show 0≤1-alpha by linarith) (show 0≤(j:ℝ)-2 by linarith)]
end Pell2608

namespace Pell2608
theorem corner_identities (r s a x y : ℝ) (rr : r^2=5209) (pos : 0<r) :
    let p := x*y+(s-x)*s/4
    let m := a*(s-a)+(s-x)*(s-y)+(s-a)*y/4
    let j := p-m
    let b := 384*x+148*y-304*s
    let d := 8*a-4*s+y
    let M := b^2+16*5209*(64*j-d^2)
    let Z := 5209*s+b
    let t := Z-r*(75*s-4*y)
    let h := (75-r)/4
    let density := (5209*r-375203)/1536
    let base := b^2/(1024*r)+(h-1/4)*d^2/48-((4*h-1)/3)*j
    t*(Z+r*(75*s-4*y))=M ∧
    3072*r*(density*s^2-p-base)=t*(t-4*b) := by
  dsimp only
  constructor
  · ring_nf
    rw [rr]
    ring
  · field_simp [ne_of_gt pos]
    ring_nf
    simp only [rr]
    ring

noncomputable def density : ℝ := (5209*lam-375203)/1536
noncomputable def P (c : Coords) : ℝ := (c.X:ℝ)*c.Y+((c.S:ℝ)-c.X)*c.S/4
noncomputable def F (c : Coords) : ℝ := (c.A:ℝ)*(c.S-c.A)+((c.S:ℝ)-c.X)*(c.S-c.Y)+((c.S:ℝ)-c.A)*c.Y/4
noncomputable def price (r : ℕ) (c : Coords) (j : ℤ) : ℝ :=
  density*(c.S:ℝ)^2-P c+max 0 ((j:ℝ)-1/(r:ℝ))
def Interior (c : Coords) : Prop := 0<c.A ∧ c.A<c.S ∧ 0<c.X ∧ c.X<c.S ∧ 0<c.Y ∧ c.Y<c.S
def margins (c : Coords) : Prop := 69*c.S≤100*c.Y ∧ 100*c.Y≤72*c.S ∧
  47*c.S≤100*c.X ∧ 100*c.X≤56*c.S ∧ 40*c.S≤100*c.A ∧ 100*c.A≤43*c.S
theorem T_real (c : Coords) : (T c:ℝ)=64*(P c-F c) := by
  unfold T d P F
  push_cast
  ring

theorem staticLower {r : ℕ} (hr : 1≤r) (c : Coords) (j : ℤ) (hin : Interior c) (he : allEven c)
    (hj : T c=64*j) : threshold r ≤ G (b c) (d c)-alpha*j+max 0 ((j:ℝ)-1/(r:ℝ)) := by
  obtain ⟨a1,a2,x1,x2,y1,y2⟩ := hin
  obtain ⟨sE,aE,xE,yE⟩ := he
  have hrb := Residual.rb
  have hhp : 0≤hh-1/4 := by unfold hh lam; linarith
  have lp : 0<lam := Real.sqrt_pos.2 (by norm_num)
  apply comparison hr j
  · unfold G
    positivity
  · intro e
    subst j
    exact Residual.part0 c.S c.A c.X c.Y (b c) (d c) a1 a2 x1 x2 y1 y2
      sE aE xE yE rfl rfl (by simpa [T,d] using hj)
  · intro e
    subst j
    exact Residual.part1 c.S c.A c.X c.Y (b c) (d c) a1 a2 x1 x2 y1 y2
      sE aE xE yE rfl rfl (by simpa [T,d] using hj)

theorem errorScale (B : ℝ) (hB : 0≤B) : ∃ C : ℝ, 0≤C ∧ ∀ (c : Coords) (j : ℤ),
    Interior c → T c=64*j → |(b c:ℝ)|≤B → |(d c:ℝ)|≤B → |(j:ℝ)|≤B →
      (c.S:ℝ)*|density*(c.S:ℝ)^2-P c-(G (b c) (d c)-alpha*j)|≤C := by
  let Q : ℝ := B^2+16*5209*(64*B+B^2)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have lp : 0<lam := Real.sqrt_pos.2 (by norm_num)
  have ls : lam^2=5209 := Real.sq_sqrt (by norm_num)
  have lp' : 1≤3072*lam := by have h := Residual.rb; change _<lam ∧ lam<_ at h; linarith
  refine ⟨Q*(Q+4*B),by positivity,?_⟩
  intro c j hin hj hb hd hbound
  obtain ⟨_,_,hx,_,hy,hys⟩ := hin
  have jval : P c-F c=(j:ℝ) := by
    have h := T_real c
    rw [hj] at h
    push_cast at h
    linarith
  have H := corner_identities lam c.S c.A c.X c.Y ls lp
  let z : ℝ := 5209*(c.S:ℝ)+(b c:ℝ)
  let w : ℝ := 75*(c.S:ℝ)-4*c.Y
  let small := z-lam*w
  let big := z+lam*w
  let M : ℝ := (b c:ℝ)^2+16*5209*(64*j-(d c:ℝ)^2)
  have b' : (b c:ℝ)=384*(c.X:ℝ)+148*c.Y-304*c.S := by unfold b; push_cast; rfl
  have d' : (d c:ℝ)=8*(c.A:ℝ)-4*c.S+c.Y := by unfold d; push_cast; rfl
  have f1 : small*big=M := by
    dsimp [small,big,z,w,M]; rw [←jval,b',d']; exact H.1
  have f2 : 3072*lam*(density*(c.S:ℝ)^2-P c-(G (b c) (d c)-alpha*j))=
      small*(small-4*(b c:ℝ)) := by
    dsimp [small,z,w,G,alpha,hh,density]; rw [←jval,b',d']; exact H.2
  have sqb : |(b c:ℝ)|^2 ≤ B^2 := by gcongr
  have sqd : |(d c:ℝ)|^2 ≤ B^2 := by gcongr
  have abj : |64*(j:ℝ)|≤64*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]; linarith
  have absM : |M|≤Q := by
    dsimp [M,Q]
    apply (abs_add_le _ _).trans
    rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16*5209)]
    exact add_le_add sqb (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add abj (by rwa [abs_pow]))) (by norm_num))
  have cx : 0≤(c.X:ℝ) := by exact_mod_cast hx.le
  have cy : 0≤(c.Y:ℝ) := by exact_mod_cast hy.le
  have cy' : (c.Y:ℝ)<c.S := by exact_mod_cast hys
  have hs : 1≤(c.S:ℝ) := by exact_mod_cast (show 1≤c.S by omega)
  have wz : 0≤w := by dsimp [w]; linarith
  have bs : (c.S:ℝ)≤big := by dsimp [big,z]; rw [b']; linarith [mul_nonneg lp.le wz]
  have ltq : (c.S:ℝ)*|small|≤Q := calc
    _ ≤big*|small| := mul_le_mul_of_nonneg_right bs (abs_nonneg _)
    _ = |M| := by rw [←f1,abs_mul,abs_of_nonneg (by linarith : 0≤big),mul_comm]
    _ ≤Q := absM
  have aq : |small|≤Q := by nlinarith [mul_nonneg (show 0≤(c.S:ℝ)-1 by linarith) (abs_nonneg small)]
  have ab4 : |4*(b c:ℝ)|≤4*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith
  have le2 : |small-4*(b c:ℝ)|≤Q+4*B := (abs_sub _ _).trans (add_le_add aq ab4)
  let D := density*(c.S:ℝ)^2-P c-(G (b c) (d c)-alpha*j)
  have scale : (3072*lam)*|D|=|small| *|small-4*(b c:ℝ)| := by
    rw [←abs_mul,←f2,abs_mul,abs_of_pos (by positivity : 0<3072*lam)]
  change (c.S:ℝ)*|D|≤_
  calc
    _ ≤(c.S:ℝ)*((3072*lam)*|D|) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith [mul_nonneg (show 0≤3072*lam-1 by linarith) (abs_nonneg D)]
    _ = ((c.S:ℝ)*|small|)*|small-4*(b c:ℝ)| := by rw [scale,mul_assoc]
    _ ≤ _ := mul_le_mul ltq le2 (abs_nonneg _) hQ
end Pell2608

namespace Pell2608
theorem integerJ (c : Coords) (he : allEven c) : ∃ j : ℤ, T c=64*j ∧ P c-F c=(j:ℝ) := by
  obtain ⟨⟨s,hs⟩,⟨a,ha⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := he
  let j := 4*x*y+(s-x)*s-(4*a*(s-a)+4*(s-x)*(s-y)+(s-a)*y)
  have ht : T c=64*j := by
    unfold T d
    rw [hs,ha,hx,hy]
    dsimp only [j]
    ring
  refine ⟨j,ht,?_⟩
  have h := T_real c
  rw [ht] at h
  push_cast at h
  linarith

theorem price_max (r : ℕ) (c : Coords) (j : ℤ) (hj : T c=64*j) :
    price r c j=max (density*(c.S:ℝ)^2-P c) (density*(c.S:ℝ)^2-F c-1/(r:ℝ)) := by
  have h := T_real c
  rw [hj] at h
  push_cast at h
  have h' : (j:ℝ)=P c-F c := by linarith
  unfold price
  rw [h',add_max,add_zero]
  congr 1
  ring

theorem marginsInterior (c : Coords) (hs : 0<c.S) (hm : margins c) : Interior c := by
  rcases hm with ⟨_,_,_,_,_,_⟩
  unfold Interior
  omega
end Pell2608

namespace Pell2608
theorem errorSmall (B ε : ℝ) (hB : 0≤B) (hε : 0<ε) :
    ∃ N : ℕ, ∀ (c : Coords) (j : ℤ), (N:ℤ)≤c.S → Interior c →
      T c=64*j → |(b c:ℝ)|≤B → |(d c:ℝ)|≤B → |(j:ℝ)|≤B →
      |density*(c.S:ℝ)^2-P c-(G (b c) (d c)-alpha*j)|<ε := by
  obtain ⟨C,_,bound⟩ := errorScale B hB
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  refine ⟨N,?_⟩
  intro c j hs hin hj hb hd hJ
  have hS : (N:ℝ)≤c.S := by exact_mod_cast hs
  have ce : C<ε*(c.S:ℝ) := by
    have h := (div_lt_iff₀ hε).1 (hN.trans_le hS)
    linarith
  have bnd := bound c j hin hj hb hd hJ
  obtain ⟨_,_,_,_,hy,hy'⟩ := hin
  have sp : (0:ℝ)<c.S := by exact_mod_cast lt_trans hy hy'
  exact (mul_lt_mul_iff_right₀ sp).1 (lt_of_le_of_lt bnd (by linarith))

def lowerPrice (r : ℕ) (loss : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0≤B ∧ ∃ N : ℕ, ∀ S : ℕ, N≤S → loss S≤1 →
    ∃ (c : Coords) (j : ℤ), c.S=(S:ℤ) ∧ Interior c ∧ allEven c ∧ T c=64*j ∧
      |(b c:ℝ)|≤B ∧ |(d c:ℝ)|≤B ∧ |(j:ℝ)|≤B ∧ price r c j≤loss S

def upperPrice (r : ℕ) (loss : ℕ → ℝ) : Prop :=
  ∀ c : Coords, 1000≤c.S → allEven c → margins c →
    b c=(if r=1 then -48 else 40) → d c=(if r=1 then 4 else 2) →
    T c=(if r=1 then 64 else 0) → loss c.S.toNat≤price r c (if r=1 then 1 else 0)

theorem endpoints {r : ℕ} (hr : 1≤r) (loss : ℕ → ℝ) (low : lowerPrice r loss)
    (high : upperPrice r loss) (ε : ℝ) (hε : 0<ε) :
    (∃ N : ℕ, ∀ S : ℕ, N≤S → threshold r-ε<loss S) ∧
    (∀ N : ℕ, ∃ S : ℕ, max 3 N≤S ∧ loss S<threshold r+ε) := by
  constructor
  · obtain ⟨B,hB,N₁,lg⟩ := low
    obtain ⟨N₂,eg⟩ := errorSmall B ε hB hε
    refine ⟨max N₁ N₂,?_⟩
    intro S hS
    by_cases hh : loss S≤1
    · obtain ⟨c,j,hs,hi,he,hj,hb,hd,hJ,hp⟩ := lg S (le_trans (le_max_left _ _) hS) hh
      have hS₂ : (N₂:ℤ)≤c.S := by rw [hs]; exact_mod_cast le_trans (le_max_right _ _) hS
      have h := (abs_lt.mp (eg c j hS₂ hi hj hb hd hJ)).1
      have hs' := staticLower hr c j hi he hj
      unfold price at hp
      linarith
    · have ht : threshold r<1 := by
        obtain ⟨_,_,_,h0,_,h1⟩ := coefficients
        by_cases er : r=1
        · simp only [threshold,er,↓reduceIte,←values.2]; linarith
        · simp only [threshold,er,↓reduceIte,←values.1]; linarith
      linarith
  · intro N
    obtain ⟨N₂,eg⟩ := errorSmall 48 ε (by norm_num) hε
    obtain ⟨c,hn,hs,he,y1,y2,x1,x2,a1,a2,hb,hd,ht⟩ := recurrent (max N N₂) (decide (r=1))
    simp only [decide_eq_true_eq] at hb hd ht
    let j : ℤ := if r=1 then 1 else 0
    have eqj : T c=64*j := by dsimp [j]; split <;> simp_all
    have hi : Interior c := by unfold Interior; omega
    have hb' : |(b c:ℝ)|≤48 := by rw [hb]; split <;> norm_num
    have hd' : |(d c:ℝ)|≤48 := by rw [hd]; split <;> norm_num
    have hj' : |(j:ℝ)|≤48 := by dsimp only [j]; split <;> norm_num
    have hge : (N₂:ℤ)≤c.S := le_trans (by exact_mod_cast le_max_right N N₂) hn
    have hat := (abs_lt.mp (eg c j hge hi eqj hb' hd' hj')).2
    have hup := high c hs he ⟨y1,y2,x1,x2,a1,a2⟩ hb hd ht
    have ht' : G (b c) (d c)-alpha*j+max 0 ((j:ℝ)-1/(r:ℝ))=threshold r := by
      by_cases er : r=1
      · subst r
        simp only [↓reduceIte] at hb hd
        rw [hb,hd]
        have ge : G (-48) 4=G 48 4 := by unfold G; norm_num
        rw [ge]
        simpa [j,threshold] using values.2
      · have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
        simp only [er,↓reduceIte] at hb hd
        rw [hb,hd]
        simpa [j,er,threshold,max_eq_left (show -(r:ℝ)⁻¹≤0 by exact neg_nonpos.mpr (inv_nonneg.mpr rp.le))] using values.1
    refine ⟨c.S.toNat,?_,?_⟩
    · have sn : (N:ℤ)≤c.S := le_trans (by exact_mod_cast le_max_left N N₂) hn
      omega
    · change loss c.S.toNat≤price r c j at hup
      unfold price at hup
      linarith
end Pell2608

namespace Pell2608
noncomputable def meshLoss (t z S : ℕ) : ℝ :=
  ((Mesh.budget S t z:ℝ)-4)/((2*t+z-3:ℕ):ℝ)-
    (((S:ℝ)-1)^2-density*(S:ℝ)^2)

theorem physicalUpper (t z : ℕ) (ht : 2≤t) :
    upperPrice (2*t+z-3) (meshLoss t z) := by
  intro c hs he hm _ _ hT
  let B := c.S.toNat-2
  let r := 2*t+z-3
  let j : ℤ := if r=1 then 1 else 0
  have hr : 0<(r:ℝ) := by exact_mod_cast (show 0<r by dsimp only [r]; omega)
  have hB : 0<B := by dsimp only [B]; omega
  have eqS : ((B+1+1:ℕ):ℤ)=c.S := by dsimp only [B]; omega
  have eqN : c.S.toNat=B+2 := by dsimp only [B]; omega
  have eqB : ((B+1:ℕ):ℤ)=c.S-1 := by omega
  obtain ⟨⟨s,es⟩,⟨a,ea⟩,⟨x,ex⟩,⟨y,ey⟩⟩ := he
  obtain ⟨wy₁,wy₂,wx₁,wx₂,wa₁,wa₂⟩ := hm
  let p : AnaLayout (B+1+1) := {
    A:=c.A, X:=c.X, Y:=c.Y, U:=s+x, V:=s, M:=s+a, L:=y
    horiz:=by omega
    vert:=by omega
    mixX:=by omega
    mixY:=by omega }
  have cx : 2*p.U=((B+1:ℕ):ℤ)+1+p.X := by dsimp [p]; omega
  have cy : 2*p.V=((B+1:ℕ):ℤ)+1 := by dsimp [p]; omega
  have hp := Mesh.centeredPrice (z:=z) hB ht p cx cy
  change (Mesh.budget (B+2) t z:ℝ) ≤ 4+(r:ℝ)*(((B+1:ℕ):ℝ)^2-readP p)+
    max 0 ((r:ℝ)*(readP p-readM p)-1) at hp
  have eqR : ((B+1+1:ℕ):ℝ)=(c.S:ℝ) := by exact_mod_cast eqS
  have eqR' : ((B+1:ℕ):ℝ)=(c.S:ℝ)-1 := by exact_mod_cast eqB
  have p1 : readP p=P c := by unfold readP P; dsimp only [p]; rw [eqR]
  have p2 : readM p=F c := by unfold readM F; dsimp only [p]; rw [eqR]
  have hJ : T c=64*j := by dsimp only [j,r]; split <;> simp_all
  have jR : P c-F c=(j:ℝ) := by
    have h := T_real c
    rw [hJ] at h
    push_cast at h
    linarith
  rw [p1,p2,eqR',jR] at hp
  have fact : max 0 ((r:ℝ)*(j:ℝ)-1)=(r:ℝ)*max 0 ((j:ℝ)-1/(r:ℝ)) := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub]
    field_simp [hr.ne']
  rw [fact] at hp
  change ((Mesh.budget c.S.toNat t z:ℝ)-4)/(r:ℝ)-(((c.S.toNat:ℝ)-1)^2-density*(c.S.toNat:ℝ)^2)≤
    density*(c.S:ℝ)^2-P c+max 0 ((j:ℝ)-1/(r:ℝ))
  have hc : (c.S.toNat:ℝ)=(c.S:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0≤c.S by omega)
  rw [hc,eqN]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hr).mpr
  linarith only [hp]
end Pell2608

namespace MidRigid
open Filter Finset

private theorem positiveOffset {W H K : ℝ} (u v : ℤ) (hu : 0≤u) (hw : (u:ℝ)≤W) (hh : 1≤H)
    (lo : -(K+(u:ℝ)*v)≤H*u+W*v) (hi : H*u+W*v≤K+(u:ℝ)*v) : |(u:ℝ)| ≤ K := by
  have u0 : (0:ℝ)≤u := by exact_mod_cast hu
  rw [abs_of_nonneg u0]
  by_cases v0 : 0≤v
  · have v0r : (0:ℝ)≤v := by exact_mod_cast v0
    nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hw) v0r,mul_nonneg (sub_nonneg.mpr hh) u0]
  · have vm : (v:ℝ) ≤ -1 := by exact_mod_cast (show v ≤ -1 by omega)
    nlinarith only [lo,hi,mul_nonneg u0 (sub_nonneg.mpr vm)]

private theorem offsetBound {W H K : ℝ} (u v : ℤ) (hw : |(u:ℝ)|≤W) (hh : 1≤H)
    (lo : -(K+(u:ℝ)*v)≤H*u+W*v) (hi : H*u+W*v≤K+(u:ℝ)*v) : |(u:ℝ)| ≤ K := by
  by_cases u0 : 0≤u
  · exact positiveOffset u v u0 ((le_abs_self _).trans hw) hh lo hi
  · have h := positiveOffset (W:=W) (H:=H) (K:=K) (-u) (-v) (by omega)
      (by push_cast; exact (neg_le_abs _).trans hw) hh (by push_cast; linarith) (by push_cast; linarith)
    simpa using h

theorem windowOffsets (W H x y : ℤ) (K : ℝ)
    (wp : 1≤W) (hp : 1≤H) (xh : 0≤x ∧ x≤W) (yh : 0≤y ∧ y≤H)
    (near : (W:ℝ)*H/4-K ≤ min ((x:ℝ)*y) (((W:ℝ)-x)*((H:ℝ)-y))) :
    let u := 2*x-W
    let v := 2*y-H
    |(u:ℝ)|≤4*K ∧ |(v:ℝ)|≤4*K ∧ |(H:ℝ)*u+(W:ℝ)*v|≤4*K+(4*K)^2 := by
  let u := 2*x-W
  let v := 2*y-H
  have ur : (u:ℝ)=2*(x:ℝ)-W := by dsimp [u]; push_cast; ring
  have vr : (v:ℝ)=2*(y:ℝ)-H := by dsimp [v]; push_cast; ring
  have uW : |(u:ℝ)|≤W := by exact_mod_cast (show |u|≤W by dsimp [u]; rw [abs_le];omega)
  have vH : |(v:ℝ)|≤H := by exact_mod_cast (show |v|≤H by dsimp [v]; rw [abs_le];omega)
  obtain ⟨left,right⟩ := le_min_iff.mp near
  have lo : -(4*K+(u:ℝ)*v)≤(H:ℝ)*u+(W:ℝ)*v := by rw [ur,vr]; linarith only [left]
  have hi : (H:ℝ)*u+(W:ℝ)*v≤4*K+(u:ℝ)*v := by rw [ur,vr]; linarith only [right]
  have a := offsetBound u v uW (by exact_mod_cast hp) lo hi
  have b := offsetBound (H:=W) (K:=4*K) v u vH (by exact_mod_cast wp) (by linarith only [lo]) (by linarith only [hi])
  refine ⟨a,b,?_⟩
  have e := mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  have m := (le_abs_self ((u:ℝ)*v)).trans ((abs_mul _ _).le.trans e)
  change |(H:ℝ)*u+(W:ℝ)*v|≤_
  rw [abs_le]; constructor <;> linarith only [lo,hi,m]

private theorem eventuallyFar {a b : ℝ} (sep : ∀ i j : ℤ,a*(i:ℝ)+b*(j:ℝ)=0 → i=0 ∧ j=0)
    (D M : ℝ) : ∀ᶠ S : ℕ in atTop, ∀ i j : ℤ, |(i:ℝ)|≤D → |(j:ℝ)|≤D →
      |(S:ℝ)*(a*i+b*j)|≤M → i=0 ∧ j=0 := by
  let F := Icc (-⌈D⌉) ⌈D⌉
  have mem (i : ℤ) (hi : |(i:ℝ)|≤D) : i∈F := by
    have b := hi.trans (Int.le_ceil D)
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast b))
  have e : ∀ᶠ S : ℕ in atTop,∀ i∈F,∀ j∈F, |(S:ℝ)*(a*i+b*j)|≤M → i=0 ∧ j=0 := by
    apply (F.eventually_all).mpr
    intro i _
    apply (F.eventually_all).mpr
    intro j _
    by_cases z : a*(i:ℝ)+b*j=0
    · exact Eventually.of_forall (fun _ _ => sep i j z)
    · have nz := abs_pos.mpr z
      obtain ⟨N,n⟩ := exists_nat_gt (M/|a*(i:ℝ)+b*j|)
      filter_upwards [eventually_ge_atTop N] with S hs h
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg S)] at h
      have greater := (div_lt_iff₀ nz).mp (n.trans_le (show (N:ℝ)≤S by exact_mod_cast hs))
      exact (not_le_of_gt greater h).elim
  filter_upwards [e] with S hs i j hi hj
  exact hs i (mem _ hi) j (mem _ hj)

theorem eventuallyCentered (w h K : ℝ) (kp : 0≤K)
    (sep : ∀ i j : ℤ,h*(i:ℝ)+w*(j:ℝ)=0 → i=0 ∧ j=0) :
    ∀ᶠ S : ℕ in atTop,∀ W H x y : ℤ, 1≤W → 1≤H → 0≤x ∧ x≤W → 0≤y ∧ y≤H →
      |(W:ℝ)-w*S|≤K → |(H:ℝ)-h*S|≤K →
      (W:ℝ)*H/4-K ≤ min ((x:ℝ)*y) (((W:ℝ)-x)*((H:ℝ)-y)) → 2*x=W ∧ 2*y=H := by
  filter_upwards [eventuallyFar sep (4*K) (4*K+(4*K)^2+2*K*(4*K))] with S valid W H x y wp hp xh yh ww hh near
  let u := 2*x-W
  let v := 2*y-H
  obtain ⟨U,V,close⟩ := windowOffsets W H x y K wp hp xh yh near
  change |(u:ℝ)|≤_ at U
  change |(v:ℝ)|≤_ at V
  change |(H:ℝ)*u+(W:ℝ)*v|≤_ at close
  have de (A a : ℝ) (z : ℤ) (ha : |A-a*S|≤K) (hz : |(z:ℝ)|≤4*K) :
      |(a*S-A)*z|≤K*(4*K) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul ha hz (abs_nonneg _) kp
  have he := de H h u hh U
  have we := de W w v ww V
  have total : |(S:ℝ)*(h*u+w*v)|≤4*K+(4*K)^2+2*K*(4*K) := by
    rw [show (S:ℝ)*(h*u+w*v) = (H*u+W*v : ℝ)+(h*S-H)*u+(w*S-W)*v by ring]
    exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add close he)) we).trans_eq (by ring))
  obtain ⟨uz,vz⟩ := valid u v U V total
  dsimp [u,v] at uz vz
  omega

end MidRigid

namespace MidRigid
open Filter

private theorem independent (u v : ℤ) (eq : (u:ℝ)+v*anaHeight=0) : u=0 ∧ v=0 := by
  by_cases hv : v=0
  · subst v
    simpa using eq
  · have hi : Irrational (Real.sqrt (5209:ℝ)) := by
      simpa using (irrational_sqrt_natCast_iff (n:=5209)).mpr (by decide +kernel)
    exfalso
    apply hi.ne_rat ((75*(v:ℚ)+4*u)/v)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hv : (v:ℝ)≠0)).mpr
    unfold anaHeight at eq
    linarith only [eq]

theorem yySep (i j : ℤ) (eq : 1*(i:ℝ)+(1-anaF anaHeight)*j=0) : i=0 ∧ j=0 := by
  rw [anaFHeight] at eq
  have h := independent (96*i+20*j) (37*j) (by push_cast; linarith only [eq])
  omega

theorem ynSep (i j : ℤ) (eq : anaHeight*(i:ℝ)+(1-(1/2-anaHeight/8))*j=0) : i=0 ∧ j=0 := by
  have h := independent (4*j) (8*i+j) (by push_cast; linarith only [eq])
  omega

theorem heightBracket : 7066/10000 < anaHeight ∧ anaHeight < 7067/10000 := by
  have a : (721733/10000 : ℝ) < Real.sqrt 5209 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 5209 < (721736/10000:ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold anaHeight
  constructor <;> linarith

theorem splitDeficit {u x y v : ℝ} (lo : 1/2 ≤ y) (hi : y ≤ 3/4)
    (yy : v ≤ polYY x y) (yn : v ≤ polYN u x y) :
    polYY x y-v ≤ 3*(polCubic anaHeight-v) ∧ polYN u x y-v ≤ 3*(polCubic anaHeight-v) := by
  let e : ℝ := (4*y-1)/3
  have elo : 1/3 ≤ e := by dsimp [e]; linarith only [lo]
  have ehi : e ≤ 2/3 := by dsimp [e]; linarith only [hi]
  have ident : (1-e)*polYY x y+e*polYN u x y+e*(u-(1/2-y/8))^2=polCubic y := by
    unfold polYY polYN polCubic e
    ring
  have eq : 2*anaHeight^2-75*anaHeight+52=0 := by
    unfold anaHeight
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5209)]
  have peak := polPointwise anaHeight y eq (by linarith [heightBracket.2]) (by linarith only [hi])
  have non := mul_nonneg (show 0≤e by linarith only [elo]) (sq_nonneg (u-(1/2-y/8)))
  have d1 := mul_nonneg (show 0≤1-e-1/3 by linarith only [ehi]) (sub_nonneg.mpr yy)
  have d2 := mul_nonneg (show 0≤e-1/3 by linarith only [elo]) (sub_nonneg.mpr yn)
  constructor <;> nlinarith only [ident,peak,non,d1,d2,yy,yn]

theorem coordsClose {S A X Y B : ℝ} (large : 100 ≤ S)
    (near : polCubic anaHeight*S^2-2 ≤ B)
    (mid : 1/2 ≤ Y/S) (yy : B/S^2 ≤ polYY (X/S) (Y/S))
    (yn : B/S^2 ≤ polYN (A/S) (X/S) (Y/S))
    (st : B/S^2+(71/64)*(Y/S-anaHeight)^2+(1/3)*(A/S-(1/2-(Y/S)/8))^2 ≤ polCubic anaHeight) :
    |Y-anaHeight*S|≤2 ∧ |X-anaF anaHeight*S|≤14 ∧ |A-(1/2-anaHeight/8)*S|≤4 ∧
    polYY (X/S) (Y/S)*S^2 - B ≤ 6 ∧ polYN (A/S) (X/S) (Y/S)*S^2 - B ≤ 6 := by
  have sp : 0<S := by linarith only [large]
  have sq := sq_pos_of_pos sp
  have sup : 10000≤S^2 := by nlinarith only [sq_nonneg (S-100),large]
  have sub : polCubic anaHeight-2/S^2 ≤ B/S^2 := by
    apply (le_div_iff₀ sq).mpr
    rwa [sub_mul,div_mul_cancel₀ _ sq.ne']
  have sm : 2/S^2 ≤ 1/1024 := (div_le_iff₀ sq).mpr (by linarith only [sup])
  have near' : (5209*Real.sqrt 5209-375203)/1536-2/S^2 ≤ B/S^2 := by rw [←peakDensity]; exact sub
  obtain ⟨dy,dx⟩ := locateGrid sp sm mid near' yy yn st
  have tan := locateTangent sp dy dx
  change (Y-anaHeight*S)^2 ≤ 2 at dy
  have dy' : |Y-anaHeight*S|≤2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]; linarith only [dy]
  have tan' : |X-(S*anaF anaHeight+(-7/6+anaHeight/24)*(Y-anaHeight*S))|≤1 := by
    exact tan.trans ((div_le_iff₀ sp).mpr (by linarith only [large]))
  have sl : |-7/6+anaHeight/24|≤2 := by rw [abs_le]; constructor <;> linarith [heightBracket.1,heightBracket.2]
  have tx := mul_le_mul sl dy' (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  rw [←abs_mul] at tx
  have axs : (A-(S/2-Y/8))^2 ≤ 6 := by
    have e : (1/3)*(A/S-(1/2-(Y/S)/8))^2 ≤ 2/S^2 := by
      nlinarith only [st,sub,sq_nonneg (Y/S-anaHeight)]
    have f := (le_div_iff₀ sq).mp e
    field_simp [sp.ne'] at f
    nlinarith only [f]
  have ax' : |A-(S/2-Y/8)|≤3 := by
    apply le_of_sq_le_sq _ (by norm_num); rw [sq_abs]; linarith only [axs]
  have hh : Y/S≤3/4 := by
    apply (div_le_iff₀ sp).mpr
    have lo := (abs_le.mp dy').2
    nlinarith only [lo,large, mul_le_mul_of_nonneg_right heightBracket.2.le sp.le]
  obtain ⟨c₁,c₂⟩ := splitDeficit mid hh yy yn
  have out {v : ℝ} (h : v-B/S^2 ≤ 3*(polCubic anaHeight-B/S^2)) : v*S^2-B≤6 := by
    have e := mul_le_mul_of_nonneg_right h sq.le
    rw [sub_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ sq.ne'] at e
    linarith only [e,near]
  refine ⟨dy',?_,?_,out c₁,out c₂⟩
  · rw [abs_le] at tan' tx ⊢
    constructor <;> linarith only [tan'.1,tan'.2,tx.1,tx.2]
  · rw [abs_le] at dy' ax' ⊢
    constructor <;> linarith only [dy'.1,dy'.2,ax'.1,ax'.2]

end MidRigid

namespace MidRigid

theorem thirdShape  {d : PolBox} (u : d.Unit) (ok : polTip 2 d = true)
    {a : ℚ} {q s t : PolPt} (mem : d.In a q) (us : polUnit s) (ut : polUnit t)
    (high : 48714/100000  ≤  min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t)) :
    (a,1-a)  ≤  q ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧ q.1 ≤ t.1 ∧ t.2 ≤ 1-a := by
  obtain ⟨al,ah,xl,xh,yl,yh⟩ := mem
  obtain ⟨a₀,_,a₁,x₀,_,x₁,y₀,_,y₁⟩ := u
  let r : PolPt := (a,1-a)
  let R : PolPt := (d.ah,1-d.al)
  let Q : PolPt := (d.xh,d.yh)
  let P : PolPt := (d.xl,d.yl)
  have apos : 0  ≤  a := a₀.trans al
  have acap : a  ≤  1/2 := ah.trans a₁
  have ur : polUnit r := ⟨apos,by dsimp [r]; linarith,by dsimp [r]; linarith,by dsimp [r]; linarith⟩
  have uR : polUnit R := ⟨by dsimp [R]; linarith,by dsimp [R]; linarith,
    by dsimp [R]; linarith,by dsimp [R]; linarith⟩
  have uq : polUnit q := ⟨x₀.trans xl,xh.trans x₁,y₀.trans yl,yh.trans y₁⟩
  have uQ : polUnit Q := ⟨uq.1.trans xh,x₁,uq.2.2.1.trans yh,y₁⟩
  have uP : polUnit P := ⟨x₀,xl.trans uq.2.1,y₀,yl.trans uq.2.2.2⟩
  have rR : r  ≤  R := ⟨ah,sub_le_sub_left al _⟩
  let bound : Prop := (a,1-a)  ≤  q ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧ q.1 ≤ t.1 ∧ t.2 ≤ 1-a
  change bound
  have cert (low : min (polYesYes r q s) (polYesNo r q t)  ≤  traceCut) : bound := by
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
  simp only [polTip,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ox,oy,oxy⟩,ys₁⟩,ys₂⟩,nt₁⟩,nt₂⟩ := ok
  by_cases c₁ : s.1  ≤  d.xh
  · exact py ys₁ ⟨us.1,c₁,us.2.2.1,us.2.2.2⟩
  by_cases c₂ : d.yl  ≤  s.2
  · exact py ys₂ ⟨us.1,us.2.1,c₂,us.2.2.2⟩
  by_cases c₃ : t.1  ≤  d.xh
  · exact pn nt₁ ⟨ut.1,c₃,ut.2.2.1,ut.2.2.2⟩
  by_cases c₄ : 1-d.ah  ≤  t.2
  · exact pn nt₂ ⟨ut.1,ut.2.1,c₄,ut.2.2.2⟩
  have above : (a,1-a)  ≤  q := ⟨ah.trans (ox.trans xl), by dsimp; linarith⟩
  exact ⟨above,by linarith,by linarith,by linarith,by linarith⟩

def localBox : PolBox := ⟨411/1000,412/1000,519/1000,520/1000,706/1000,707/1000⟩

theorem localShape {a : ℚ} {q s t : PolPt} (mem : localBox.In a q) (us : polUnit s) (ut : polUnit t)
    (high : 48714/100000  ≤  min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t)) :
    (a,1-a)  ≤  q ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧ q.1 ≤ t.1 ∧ t.2 ≤ 1-a :=
  thirdShape (d:=localBox) (by norm_num [localBox,PolBox.Unit]) (by decide +kernel) mem us ut high

end MidRigid

namespace MidRigid

theorem localMem {S A X Y : ℚ} (large : 1000000 ≤ S)
    (hc : |(Y:ℝ)-anaHeight*S|≤2 ∧ |(X:ℝ)-anaF anaHeight*S|≤14 ∧ |(A:ℝ)-(1/2-anaHeight/8)*S|≤4) :
    localBox.In (A/S) (X/S,Y/S) := by
  obtain ⟨dy,dx,da⟩ := hc
  rw [anaFHeight] at dx
  rw [abs_le] at dy dx da
  have ls : (1000000:ℝ)≤S := by exact_mod_cast large
  have sp : (0:ℝ)<S := by linarith only [ls]
  have hl := mul_le_mul_of_nonneg_right heightBracket.1.le sp.le
  have hh := mul_le_mul_of_nonneg_right heightBracket.2.le sp.le
  unfold localBox PolBox.In
  dsimp only
  repeat' constructor
  all_goals apply (Rat.cast_le (K:=ℝ)).mp
  all_goals push_cast
  all_goals first | apply (le_div_iff₀ sp).mpr | apply (div_le_iff₀ sp).mpr
  all_goals linarith only [dy.1,dy.2,dx.1,dx.2,da.1,da.2,hl,hh,ls]

theorem leafProducts {r q s t : PolPt} (rq : r ≤ q)
    (qs : q.1 ≤ s.1) (sq : s.2 ≤ q.2) (qt : q.1 ≤ t.1) (tr : t.2 ≤ r.2) :
    polTriple r q s = q.1*q.2+(s.1-q.1)*s.2 ∧
    polPair r q + polRect (polRef s) = q.1*q.2+(1-s.1)*(1-s.2) ∧
    polPair r t + polRect (polRef q) = r.1*r.2+(1-q.1)*(1-q.2)+(t.1-r.1)*t.2 ∧
    polRect r + polPair (polRef q) (polRef t) = r.1*r.2+(1-q.1)*(1-q.2)+(1-t.1)*(q.2-t.2) := by
  have rs := rq.1.trans qs
  have rt := rq.1.trans qt
  have tq := tr.trans rq.2
  have c₁ : 1-t.1 ≤ 1-q.1 := by linarith
  have c₂ : 1-q.2 ≤ 1-t.2 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · simp only [polTriple,polPair,polMeet,polRect,min_eq_left rq.1,min_eq_left rq.2,min_eq_left rs,
      min_eq_left qs,min_eq_right sq]
    ring
  · simp only [polPair,polMeet,polRect,polRef,min_eq_left rq.1,min_eq_left rq.2]
    ring
  · simp only [polPair,polRect,polMeet,polRef,min_eq_left rt,min_eq_right tr]
    ring
  · simp only [polPair,polRect,polMeet,polRef,min_eq_left c₂,min_eq_right c₁]
    ring

theorem rectCost (S A X Y U V G H : ℚ) (sp : 0<S)
    (rq : (A/S,1-A/S) ≤ (X/S,Y/S)) (qs : X/S≤U/S) (sq : V/S≤Y/S)
    (qt : X/S≤G/S) (tr : H/S≤1-A/S) :
    let p : PolPt := (A/S,1-A/S)
    let q : PolPt := (X/S,Y/S)
    let s : PolPt := (U/S,V/S)
    let t : PolPt := (G/S,H/S)
    polTriple p q s * S^2 = X*Y+(U-X)*V ∧
    (polPair p q + polRect (polRef s))*S^2 = X*Y+(S-U)*(S-V) ∧
    (polPair p t + polRect (polRef q))*S^2 = A*(S-A)+(S-X)*(S-Y)+(G-A)*H ∧
    (polRect p + polPair (polRef q) (polRef t))*S^2 = A*(S-A)+(S-X)*(S-Y)+(S-G)*(Y-H) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := leafProducts (r:=(A/S,1-A/S)) (q:=(X/S,Y/S))
    (s:=(U/S,V/S)) (t:=(G/S,H/S)) rq qs sq qt tr
  dsimp only at *
  rw [h₁,h₂,h₃,h₄]
  repeat' constructor
  all_goals field_simp [sp.ne']

end MidRigid

namespace MidRigid
open Filter

def point (S X Y : ℤ) : PolPt := ((X:ℚ)/S,(Y:ℚ)/S)
def rootPt (S A : ℤ) : PolPt := ((A:ℚ)/S,1-(A:ℚ)/S)
noncomputable def pArea (S X Y : ℤ) : ℝ := (X:ℝ)*Y+((S:ℝ)-X)*S/4
noncomputable def fArea (S A X Y : ℤ) : ℝ := (A:ℝ)*(S-A)+((S:ℝ)-X)*(S-Y)+((S:ℝ)-A)*Y/4
structure Exact (S A X Y U V G H : ℤ) : Prop where
  yyX : 2*U=S+X
  yyY : 2*V=S
  ynX : 2*G=S+A
  ynY : 2*H=Y
  even : Even S ∧ Even A ∧ Even X ∧ Even Y
  boundB : |384*X+148*Y-304*S|≤6000
  boundD : |8*A-4*S+Y|≤34
  boundJ : |pArea S X Y-fArea S A X Y|≤6
  margins : 69*S≤100*Y ∧ 100*Y≤72*S ∧ 47*S≤100*X ∧ 100*X≤56*S ∧ 40*S≤100*A ∧ 100*A≤43*S
  interior : 1<A ∧ A<S-1 ∧ 1<X ∧ X<S-1 ∧ 1<Y ∧ Y<S-1 ∧ 1<U ∧ U<S-1 ∧ 1<V ∧ V<S-1
  yesArea : ((polTriple (rootPt S A) (point S X Y) (point S U V) * (S:ℚ)^2 : ℚ):ℝ) = pArea S X Y
  yesMix : (((polPair (rootPt S A) (point S X Y)+polRect (polRef (point S U V))) * (S:ℚ)^2 : ℚ):ℝ) = pArea S X Y
  mixYes : (((polPair (rootPt S A) (point S G H)+polRect (polRef (point S X Y))) * (S:ℚ)^2 : ℚ):ℝ) = fArea S A X Y
  mixNo : (((polRect (rootPt S A)+polPair (polRef (point S X Y)) (polRef (point S G H))) * (S:ℚ)^2 : ℚ):ℝ) = fArea S A X Y

theorem stockCenters :
    ∀ᶠ N : ℕ in atTop,∀ S A X Y U V G H : ℤ,∀ B : ℝ,S=(N:ℤ)+1 →
    (0<A ∧ A≤X ∧ X<S ∧ 0<Y ∧ Y≤S ∧ X≤U ∧ U≤S ∧ 0≤V ∧ V≤S ∧ A≤G ∧ G≤S ∧ 0≤H ∧ H≤Y) →
    |(Y:ℝ)-anaHeight*S|≤2 → |(X:ℝ)-anaF anaHeight*S|≤14 → |(A:ℝ)-(1/2-anaHeight/8)*S|≤4 →
    B≤pArea S X Y → B≤fArea S A X Y → pArea S X Y-B≤6 → fArea S A X Y-B≤6 →
    localBox.In ((A:ℚ)/S) (point S X Y) →
    let p := rootPt S A
    let q := point S X Y
    let s := point S U V
    let t := point S G H
    (p ≤ q ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧ q.1 ≤ t.1 ∧ t.2 ≤ p.2) →
    B≤((min (polYesYes p q s) (polYesNo p q t)*(S:ℚ)^2 : ℚ):ℝ) → Exact S A X Y U V G H := by
  have e₁ := eventuallyCentered (1-anaF anaHeight) 1 30 (by norm_num) yySep
  have e₂ := eventuallyCentered (1-(1/2-anaHeight/8)) anaHeight 30 (by norm_num) ynSep
  have lift {p : ℕ → Prop} (hp : ∀ᶠ i in atTop,p i) : ∀ᶠ i in atTop,p (i+1) := by
    obtain ⟨M,hM⟩ := eventually_atTop.1 hp
    exact eventually_atTop.2 ⟨M,fun j hj => hM _ (by omega)⟩
  filter_upwards [lift e₁,lift e₂,eventually_ge_atTop 1000000] with N c₁ c₂ nbig S A X Y U V G H B sN bounds dy dx da lp lf up uf box
  dsimp only
  intro shape price
  obtain ⟨ap,ax,xs,yp,ys,xu,us,vp,vs,ag,gs,hp,hy⟩ := bounds
  have big : (1000000:ℤ) ≤ S := by omega
  have sp : (0:ℚ)<S := by exact_mod_cast (show (0:ℤ)<S by omega)
  have area := rectCost S A X Y U V G H sp shape.1 shape.2.1 shape.2.2.1 shape.2.2.2.1 shape.2.2.2.2
  change _ ∧ _ ∧ _ ∧ _ at area
  obtain ⟨a₁,a₂,a₃,a₄⟩ := area
  change B ≤ ((min (min _ _) (min _ _)*(S:ℚ)^2:ℚ):ℝ) at price
  simp only [min_mul_of_nonneg _ _ (sq_nonneg (S:ℚ))] at price
  have r₁ := congrArg (fun z : ℚ => (z:ℝ)) a₁
  have r₂ := congrArg (fun z : ℚ => (z:ℝ)) a₂
  have r₃ := congrArg (fun z : ℚ => (z:ℝ)) a₃
  have r₄ := congrArg (fun z : ℚ => (z:ℝ)) a₄
  change B ≤ ((min (min _ _) (min _ _):ℚ):ℝ) at price
  simp only [Rat.cast_min] at price
  obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := le_min_iff.mp price |>.imp le_min_iff.mp le_min_iff.mp
  change B ≤ ((polTriple _ _ _ * (S:ℚ)^2 :ℚ):ℝ) at g₁
  change B ≤ (((polPair _ _ + polRect _)* (S:ℚ)^2 :ℚ):ℝ) at g₂
  change B ≤ (((polPair _ _ + polRect _)* (S:ℚ)^2 :ℚ):ℝ) at g₃
  change B ≤ (((polRect _ + polPair _ _)* (S:ℚ)^2 :ℚ):ℝ) at g₄
  unfold rootPt point at g₁ g₂ g₃ g₄
  rw [r₁] at g₁; rw [r₂] at g₂; rw [r₃] at g₃; rw [r₄] at g₄
  push_cast at g₁ g₂ g₃ g₄
  have snr : (S:ℝ) = ((N+1:ℕ):ℝ) := by exact_mod_cast sN
  have yw := c₁ (S-X) S (U-X) V (by omega) (by omega) (by omega) (by omega)
  have nw := c₂ (S-A) Y (G-A) H (by omega) (by omega) (by omega) (by omega)
  rw [←snr] at yw nw
  push_cast at yw nw
  rw [abs_le] at dx dy da
  have yy := yw (by rw [abs_le];constructor <;> linarith only [dx.1,dx.2]) (by norm_num)
    (le_min (by unfold pArea at up; linarith only [up,g₁]) (by unfold pArea at up; linarith only [up,g₂]))
  have yn := nw (by rw [abs_le];constructor <;> linarith only [da.1,da.2])
    (by rw [abs_le];constructor <;> linarith only [dy.1,dy.2])
    (le_min (by unfold fArea at uf; linarith only [uf,g₃]) (by unfold fArea at uf; linarith only [uf,g₄]))
  obtain ⟨ycx,ycy⟩ := yy
  obtain ⟨ncx,ncy⟩ := yn
  have yyc : 2*U=S+X := by omega
  have nyc : 2*G=S+A := by omega
  have margins : 69*S≤100*Y ∧ 100*Y≤72*S ∧ 47*S≤100*X ∧ 100*X≤56*S ∧ 40*S≤100*A ∧ 100*A≤43*S := by
    rcases box with ⟨al,ah,xl,xh,yl,yh⟩
    dsimp [localBox,point] at al ah xl xh yl yh
    rw [le_div_iff₀ sp] at al xl yl
    rw [div_le_iff₀ sp] at ah xh yh
    have pos := sp.le
    repeat' constructor
    all_goals apply (Int.cast_le (R:=ℚ)).mp
    all_goals push_cast
    all_goals linarith only [al,ah,xl,xh,yl,yh,pos]
  have bx : |384*X+148*Y-304*S|≤6000 := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    rw [abs_le]
    rw [anaFHeight] at dx
    constructor <;> linarith only [dx.1,dx.2,dy.1,dy.2]
  have bd : |8*A-4*S+Y|≤34 := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    rw [abs_le]
    constructor <;> linarith only [da.1,da.2,dy.1,dy.2]
  have rU : (U:ℝ)=((S:ℝ)+(X:ℝ))/2 := by linarith only [(show 2*(U:ℝ)=(S:ℝ)+(X:ℝ) by exact_mod_cast yyc)]
  have rG : (G:ℝ)=((S:ℝ)+(A:ℝ))/2 := by linarith only [(show 2*(G:ℝ)=(S:ℝ)+(A:ℝ) by exact_mod_cast nyc)]
  have rV : (V:ℝ)=(S:ℝ)/2 := by linarith only [(show 2*(V:ℝ)=(S:ℝ) by exact_mod_cast ycy)]
  have rH : (H:ℝ)=(Y:ℝ)/2 := by linarith only [(show 2*(H:ℝ)=(Y:ℝ) by exact_mod_cast ncy)]
  refine ⟨yyc,ycy,nyc,ncy,⟨⟨V,by omega⟩,⟨G-V,by omega⟩,⟨U-V,by omega⟩,⟨H,by omega⟩⟩,
    bx,bd,(abs_le.mpr ⟨by linarith only [lp,uf],by linarith only [lf,up]⟩),margins,by rcases margins with ⟨_,_,_,_,_,_⟩;omega,?_,?_,?_,?_⟩
  all_goals unfold rootPt point
  all_goals first | rw [r₁] | rw [r₂] | rw [r₃] | rw [r₄]
  all_goals push_cast
  all_goals first | unfold pArea | unfold fArea
  all_goals simp only [rU,rG,rV,rH]
  all_goals ring

end MidRigid

namespace MidRigid
open Filter
theorem gridRigid :
    ∀ᶠ n : ℕ in atTop,∀ a : Fin n,∀ q s t : Grid.Cell n,∀ B : ℕ,2*(a.val+1)≤n+1 →
    polCubic anaHeight*((n:ℝ)+1)^2-2≤(B:ℝ) →
    (B:ℚ)/((n:ℚ)+1)^2 ≤ min
      (polYesYes (Grid.coords (a,a.rev)) (Grid.coords q) (Grid.coords s))
      (polYesNo (Grid.coords (a,a.rev)) (Grid.coords q) (Grid.coords t)) →
    Exact ((n:ℤ)+1) ((a.val:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)
      ((s.1.val:ℤ)+1) ((s.2.val:ℤ)+1) ((t.1.val:ℤ)+1) ((t.2.val:ℤ)+1) := by
  filter_upwards [stockCenters,eventually_ge_atTop 1000000] with n cent large a q s t B ha near price
  let S : ℤ := (n:ℤ)+1
  let A : ℤ := (a.val:ℤ)+1
  let X : ℤ := (q.1.val:ℤ)+1
  let Y : ℤ := (q.2.val:ℤ)+1
  let U : ℤ := (s.1.val:ℤ)+1
  let V : ℤ := (s.2.val:ℤ)+1
  let G : ℤ := (t.1.val:ℤ)+1
  let H : ℤ := (t.2.val:ℤ)+1
  have ls : (1000000:ℤ)≤S := by dsimp [S]; omega
  have lr : (1000000:ℝ)≤S := by exact_mod_cast ls
  have sp : (0:ℝ)<S := by linarith
  have qp : (0:ℚ)<S := by exact_mod_cast (show (0:ℤ)<S by omega)
  have rootE : Grid.coords (a,a.rev) = rootPt S A := by
    unfold Grid.coords rootPt
    rw [Grid.unitRev]
    simp only [Grid.unitPos,S,A,Int.cast_add,Int.cast_natCast,Int.cast_one]
  have qr : Grid.coords q=point S X Y := by simp [point,Grid.coords,Grid.unitPos,S,X,Y]
  have sr : Grid.coords s=point S U V := by simp [point,Grid.coords,Grid.unitPos,S,U,V]
  have tr : Grid.coords t=point S G H := by simp [point,Grid.coords,Grid.unitPos,S,G,H]
  have unit (v : Grid.Cell n) : polUnit (Grid.coords v) :=
    ⟨(Grid.unitPosBounds v.1).1,(Grid.unitPosBounds v.1).2,(Grid.unitPosBounds v.2).1,(Grid.unitPosBounds v.2).2⟩
  have ne : polCubic anaHeight*(S:ℝ)^2-2≤(B:ℝ) := by simpa only [S,Int.cast_add,Int.cast_natCast,Int.cast_one] using near
  have margin : 48714/100000+1/1000000 ≤ polCubic anaHeight := by
    change _ ≤ polCubic locHeight
    rw [peakDensity]
    have b : (72173402/1000000:ℝ) ≤ Real.sqrt 5209 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [b]
  have bigsq : 2000000 ≤ (S:ℝ)^2 := by nlinarith only [lr,sq_nonneg ((S:ℝ)-1000000)]
  have thresholdR : (48714:ℝ)*(S:ℝ)^2 ≤ 100000*(B:ℝ) := by
    linarith only [ne,bigsq,mul_le_mul_of_nonneg_right margin (sq_nonneg (S:ℝ))]
  have threshNat : 48714*(n+1)^2 ≤ 100000*B := by
    dsimp [S] at thresholdR
    push_cast at thresholdR
    exact_mod_cast thresholdR
  have ineq : (B:ℚ)/(S:ℚ)^2 ≤ min (polYesYes (rootPt S A) (point S X Y) (point S U V))
      (polYesNo (rootPt S A) (point S X Y) (point S G H)) := by
    rw [←rootE,←qr,←sr,←tr]
    simpa [S] using price
  have us := unit s
  have ut := unit t
  rw [sr] at us
  rw [tr] at ut
  have loc := locCombine fastNumberCertificate n (a.val+1) (q.1.val+1) (q.2.val+1) B ha
    (by have := q.1.isLt; omega) (by have := q.2.isLt; omega) threshNat
    ⟨point S U V,point S G H,us,ut,by simpa only [rootPt,point,S,A,X,Y,Int.cast_add,Int.cast_natCast,
      Int.cast_one,Nat.cast_add,Nat.cast_one] using ineq⟩
  dsimp only at loc
  have loc' : (A:ℝ)/S ≤ X/S ∧ 1-(A:ℝ)/S ≤ Y/S ∧ (X:ℝ)/S ≤ Y/S ∧
      (B:ℝ)/(S:ℝ)^2 ≤ polYY (X/S) (Y/S) ∧ (B:ℝ)/(S:ℝ)^2 ≤ polYN (A/S) (X/S) (Y/S) ∧
      (B:ℝ)/(S:ℝ)^2+71/64*((Y:ℝ)/S-anaHeight)^2+1/3*((A:ℝ)/S-(1/2-(Y/S:ℝ)/8))^2 ≤ polCubic anaHeight := by
    simpa only [A,X,Y,S,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one,anaHeight,polYY,polYN] using loc
  obtain ⟨ax,ay,xy,yy,yn,st⟩ := loc'
  have ha' : (A:ℝ)/S ≤ 1/2 := by
    apply (div_le_iff₀ sp).mpr
    have h : 2*A≤S := by dsimp [A,S]; omega
    have h' : 2*(A:ℝ)≤S := by exact_mod_cast h
    linarith only [h']
  obtain ⟨dy,dx,da,up,uf⟩ := coordsClose (by linarith only [lr]) ne (by linarith only [ha',ay]) yy yn st
  have mem := localMem (S:=(S:ℚ)) (A:=(A:ℚ)) (X:=(X:ℚ)) (Y:=(Y:ℚ)) (by exact_mod_cast ls) (by push_cast; exact ⟨dy,dx,da⟩)
  have high : (48714/100000:ℚ) ≤ (B:ℚ)/(S:ℚ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos qp)).mpr
    have h : 48714*(S:ℚ)^2 ≤ 100000*(B:ℚ) := by exact_mod_cast thresholdR
    linarith only [h]
  obtain ⟨rq,qs,sq,qt,rt⟩ := localShape (q:=point S X Y) mem us ut (high.trans ineq)
  have p1 : polYY ((X:ℝ)/S) (Y/S)*(S:ℝ)^2=pArea S X Y := by unfold polYY pArea; field_simp [sp.ne']
  have f1 : polYN ((A:ℝ)/S) (X/S) (Y/S)*(S:ℝ)^2=fArea S A X Y := by unfold polYN fArea; field_simp [sp.ne']
  rw [p1] at up
  rw [f1] at uf
  have lp := (div_le_iff₀ (sq_pos_of_pos sp)).mp yy
  have lf := (div_le_iff₀ (sq_pos_of_pos sp)).mp yn
  rw [p1] at lp
  rw [f1] at lf
  have toInt {i j : ℤ} (e : (i:ℚ)/S≤j/S) : i≤j := by exact_mod_cast (div_le_div_iff_of_pos_right qp).mp e
  have ax' : A≤X := toInt rq.1
  have xu : X≤U := toInt qs
  have ag : A≤G := toInt (rq.1.trans qt)
  have hv : H≤Y := toInt (rt.trans rq.2)
  have inside : 0<A ∧ A≤X ∧ X<S ∧ 0<Y ∧ Y≤S ∧ X≤U ∧ U≤S ∧ 0≤V ∧ V≤S ∧ A≤G ∧ G≤S ∧ 0≤H ∧ H≤Y := by
    dsimp [A,X,Y,U,V,G,H,S] at *
    have := q.1.isLt; have := q.2.isLt; have := s.1.isLt; have := s.2.isLt; have := t.1.isLt
    omega
  apply cent S A X Y U V G H B rfl inside dy dx da lp lf up uf mem ⟨rq,qs,sq,qt,rt⟩
  exact_mod_cast ((div_le_iff₀ (sq_pos_of_pos qp)).mp ineq)
end MidRigid

namespace Grid

private theorem branchScore {n B : ℕ} {d u : Finset (Cell n)} (s : Cell n)
    (hd : Geom.lower d) (hu : Geom.upper u) (du : Disjoint d u)
    (leaf : ∀ c : Bool, Disjoint (addDown d s c) (addUp u s c) →
      B ≤ (addDown d s c).card+(addUp u s c).card) : B ≤ Geom.score d u s := by
  have yes (h : s∉u) := leaf true (Geom.addYesDis hu du h)
  have no (h : s∉d) := leaf false (Geom.addNoDis hd du h)
  change B ≤ min ((d∪down s).card+u.card) (d.card+(u∪up s).card)
  simp only [addDown,addUp,ite_true,ite_false,Bool.false_eq_true] at yes no
  by_cases sd : s∈d
  · have small := yes (Finset.disjoint_left.mp du sd)
    have e : d∪down s=d := Finset.union_eq_left.mpr (fun _ h => hd (memDown.mp h) sd)
    rw [e] at small ⊢
    exact le_min small (small.trans (Nat.add_le_add_left (Finset.card_le_card Finset.subset_union_left) _))
  by_cases su : s∈u
  · have small := no sd
    have e : u∪up s=u := Finset.union_eq_left.mpr (fun _ h => hu (memUp.mp h) su)
    rw [e] at small ⊢
    exact le_min (small.trans (Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _)) small
  exact le_min (yes su) (no sd)

theorem subtreeAreas {n B : ℕ} (site : List Bool → Cell n)
    (light : (site []).1.val+(site []).2.val+2≤n+1) (sorted : (site []).1≤(site []).2)
    (leaf : ∀ y, Leaf.compatible site y →
      B ≤ (Leaf.lower (Leaf.yesSites site y)).card + ((Leaf.upper (Leaf.noSites site y))ᶜ).card) :
    ∃ t : Cell n, 2*((site []).1.val+1)≤n+1 ∧ (B:ℚ)/((n:ℚ)+1)^2 ≤ min
      (polYesYes (coords ((site []).1,(site []).1.rev)) (coords (site [true])) (coords (site [true,true])))
      (polYesNo (coords ((site []).1,(site []).1.rev)) (coords (site [true])) (coords t)) := by
  let p := site []
  let q := site [true]
  let s := site [true,true]
  let r : Cell n := (p.1,p.1.rev)
  have witnessed (b c : Bool) :
      let v := site [true,b]
      let d := addDown (down p) q b
      let u := addUp ∅ q b
      Disjoint (addDown d v c) (addUp u v c) → B≤(addDown d v c).card+(addUp u v c).card := by
    let y := three true b c
    obtain ⟨lo,up⟩ := prefixSets site true b c
    have l : Leaf.lower (Leaf.yesSites site y) = addDown (addDown (down p) q b) (site [true,b]) c := by
      simpa only [forcedDn,addDown,Bool.true_eq,ite_true,Finset.empty_union] using lo
    have h : Leaf.upper (Leaf.noSites site y) = (addUp (addUp ∅ q b) (site [true,b]) c)ᶜ := by
      simpa only [forcedUp,addUp,Bool.true_eq,ite_true] using up
    dsimp only
    intro dis
    have comp : Leaf.compatible site y := by
      unfold Leaf.compatible
      rw [l,h]
      exact fun _ m => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis m)
    simpa only [l,h,compl_compl] using leaf y comp
  have closed : Geom.lower (down p) := fun _ _ xy m => memDown.mpr (xy.trans (memDown.mp m))
  have empty : Geom.upper (∅ : Finset (Cell n)) := fun _ _ _ h => (Finset.notMem_empty _ h).elim
  have yes : B≤Geom.score (down p∪down q) ∅ s := by
    apply branchScore s (Geom.lowerAdd closed q) empty (by simp)
    simpa only [addDown,addUp,Bool.true_eq,ite_true] using witnessed true
  have both : ∃ t : Cell n, B≤Geom.score (down p) (up q) t := by
    by_cases forced : q∈down p
    · have e : down p∪down q=down p := Finset.union_eq_left.mpr (fun _ m => closed (memDown.mp m) forced)
      rw [e] at yes
      exact ⟨s,yes.trans (Geom.score_mono Finset.Subset.rfl (Finset.empty_subset _) _)⟩
    · refine ⟨site [true,false],?_⟩
      have qu : Geom.upper (up q) := fun _ _ xy m => memUp.mpr ((memUp.mp m).trans xy)
      have dis : Disjoint (down p) (up q) := Finset.disjoint_left.mpr (fun _ m e => forced (closed (memUp.mp e) m))
      apply branchScore _ closed qu dis
      simpa only [addDown,addUp,Bool.false_eq_true,ite_false,Finset.empty_union] using witnessed false
  obtain ⟨t,no⟩ := both
  have vr : p.2 ≤ p.1.rev := by
    change p.2.val ≤ n-(p.1.val+1)
    change p.1.val+p.2.val+2≤n+1 at light
    omega
  have inc : down p ⊆ down r := fun _ m => memDown.mpr ((memDown.mp m).trans ⟨le_rfl,vr⟩)
  have yy := yes.trans (Geom.score_mono (Finset.union_subset_union_left inc) Finset.Subset.rfl s)
  have yn := no.trans (Geom.score_mono inc Finset.Subset.rfl t)
  have Ay : (Geom.score (down r ∪ down q) ∅ s : ℚ) = square n * polYesYes (coords r) (coords q) (coords s) := by
    simp only [Geom.score,Finset.card_empty,Nat.add_zero,Finset.empty_union,Nat.cast_min,Nat.cast_add,
      tripleD,pairD,rectU,←mul_add,minScale,polYesYes]
  have An : (Geom.score (down r) (up q) t : ℚ) = square n * polYesNo (coords r) (coords q) (coords t) := by
    simp only [Geom.score,Nat.cast_min,Nat.cast_add,pairD,pairU,rectD,rectU,←mul_add,minScale,polYesNo]
  have ens (h : ℚ) {K : ℕ} (val : (K:ℚ)=square n*h) (hB : B≤K) : (B:ℚ)/((n:ℚ)+1)^2≤h := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold square at val
    rw [mul_comm,←val]
    exact_mod_cast hB
  have sv : (site []).1.val ≤ (site []).2.val := sorted
  exact ⟨t,by omega,le_min (ens _ Ay yy) (ens _ An yn)⟩

end Grid

namespace Grid
open MidRigid

def rigidCoords {n : ℕ} (a : Fin n) (q : Cell n) : Pell2608.Coords :=
  ⟨(n:ℤ)+1,(a.val:ℤ)+1,(q.1.val:ℤ)+1,(q.2.val:ℤ)+1⟩

theorem pointGrid {n : ℕ} (q : Cell n) :
    point ((n:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)=coords q := by
  simp [point,coords,unitPos]

theorem rootGrid {n : ℕ} (a : Fin n) : rootPt ((n:ℤ)+1) ((a.val:ℤ)+1)=coords (a,a.rev) := by
  unfold coords rootPt
  rw [unitRev]
  simp [unitPos]

theorem rigidPureArea {n : ℕ} (a : Fin n) (q s t : Cell n)
    (h : Exact ((n:ℤ)+1) ((a.val:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)
      ((s.1.val:ℤ)+1) ((s.2.val:ℤ)+1) ((t.1.val:ℤ)+1) ((t.2.val:ℤ)+1)) :
    ((square n * polTriple (coords (a,a.rev)) (coords q) (coords s):ℚ):ℝ)=Pell2608.P (rigidCoords a q) := by
  have pure := h.yesArea
  rw [rootGrid,pointGrid,pointGrid] at pure
  simpa only [square,Pell2608.P,rigidCoords,pArea,Int.cast_add,Int.cast_natCast,Int.cast_one,mul_comm] using pure

theorem rigidData {n : ℕ} (a : Fin n) (q s t : Cell n) (B : ℕ)
    (h : Exact ((n:ℤ)+1) ((a.val:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)
      ((s.1.val:ℤ)+1) ((s.2.val:ℤ)+1) ((t.1.val:ℤ)+1) ((t.2.val:ℤ)+1))
    (price : (B:ℚ)/((n:ℚ)+1)^2 ≤ min
      (polYesYes (coords (a,a.rev)) (coords q) (coords s))
      (polYesNo (coords (a,a.rev)) (coords q) (coords t))) :
    let c := rigidCoords a q
    Pell2608.allEven c ∧ Pell2608.Interior c ∧ Pell2608.margins c ∧
    |Pell2608.b c|≤6000 ∧ |Pell2608.d c|≤34 ∧ (B:ℝ)≤Pell2608.F c ∧
    ∃ j : ℤ, Pell2608.T c=64*j ∧ Pell2608.P c-Pell2608.F c=(j:ℝ) ∧ |j|≤6 := by
  let c := rigidCoords a q
  have even : Pell2608.allEven c := h.even
  have mar : Pell2608.margins c := h.margins
  have pos : 0<c.S := by dsimp [c,rigidCoords]; omega
  obtain ⟨j,jT,jF⟩ := Pell2608.integerJ c even
  have small : |Pell2608.P c-Pell2608.F c|≤6 := h.boundJ
  rw [jF] at small
  refine ⟨even,Pell2608.marginsInterior c pos mar,mar,h.boundB,h.boundD,?_,j,jT,jF,by exact_mod_cast small⟩
  have f := h.mixYes
  rw [rootGrid,pointGrid,pointGrid] at f
  have b₁ := price.trans (min_le_right _ _)
  have b₂ := b₁.trans (min_le_left _ _)
  have sq : (0:ℚ)<((n:ℚ)+1)^2 := by positivity
  have le := (div_le_iff₀ sq).mp b₂
  have le' := (Rat.cast_le (K:=ℝ)).mpr le
  apply le'.trans_eq
  simpa only [Pell2608.F,rigidCoords,fArea,Int.cast_add,Int.cast_natCast,Int.cast_one] using f

end Grid

namespace Pell2608
theorem purePrice {b t z : ℕ} (ht : 2≤t) (site : List Bool → Grid.Cell (b+1))
    (hp : Grid.queryPrice b (2*t+z-3) (Mesh.budget (b+2) t z) site)
    (light : (site []).1.val+(site []).2.val+2≤(b+1)+1) (v : Grid.Cell (b+1))
    (e : MidRigid.Exact (((b+1:ℕ):ℤ)+1) (((site []).1.val:ℤ)+1)
      (((site [true]).1.val:ℤ)+1) (((site [true]).2.val:ℤ)+1)
      (((site [true,true]).1.val:ℤ)+1) (((site [true,true]).2.val:ℤ)+1)
      ((v.1.val:ℤ)+1) ((v.2.val:ℤ)+1)) :
    density*((b:ℝ)+2)^2-
      P ⟨((b+1:ℕ):ℤ)+1,((site []).1.val:ℤ)+1,
        ((site [true]).1.val:ℤ)+1,((site [true]).2.val:ℤ)+1⟩ ≤ meshLoss t z (b+2) := by
  classical
  let n := b+1
  let p := site []
  let q := site [true]
  let s := site [true,true]
  let a := p.1
  let cp : Grid.Cell n := (a,a.rev)
  let S : ℤ := (n:ℤ)+1
  let c : Coords := ⟨S,(a.val:ℤ)+1,(q.1.val:ℤ)+1,(q.2.val:ℤ)+1⟩
  let y : Fin 3 → Bool := fun _ => true
  have yi : Grid.three true true true=y := by funext i; fin_cases i <;> rfl
  have emptyNo : Leaf.noSites site y=∅ := by simp [Leaf.noSites,y]
  have univ : Leaf.upper (Leaf.noSites site y)=Finset.univ := by rw [emptyNo]; ext; simp [Leaf.upper]
  have good : Leaf.compatible site y := by unfold Leaf.compatible; rw [univ]; exact Finset.subset_univ _
  have pCost := hp.2 y good
  obtain ⟨_,aBound,_,xBound,_,_,_,uBound,_,_⟩ := e.interior
  have avoid : ∀ i, Leaf.query site y i≠Mesh.large b := by
    intro i hi
    have val := congrArg (fun u : Grid.Cell (b+1) => u.1.val) hi
    fin_cases i
    · change (site []).1.val=b at val; omega
    · change (site [true]).1.val=b at val; omega
    · change (site [true,true]).1.val=b at val; omega
  rw [Leaf.pureTip_true (Mesh.small b) (Mesh.large b) site avoid] at pCost
  let D := Leaf.lower (Leaf.yesSites site y)
  let K := Grid.down cp ∪ Grid.down q ∪ Grid.down s
  have eqD : D=Grid.down p ∪ Grid.down q ∪ Grid.down s := by
    have f := (Grid.prefixSets site true true true).1
    rw [yi] at f
    simpa [D,p,q,s,Grid.forcedDn,Grid.addDown] using f
  have ord : p≤cp := by
    refine ⟨le_rfl,?_⟩
    change (site []).2.val≤(b+1)-((site []).1.val+1)
    omega
  have dk : D⊆K := by
    rw [eqD]
    apply Finset.union_subset_union_left
    apply Finset.union_subset_union_left
    intro u mem
    exact Grid.memDown.mpr ((Grid.memDown.mp mem).trans ord)
  have rPt : Grid.coords cp=MidRigid.rootPt S c.A := by
    unfold Grid.coords MidRigid.rootPt
    rw [Grid.unitRev]
    simp only [Grid.unitPos,cp,S,c,Int.cast_add,Int.cast_natCast,Int.cast_one]
  have pt (u : Grid.Cell n) : Grid.coords u=MidRigid.point S ((u.1.val:ℤ)+1) ((u.2.val:ℤ)+1) := by
    simp [Grid.coords,Grid.unitPos,MidRigid.point,S]
  have cK : (K.card:ℝ)=P c := by
    have card := Grid.tripleD cp q s
    change (K.card:ℚ)=Grid.square n*polTriple (Grid.coords cp) (Grid.coords q) (Grid.coords s) at card
    rw [rPt,pt q,pt s,mul_comm] at card
    have cs : Grid.square n=(S:ℚ)^2 := by simp [Grid.square,S]
    rw [cs] at card
    have land := congrArg (fun x : ℚ => (x:ℝ)) card
    have eA := e.yesArea
    change (((polTriple (MidRigid.rootPt S c.A) (MidRigid.point S c.X c.Y)
      (MidRigid.point S ((s.1.val:ℤ)+1) ((s.2.val:ℤ)+1))*(S:ℚ)^2 : ℚ):ℝ))=P c at eA
    simpa only [Rat.cast_natCast] using land.trans eA
  have nn : ((Finset.univ : Finset (Grid.Cell n)).card)=n^2 := by simp [Grid.Cell,pow_two]
  have free : (Leaf.uncertain site y).card+D.card=n^2 := by
    unfold Leaf.uncertain
    rw [univ]
    change ((Finset.univ : Finset (Grid.Cell n)) \ D).card+D.card=_
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D),nn]
  have dc : (D.card:ℝ)≤P c := by rw [←cK]; exact_mod_cast Finset.card_le_card dk
  let r := 2*t+z-3
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by dsimp [r]; omega)
  have cc : (3+r*(Leaf.uncertain site y).card+1:ℝ)≤(Mesh.budget (b+2) t z:ℝ) := by exact_mod_cast pCost
  have fc : ((Leaf.uncertain site y).card:ℝ)+(D.card:ℝ)=(n:ℝ)^2 := by exact_mod_cast free
  have base : (n:ℝ)^2-P c≤((Mesh.budget (b+2) t z:ℝ)-4)/(r:ℝ) := by
    apply (le_div_iff₀ rp).mpr
    nlinarith only [cc,fc,mul_nonneg rp.le (sub_nonneg.mpr dc),
      congrArg (fun x : ℝ => x*(r:ℝ)) fc]
  change density*((b:ℝ)+2)^2-P c≤_
  dsimp only [meshLoss]
  change _≤((Mesh.budget (b+2) t z:ℝ)-4)/(r:ℝ)-((((b+2:ℕ):ℝ)-1)^2-density*((b+2:ℕ):ℝ)^2)
  dsimp only [n] at base
  push_cast at base ⊢
  linarith only [base]
end Pell2608

namespace Pell2608

noncomputable def targetCount (n r q : ℕ) : ℕ :=
  ⌈(n:ℝ)^2-((q:ℝ)-3)/(r:ℝ)⌉₊

theorem targetLe {b r q : ℕ} (hr : 0<r) {site : List Bool → Grid.Cell (b+1)}
    (prices : Grid.queryPrice b r q site) (y : Fin 3 → Bool) (comp : Leaf.compatible site y) :
    targetCount (b+1) r q ≤ (Leaf.lower (Leaf.yesSites site y)).card+
      ((Leaf.upper (Leaf.noSites site y))ᶜ).card := by
  classical
  let d := Leaf.lower (Leaf.yesSites site y)
  let u := Leaf.upper (Leaf.noSites site y)
  let f := (Leaf.uncertain site y).card
  have inc : d ⊆ u := comp
  have cnt : f+d.card+uᶜ.card = (b+1)^2 := by
    have su := Finset.card_le_univ u
    simp only [Fintype.card_prod,Fintype.card_fin] at su
    change (u \ d).card+d.card+uᶜ.card=(b+1)^2
    rw [Finset.card_sdiff_of_subset inc,Finset.card_compl,Fintype.card_prod,Fintype.card_fin,pow_two]
    have := Finset.card_le_card inc
    omega
  have pay := prices.2 y comp
  have pr : 3+r*f ≤ q := by dsimp [f]; omega
  have cr : (f:ℝ)+d.card+uᶜ.card=((b+1:ℕ):ℝ)^2 := by exact_mod_cast cnt
  have price : 3+(r:ℝ)*(f:ℝ) ≤ (q:ℝ) := by exact_mod_cast pr
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have low : (f:ℝ)≤((q:ℝ)-3)/r := (le_div_iff₀ rp).mpr (by linarith)
  apply Nat.ceil_le.mpr
  change _ ≤ ((d.card+uᶜ.card:ℕ):ℝ)
  push_cast at cr ⊢
  linarith only [low,cr]

theorem targetBounds {b t z : ℕ} (ht : 2≤t) (low : meshLoss t z (b+2)≤1) :
    let r := 2*t+z-3
    let B := targetCount (b+1) r (Mesh.budget (b+2) t z)
    let S : ℝ := (b:ℝ)+2
    polCubic anaHeight*(((b+1:ℕ):ℝ)+1)^2-2≤(B:ℝ) ∧
    density*S^2-meshLoss t z (b+2)-1/(r:ℝ)≤(B:ℝ) := by
  let r := 2*t+z-3
  let q := Mesh.budget (b+2) t z
  have one : 1≤(r:ℝ) := by exact_mod_cast (show 1≤r by dsimp [r];omega)
  have rp : 0<(r:ℝ) := by linarith
  have h := Nat.le_ceil (((b+1:ℕ):ℝ)^2-((q:ℝ)-3)/r)
  change _ ≤ (targetCount (b+1) r q:ℝ) at h
  have eq : meshLoss t z (b+2) =
      ((q:ℝ)-4)/r-(((b:ℝ)+1)^2-density*((b:ℝ)+2)^2) := by
    unfold meshLoss; dsimp [q,r]; push_cast; ring
  have div : ((q:ℝ)-3)/r = (q-4)/r+1/r := by ring
  have inv : 1/(r:ℝ)≤1 := (div_le_iff₀ rp).mpr (by linarith)
  have density_eq : polCubic anaHeight = density := Mesh.densityEq
  rw [div] at h
  push_cast at h
  dsimp only
  change _ ≤ (targetCount (b+1) r q:ℝ) ∧ _ ≤ (targetCount (b+1) r q:ℝ)
  rw [density_eq]; push_cast
  constructor <;> linarith only [eq,low,h,inv]
end Pell2608

namespace Pell2608
open Filter
theorem physicalLower (t z : ℕ) (ht : 2≤t) :
    lowerPrice (2*t+z-3) (meshLoss t z) := by
  classical
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp MidRigid.gridRigid
  refine ⟨6000,by norm_num,k+3,?_⟩
  intro S large loss
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, S=b+2 := ⟨S-2,by omega⟩
  have hb : 0<b := by omega
  let r := 2*t+z-3
  let B := targetCount (b+1) r (Mesh.budget (b+2) t z)
  have rp : 0<r := by dsimp only [r]; omega
  obtain ⟨site,price,sorted,light⟩ := Grid.orientedBudget (z:=z) hb ht
  obtain ⟨v,half,sc⟩ := Grid.subtreeAreas (B:=B) site light sorted (targetLe rp price)
  obtain ⟨near,lower⟩ := targetBounds ht loss
  have h := hk (b+1) (by omega) (site []).1 (site [true]) (site [true,true]) v B half near sc
  let c := Grid.rigidCoords (site []).1 (site [true])
  obtain ⟨he,hi,_,bb,dd,bf,j,jt,_,jj⟩ :=
    Grid.rigidData (site []).1 (site [true]) (site [true,true]) v B h sc
  have eq : c.S=(b+2:ℕ) := by dsimp [c,Grid.rigidCoords];push_cast;ring
  have es : (c.S:ℝ)=(b:ℝ)+2 := by exact_mod_cast (show c.S=(b:ℤ)+2 by exact_mod_cast eq)
  refine ⟨c,j,eq,hi,he,jt,?_,?_,?_,?_⟩
  · exact_mod_cast bb
  · change |d c|≤34 at dd
    exact_mod_cast (show |d c|≤6000 by omega)
  · exact_mod_cast (show |j|≤6000 by omega)
  · rw [price_max r c j jt,es]
    apply max_le
    · exact purePrice ht site price light v h
    · change density*((b:ℝ)+2)^2-meshLoss t z (b+2)-1/(r:ℝ) ≤ (B:ℝ) at lower
      change (B:ℝ)≤F c at bf
      linarith only [lower,bf]
end Pell2608
end PEqualNP.Outside.L_lib_2608

open PEqualNP.Outside.L_lib_2608

theorem PEqualNP.Outside.L_lib_2608 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
   let r := 2*t+z-3
   let root := Real.sqrt 5209
   let h := (75-root)/4
   let threshold : ℝ := if r = 1 then 9/(4*root)+1/4-h else 25/(16*root)+(h-1/4)/12
   let loss := fun S : Nat => ((Q S t z : ℝ)-4)/(r : ℝ)-(((S : ℝ)-1)^2-density*(S : ℝ)^2)
   ∀ δ : ℝ, 0 < δ →
     (∃ N : Nat, ∀ S : Nat, N ≤ S → threshold-δ < loss S) ∧
     (∀ N : Nat, ∃ S : Nat, max 3 N ≤ S ∧ loss S < threshold+δ))) := by
  refine ⟨PEqualNP.Outside.L_lib_2608.Mesh.budget,fun b hb => PEqualNP.Outside.L_lib_2608.Mesh.physicalBudget hb,?_⟩
  intro t z ht
  dsimp only
  intro δ hδ
  have k := PEqualNP.Outside.L_lib_2608.Pell2608.endpoints (show 1≤2*t+z-3 by omega) (PEqualNP.Outside.L_lib_2608.Pell2608.meshLoss t z)
    (PEqualNP.Outside.L_lib_2608.Pell2608.physicalLower t z ht) (PEqualNP.Outside.L_lib_2608.Pell2608.physicalUpper t z ht) δ hδ
  by_cases er : 2*t+z-3=1 <;> simpa only [Pell2608.meshLoss,Pell2608.threshold,Pell2608.density,Pell2608.hh,Pell2608.lam,er,if_true,if_false] using k
