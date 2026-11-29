import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2574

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
    rw [standard d, ite_eq_left rfl,u,v]
    omega
  by_cases q : penalty bot top J < 2
  · obtain ⟨u,v,d⟩ := exceptional bot top least greatest read ij ii ss tt diff.symm q
    have d' : ¬ (e ∈ I ↔ e ∈ J) := fun h => d h.symm
    apply terminalSeparate _ _ _ _ _ _ _ e (getDiff d')
    rw [standard d', ite_eq_left rfl,u,v]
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

namespace RowLift

abbrev Word := Nat → Fin 3

def Up (a c : Fin 3) := (a.val + 1) % 3 = c.val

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
    simp only [piece,ng,and_false,ite_false]
    cases a : s.cell x y <;> cases c : s.cell (x+1) y <;>
      simp only [Bool.false_eq_true, eq_self,ite_true,ite_false] <;>
      simp_all only [junc,mid,gap,side,true_implies,not_and] <;>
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

theorem in_box {b i : Nat} (_h : i≤width b+1) :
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
    simp [base,draw,zeroCell]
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
  simp [base,draw,zeroCell,sel,piece_mid h]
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
  simp [toView,mesh,band,and_assoc]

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

noncomputable def anaHeight : ℝ := (75 - Real.sqrt 5209)/4

noncomputable def anaC (y : ℝ) := -1/12+13*y/8-75*y^2/64+y^3/48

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
    simp only [anaFreeMem, Finset.mem_image, forall_exists_index, and_imp,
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
    simp only [A,Finset.mem_product,Finset.mem_Iic] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ioc q.1 z.1) ×ˢ (Finset.Iic z.2)
  have fB := anaFreeDown yes no hz B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ioc] at hp
    exact ⟨hp.1.2,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ioc] at hp hq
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
    simp only [A,Finset.mem_product,Finset.mem_Iic] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici z.1) ×ˢ (Finset.Ici z.2)
  have fB := anaFreeUp yes no hz B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Ici] at hp
    exact ⟨hp.1,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici] at hp hq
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
    simp only [A,Finset.mem_product,Finset.mem_Iic] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici q.1) ×ˢ (Finset.Ici q.2)
  have fB := anaFreeUp yes no hq B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Ici] at hp
    exact ⟨hp.1,hp.2⟩)
  let C := (Finset.Ioc r.1 z.1) ×ˢ (Finset.Iic z.2)
  have fC := anaFreeDown yes no hz C (by
    intro p hp
    simp only [C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ioc] at hp
    exact ⟨hp.1.2,hp.2⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici] at hp hq
    omega
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ioc] at hp hq
    omega
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [B,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ioc] at hp hq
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
    simp only [A,Finset.mem_product,Finset.mem_Iic] at hp
    exact ⟨hp.1,hp.2⟩)
  let B := (Finset.Ici q.1) ×ˢ (Finset.Ici q.2)
  have fB := anaFreeUp yes no hq B (by
    intro p hp
    simp only [B,Finset.mem_product,Finset.mem_Ici] at hp
    exact ⟨hp.1,hp.2⟩)
  let C := (Finset.Ici z.1) ×ˢ (Finset.Ico z.2 q.2)
  have fC := anaFreeUp yes no hz C (by
    intro p hp
    simp only [C,Finset.mem_product,Finset.mem_Ici,Finset.mem_Ico] at hp
    exact ⟨hp.1,hp.2.1⟩)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,B,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici] at hp hq
    omega
  have dAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,C,Finset.mem_product,Finset.mem_Iic,Finset.mem_Ici,Finset.mem_Ico] at hp hq
    omega
  have dBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [B,C,Finset.mem_product,Finset.mem_Ici,Finset.mem_Ico] at hp hq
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

private theorem anaTiny {n : ℕ} (hn : 2 ≤ n) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup := by
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let site (xs : List Bool) : AnaGrid n :=
    match xs.length with
    | 0 => (z,z)
    | 1 => (z,o)
    | _ => (o,z)
  refine ⟨site,?_⟩
  intro y
  have reads (f : Fin 3 → AnaGrid n) : List.ofFn f = [f 0,f 1,f 2] := by rfl
  rw [reads]
  simp [Leaf.query,site,z,o]

section

namespace Mesh

noncomputable def budget (S t z : ℕ) : ℕ := by
  classical
  let b := S-2
  exact if h : ∃ v : ℕ, ∀ q, canRead b t z q (idealsDrawn b) ↔ v≤q then h.choose else 0

theorem budgetSpec {b t z : ℕ} (hb : 0<b) (ht : 2≤t) (q : ℕ) :
    canRead b t z q (idealsDrawn b) ↔ budget (b+2) t z ≤ q := by
  classical

  classical
  obtain ⟨site,nd⟩ := anaTiny (n:=b+1) (by omega)
  let r := 2*t+z-3
  let R (q : Nat) := Leaf.recover (small b) (large b) bAt fAt t z q
  have ex : ∃ q, R q := by
    refine ⟨4+r*Fintype.card (Site b),?_⟩
    apply Leaf.recoverUpper (small b) (large b) smallest largest bAt fAt sepAt t z _ ht site nd
    intro y _
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) _
  let K := Nat.find ex
  have spec : ∀ q, canRead b t z q (idealsDrawn b) ↔ K ≤ q := by
    intro q
    rw [mesh_recover]
    exact ⟨Nat.find_min' ex, fun le => Leaf.recover_mono (Nat.find_spec ex) le⟩
  have witness : ∃ v : ℕ, ∀ q, canRead b t z q (idealsDrawn b) ↔ v≤q := ⟨K,spec⟩
  simpa only [budget,Nat.add_sub_cancel,dite_eq_left witness] using witness.choose_spec q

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
  let _n := b+1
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
  · intro t z ht q

    have core := (physical_game_iff b t z q).trans (budgetSpec hb ht q)
    convert core using 1
    simp only [canRead,fits,legal,path,probes,profileOK,spent,← ok_on_view,← fixed_fin,side,agree]
    congr!


end Mesh


end

section

namespace Mesh

noncomputable def density : ℝ := (5209*Real.sqrt 5209-375203)/1536

theorem densityEq : anaC anaHeight = density := by
  unfold anaC anaHeight density
  linear_combination -(Real.sqrt 5209)/3072 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5209)

def goodWidth (S t z : ℕ) (L : ℝ) : Prop :=
  (budget S t z:ℝ) ≤ 4+((2*t+z-3:ℕ):ℝ)*(((S:ℝ)-1)^2-density*(S:ℝ)^2+L)


end Mesh


end


end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574.Geometry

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
      (by linarith only [u]) (by linarith only [v]) using 1; ring
  have left := vertical a b
  have right := vertical c d
  unfold CellPoly.eval at *
  convert cellLinearCap (t := t) (m := p.xy*y+p.xcoef) (b := p.ycoef*y+p.c) xl xh
    (by linarith only [left]) (by linarith only [right]) using 1; ring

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

theorem unitRev {n : Nat} (t : Fin n) : unitPos t.rev=1-unitPos t := by
  have h : (t.rev.val : ℚ)+(t.val : ℚ)+1=n := by
    exact_mod_cast (show t.rev.val+t.val+1=n by change n-(t.val+1)+t.val+1=n; have := t.isLt; omega)
  change (((n-(t.val+1) : Nat) : ℚ)+(t.val:ℚ)+1) = n at h
  dsimp [unitPos]; field_simp; linarith


end Grid

section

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

theorem anaFHeight : anaF anaHeight = (76-37*anaHeight)/96 := by
  unfold anaF
  linear_combination anaHeightEq/96


end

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
  all_goals split_ifs <;> simp [mul_comm]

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
  cases two <;> simp [tracePlus,iPlus,ITrace.toQ,iTerms,iPairQ,iRectQ,iMeetQ,iRefQ,one,iArea]; ring_nf

private theorem iMinusQ (two : Bool) (r q : IPt) : traceMinus two (iPt r) (iPt q)=(iMinus two r q).toQ := by
  have one : (1,1)=iPt (2048,2048) := by norm_num [iPt,iCoord]
  cases two <;> simp [traceMinus,iMinus,ITrace.toQ,iTerms,iPairQ,iRectQ,iRefQ,one,iArea]; ring_nf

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
        rw [ite_eq_left cut]
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr ⟨ih _ a,ih _ b⟩
      next cut =>
        rw [ite_eq_right cut]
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
  | zero => simp only [polTip,rr,qq]; apply hlast _ _ _ ⟨0,2048,0,2048⟩ _ _ h; norm_num [ICellBox.toQ]
  | succ mode =>
    cases mode with
    | zero => simp only [polTip,rr,pp]; apply hlast _ _ _ ⟨0,2048,0,2048⟩ _ _ h; norm_num [ICellBox.toQ]
    | succ mode =>
      simp only [iTip,Bool.and_eq_true_iff,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ord,a⟩,b⟩,c⟩,e⟩ := h
      simp only [polTip,rr,qq,pp,Bool.and_eq_true_iff,decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨(iCoordLe ..).mpr ord.1,?_,(iCoordLe ..).mpr ord.2.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
      · change 1-iCoord d.al ≤ iCoord d.yl
        rw [iCoordRef,iCoordLe]; exact ord.2.1
      · apply hlast _ _ _ ⟨0,d.xh,0,2048⟩ _ _ a
        norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,2048,d.yl,2048⟩ _ _ b
        norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,d.xh,0,2048⟩ _ _ c
        norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
      · apply hlast _ _ _ ⟨0,2048,2048-d.ah,2048⟩ _ _ e
        norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
        ring

def iInitial : IPolBox := ⟨0,1024,0,2048,0,2048⟩

theorem iMidQ (a b : Int) (h : (a+b) % 2=0) : iCoord ((a+b)/2) = (iCoord a+iCoord b)/2 := by
  have eq : 2*((a+b)/2) = a+b := by omega
  have cast : (2:ℚ)*(((a+b)/2 : Int):ℚ) = (a:ℚ)+(b:ℚ) := by exact_mod_cast eq
  unfold iCoord
  linarith only [cast]

def polDataRead (k : Nat) (j : Nat) : Int := Int.ofNat ((k >>> (12*j)) &&& 4095)

def polDataBox (k : Nat) : IPolBox :=
  ⟨polDataRead k 0,polDataRead k 1,polDataRead k 2,polDataRead k 3,polDataRead k 4,polDataRead k 5⟩

def iSideTip (d : IPolBox) : Bool :=
  let R : IPt := (d.ah,2048-d.al)
  let Q : IPt := (d.xh,d.yh)
  let P : IPt := (d.xl,d.yl)
  decide (512 ≤ d.al ∧ d.ah ≤ 1024 ∧ 512 ≤ d.yl ∧ d.yh ≤ 1280 ∧ d.ah ≤ d.xl ∧ d.yh ≤ 2048-d.ah) &&
  iLast true R Q ⟨0,d.ah,0,2048⟩ && iLast true R Q ⟨d.xl,2048,0,2048⟩ && iLast true R Q ⟨0,2048,0,2048-d.al⟩ &&
  iLast false R P ⟨0,d.ah,0,2048⟩ && iLast false R P ⟨d.xl,2048,0,2048⟩ && iLast false R P ⟨0,2048,2048-d.ah,2048⟩

theorem iSideTipQ (d : IPolBox) (h : iSideTip d=true) : sideTip d.toQ=true := by
  let r : IPt := (d.ah,2048-d.al)
  let q : IPt := (d.xh,d.yh)
  let p : IPt := (d.xl,d.yl)
  have rr : (d.toQ.ah,1-d.toQ.al) = iPt r := Prod.ext rfl (iCoordRef d.al)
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
    rw [iCoordRef]
    have t₀ : 1/4 = iCoord 512 := by norm_num [iCoord]
    have t₁ : 1/2 = iCoord 1024 := by norm_num [iCoord]
    have t₂ : 5/8 = iCoord 1280 := by norm_num [iCoord]
    simp only [t₀,t₁,t₂,iCoordLe]
    exact ⟨a,b,c,e,f,g⟩
  · apply hlast _ _ _ ⟨0,d.ah,0,2048⟩ _ _ h₁
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨d.xl,2048,0,2048⟩ _ _ h₂
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨0,2048,0,2048-d.al⟩ _ _ h₃
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
    ring
  · apply hlast _ _ _ ⟨0,d.ah,0,2048⟩ _ _ h₄
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨d.xl,2048,0,2048⟩ _ _ h₅
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
  · apply hlast _ _ _ ⟨0,2048,2048-d.ah,2048⟩ _ _ h₆
    norm_num [ICellBox.toQ,IPolBox.toQ,iCoord]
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

theorem checkedPlan : ∃ plan : PolAxisPlan, fAxisRun plan iInitial=true := fd496


end

namespace Geom

open Grid

def lower {n} (d : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → y∈d → x∈d

def upper {n} (u : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → x∈u → y∈u

def obs {n} (q : Cell n) (L : Bool → Cell n) (I : Finset (Cell n)) :=
  (decide (q∈I),decide (L (decide (q∈I)) ∈ I))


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


end Geom

namespace Geom

open Grid

theorem coordsUnit {n} (p : Cell n) : polUnit (coords p) :=
  ⟨(unitPosBounds p.1).1,(unitPosBounds p.1).2,(unitPosBounds p.2).1,(unitPosBounds p.2).2⟩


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

section

namespace MeshFrequency

noncomputable def line (S Y : ℝ) : ℝ :=
  S*anaF anaHeight+(-7/6+anaHeight/24)*(Y-anaHeight*S)


end MeshFrequency


end


end PEqualNP.Outside.L_lib_2574.Geometry

namespace PEqualNP.Outside.L_lib_2574

def modulus : ℤ := 16002048

theorem preserving_unit : ∃ u v : ℤ, 1 < u ∧ 0 < v ∧ u^2 - 5209*v^2 = 1 ∧
    modulus ∣ u-1 ∧ modulus ∣ v := by
  let D : ℤ := 5209 * modulus^2
  have hn : ¬ IsSquare D := by
    rintro ⟨k,hk⟩
    have h := congrArg (Int.cast : ℤ → ZMod 11) hk
    change ((5209 * 16002048^2 : ℤ) : ZMod 11) = ((k*k : ℤ) : ZMod 11) at h
    push_cast at h
    exact (show ∀ x : ZMod 11, 5209 * 16002048^2 ≠ x*x by decide) _ h
  obtain ⟨q,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show 0 < D by norm_num [D,modulus]) hn
  let u := 1+2*D*q.y^2
  let v := 2*modulus*q.x*q.y
  have hp := q.prop
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · apply lt_add_of_pos_right
    exact mul_pos (show 0 < 2*D by norm_num [D,modulus]) (sq_pos_of_pos hy)
  · dsimp [v,modulus]; positivity
  · dsimp [u,v,D] at *
    linear_combination -(4*5209*modulus^2*q.y^2)*hp
  · refine ⟨2*5209*modulus*q.y^2,?_⟩
    dsimp [u,D]; ring
  · exact ⟨2*q.x*q.y,by dsimp [v]; ring⟩

def orbit (u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (14522732,201220)
  | n+1 => let (z,w) := orbit u v n
           (u*z+5209*v*w,v*z+u*w)

theorem orbit_facts {u v : ℤ} (hu : 1 < u) (hv : 0 < v) (hp : u^2-5209*v^2=1)
    (uc : modulus ∣ u-1) (vc : modulus ∣ v) (n : ℕ) :
    let z := (orbit u v n).1
    let w := (orbit u v n).2
    14522732 + (n : ℤ) ≤ z ∧ 0 < w ∧ z^2-5209*w^2 = -331776 ∧
      modulus ∣ z-14522732 ∧ modulus ∣ w-201220 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
    simp only [orbit] at ⊢
    generalize he : orbit u v n = pair at ih ⊢
    obtain ⟨z,w⟩ := pair
    dsimp only at ih ⊢
    obtain ⟨hz,hw,norm,zc,wc⟩ := ih
    rcases uc with ⟨a,ha⟩
    rcases vc with ⟨c,hc⟩
    rcases zc with ⟨i,hi⟩
    rcases wc with ⟨j,hj⟩
    have um : u = 1+modulus*a := by linarith
    change 14522732 + ((n+1:ℕ):ℤ) ≤ u*z+5209*v*w ∧ 0 < v*z+u*w ∧
      (u*z+5209*v*w)^2-5209*(v*z+u*w)^2 = -331776 ∧
      modulus ∣ u*z+5209*v*w-14522732 ∧ modulus ∣ v*z+u*w-201220
    have zp : 0 < z := by omega
    have up : 0 < u := by omega
    refine ⟨?_,by positivity,?_,?_,?_⟩
    · push_cast
      nlinarith [mul_nonneg (show 0 ≤ u-1 by omega) zp.le, mul_pos hv hw]
    · calc
        _ = (u^2-5209*v^2)*(z^2-5209*w^2) := by ring
        _ = _ := by rw [hp,norm]; norm_num
    · exact ⟨i+a*z+5209*c*w,by rw [um,hc]; linear_combination hi⟩
    · exact ⟨j+c*z+a*w,by rw [um,hc]; linear_combination hj⟩

theorem decode {z w : ℤ} (hz : modulus ∣ z-14522732) (hw : modulus ∣ w-201220) :
    ∃ s a x y : ℤ, Even s ∧ Even a ∧ Even x ∧ Even y ∧
      z = 5209*s+40 ∧ w = 75*s-4*y ∧ 384*x+148*y-304*s=40 ∧ 8*a-4*s+y=2 := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨j,hj⟩ := hw
  dsimp [modulus] at hi hj
  refine ⟨2788+3072*i,1148-5664*i+500064*j,1448-19768*i+1541864*j,
          1970+57600*i-4000512*j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨1394+1536*i,by ring⟩
  · exact ⟨574-2832*i+250032*j,by ring⟩
  · exact ⟨724-9884*i+770932*j,by ring⟩
  · exact ⟨985+28800*i-2000256*j,by ring⟩
  all_goals omega

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem sharp_corner (s a x y z w r : ℝ) (hs : 2788 ≤ s) (hw : 0 < w)
    (hz : z = 5209*s+40) (wy : w = 75*s-4*y)
    (bx : 384*x+148*y-304*s=40) (da : 8*a-4*s+y=2)
    (norm : z^2-5209*w^2 = -331776) (root : r^2=5209) (rp : 0 < r) :
    0 < a ∧ a < x ∧ x < (s+x)/2 ∧ (s+x)/2 < s ∧ x < (s+a)/2 ∧ (s+a)/2 < s ∧
    0 < y/2 ∧ y/2 < s-a ∧ 0 < s/2 ∧ s/2 < s-a ∧ s-a < y ∧ y < s ∧
    (5209*r-375203)/1536*s^2-1/16 ≤ x*y+(s-x)*s/4 ∧
    x*y+(s-x)*s/4 = a*(s-a)+(s-x)*(s-y)+(s-a)*y/4 := by
  have rlo : 7217/100 < r := by nlinarith only [root,rp]
  have rhi : r < 7218/100 := by nlinarith only [root,rp]
  let T := z-r*w
  let H := z+r*w
  have fact : T*H = -331776 := by
    dsimp [T,H]
    linear_combination norm-w^2*root
  have big : 331776 ≤ H := by dsimp [H]; nlinarith only [hz,hs,mul_pos rp hw]
  have hH : 0 < H := by linarith
  have tneg : T ≤ 0 := by
    by_contra! h
    linarith only [mul_pos h hH,fact]
  have tlo : -1 ≤ T := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right h hH, big, fact]
  have wlo : 72.12*s < w := by
    dsimp [T] at tneg
    linarith only [mul_le_mul_of_nonneg_right rhi.le hw.le,tneg,hz,hs]
  have whi : w < 72.24*s := by
    dsimp [T] at tlo
    linarith only [mul_le_mul_of_nonneg_right rlo.le hw.le,tlo,hz,hs]
  let p := x*y+(s-x)*s/4
  let m := a*(s-a)+(s-x)*(s-y)+(s-a)*y/4
  have equal : p = m := by
    have identity : z^2 - 5209*w^2 = (384*x+148*y-304*s)^2 +
        16*5209*(64*(p-m)-(8*a-4*s+y)^2) := by
      rw [hz,wy,← bx]
      dsimp [p,m]; ring
    rw [bx,da,norm] at identity
    linarith
  have score : (5209*r-375203)/1536*s^2-1/16 ≤ p := by
    have raw : 3072*r*((5209*r-375203)/1536*s^2-p) =
        T*(T-4*(384*x+148*y-304*s))+3*(384*x+148*y-304*s)^2+
        16*r*(74-r)*(8*a-4*s+y)^2-1024*r*(74-r)*(p-m) := by
      dsimp [T,p,m]
      rw [hz,wy]
      have hb : (40:ℝ)=384*x+148*y-304*s := bx.symm
      rw [hb]
      ring_nf
      simp only [root]
      ring
    rw [bx,da,← equal,sub_self,mul_zero,sub_zero] at raw
    have corr : T*(T-160) ≤ 161 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tlo) tneg,tlo]
    by_contra! fail
    have lower := mul_lt_mul_of_pos_left (show (1/16:ℝ)<(5209*r-375203)/1536*s^2-p by linarith only [fail]) (show 0<3072*r by positivity)
    nlinarith only [lower,raw,corr,root,rhi]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,score,equal⟩ <;>
    linarith only [wlo,whi,wy,bx,da,hs]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574.Leaf

def fixedRecover {X A : Type*} [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (base full : X → A) (site : List Bool → X) (t z q : Nat) : Prop :=
  ∃ (bank : (Fin 3 → Bool) → List X),
    (∀ y : Fin 3 → Bool, (List.ofFn (query site y)).Nodup) ∧
    (∀ I, ideal I → ∀ y, sameTrace (yesSites site y) (noSites site y) I → 3+(bank y).length ≤ q) ∧
    ∀ I J, ideal I → ideal J → ∀ y, sameTrace (yesSites site y) (noSites site y) I →
      sameTrace (yesSites site y) (noSites site y) J → ∀ ans,
      terminalLegal t z (penalty bot top I) (bank y) (encode base full I) ans →
      terminalLegal t z (penalty bot top J) (bank y) (encode base full J) ans → I=J


open scoped Classical in
noncomputable def tip {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X]
    (site : List Bool → X) (y : Fin 3 → Bool) : Nat :=
  if uncertain site y = ∅ ∨ ((yesSites site y).Nonempty ∧ (noSites site y).Nonempty)
  then 0 else 1





private theorem fixedAdaptive {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (site : List Bool → X)
    (nd : ∀ y, (List.ofFn (query site y)).Nodup)
    (cost : ∀ y, compatible site y →
      3+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q) :
    fixedRecover bot top base full site t z q := by
  classical
  let r := 2*t+z-3
  let plain (y : Fin 3 → Bool) := (uncertain site y).toList.flatMap (fun x => List.replicate r x)
  let extraRead (y : Fin 3 → Bool) := extra bot top (yesSites site y)
  let bank (y : Fin 3 → Bool) := if tip site y = 0 then plain y else extraRead y :: plain y
  refine ⟨bank,nd,?_,?_⟩
  · intro I ii y tr
    have fi := (fits_iff _ _ _).mpr ⟨ii,tr⟩
    have price := cost y (fi.2.1.trans fi.2.2)
    have plen : (plain y).length = r*(uncertain site y).card := by
      simp [plain,List.length_flatMap,Nat.mul_comm]
    change 3 + (bank y).length ≤ q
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
      exact terminalUpper base full sep bot top least greatest t z ht _ _ (readSites site y)
        I J fi fj diff ans lp lq


private theorem fixedLower {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (t z q : Nat) (ht : 2 ≤ t) (site : List Bool → X) (ok : fixedRecover bot top base full site t z q) :
    (∀ y, (List.ofFn (query site y)).Nodup) ∧
    ∀ y, compatible site y →
      3+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q := by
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
    change 3+r*free.card+tip site y ≤ q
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
    change 3+r*free.card+tip site y ≤ q
    omega


theorem fixedExact {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) (site : List Bool → X) :
    fixedRecover bot top base full site t z q ↔
      (∀ y, (List.ofFn (query site y)).Nodup) ∧ ∀ y, compatible site y →
        3+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q :=
  ⟨fixedLower bot top least greatest base full t z q ht site,fun ⟨nd,bd⟩ =>
    fixedAdaptive bot top least greatest base full sep t z q ht site nd bd⟩

theorem adaptiveExact {X A : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] [DecidableEq A]
    (bot top : X) (least : ∀ x, bot ≤ x) (greatest : ∀ x, x ≤ top) (base full : X → A)
    (sep : ∀ x, base x ≠ full x) (t z q : Nat) (ht : 2 ≤ t) :
    recover bot top base full t z q ↔ ∃ site : List Bool → X,
      (∀ y, (List.ofFn (query site y)).Nodup) ∧ ∀ y, compatible site y →
        3+(2*t+z-3)*(uncertain site y).card+tip site y ≤ q := by
  change (∃ site, fixedRecover bot top base full site t z q) ↔ _
  exact exists_congr (fun site => fixedExact bot top least greatest base full sep t z q ht site)

end PEqualNP.Outside.L_lib_2574.Leaf

namespace PEqualNP.Outside.L_lib_2574

def mirrorTree {n : ℕ} (f : AnaGrid n → AnaGrid n) (site : List Bool → AnaGrid n)
    (xs : List Bool) := f (site (xs.map Bool.not))

theorem no_cross {X : Type*} [Fintype X] [PartialOrder X] [DecidableEq X] (yes no : Finset X) :
    Leaf.lower yes ⊆ Leaf.upper no ↔ ∀ p ∈ yes, ∀ q ∈ no, ¬ q ≤ p := by
  classical
  constructor
  · intro inc p hp q hq le
    have mem : p ∈ Leaf.lower yes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p,hp,le_rfl⟩
    exact (Finset.mem_filter.mp (inc mem)).2 ⟨q,hq,le⟩
  · intro bound a ha
    obtain ⟨p,hp,cmp⟩ := (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rintro ⟨q,hq,qa⟩
    exact bound p hp q hq (qa.trans cmp)

theorem mirror_values {n : ℕ} (f : AnaGrid n → AnaGrid n) (inv : Function.Involutive f)
    (rev : ∀ a b, f a ≤ f b ↔ b ≤ a) (site : List Bool → AnaGrid n) (y : Fin 3 → Bool) :
    let t := mirrorTree f site
    let y' := fun i => !(y i)
    (Leaf.compatible t y ↔ Leaf.compatible site y') ∧
    (Leaf.uncertain t y).card=(Leaf.uncertain site y').card ∧ Leaf.tip t y=Leaf.tip site y' := by
  classical
  intro t y'
  have read (i : Fin 3) : Leaf.query t y i = f (Leaf.query site y' i) := by
    simp only [Leaf.query,t,mirrorTree,List.map_take,List.map_ofFn,y',Function.comp_def]
  have yy : Leaf.yesSites t y = (Leaf.noSites site y').image f := by
    ext x
    simp [Leaf.yesSites,Leaf.noSites,Finset.mem_image,read,y']
  have nn : Leaf.noSites t y = (Leaf.yesSites site y').image f := by
    ext x
    simp [Leaf.yesSites,Leaf.noSites,Finset.mem_image,read,y']
  have comp : Leaf.compatible t y ↔ Leaf.compatible site y' := by
    unfold Leaf.compatible
    rw [yy,nn,no_cross,no_cross]
    constructor
    · intro h a ha b hb le
      exact h (f b) (Finset.mem_image_of_mem _ hb) (f a) (Finset.mem_image_of_mem _ ha) ((rev a b).2 le)
    · intro h a ha b hb le
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
      exact h w hw v hv ((rev w v).1 le)
  have exchange : ∀ a, a ∈ Leaf.uncertain t y ↔ f a ∈ Leaf.uncertain site y' := by
    intro a
    change a ∈ anaFree (Leaf.yesSites t y) (Leaf.noSites t y) ↔
      f a ∈ anaFree (Leaf.yesSites site y') (Leaf.noSites site y')
    rw [yy,nn,anaFreeMem,anaFreeMem]
    simp only [Finset.forall_mem_image]
    have rev1 (b) : a ≤ f b ↔ b ≤ f a := by simpa only [inv a] using rev (f a) b
    have rev2 (b) : f b ≤ a ↔ f a ≤ b := by simpa only [inv a] using rev b (f a)
    simp only [rev1,rev2,and_comm]
  have eq : Leaf.uncertain t y = (Leaf.uncertain site y').image f := by
    ext a
    rw [exchange]
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨f a,ha,inv a⟩
    · rintro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      simpa only [inv b] using hb
  refine ⟨comp,?_,?_⟩
  · rw [eq,Finset.card_image_of_injective _ inv.injective]
  · unfold Leaf.tip
    rw [yy,nn,eq]
    simp only [Finset.image_eq_empty,Finset.image_nonempty,and_comm]

def priced {n : ℕ} (site : List Bool → AnaGrid n) (r K : ℕ) :=
    ∀ y, Leaf.compatible site y → 3+r*(Leaf.uncertain site y).card+Leaf.tip site y ≤ K

theorem mirror_price {n r K : ℕ} (f : AnaGrid n → AnaGrid n) (inv : Function.Involutive f)
    (rev : ∀ a b, f a ≤ f b ↔ b ≤ a) {site : List Bool → AnaGrid n} (h : priced site r K) :
    priced (mirrorTree f site) r K := by
  intro y compat
  obtain ⟨ok,count,tip⟩ := mirror_values f inv rev site y
  rw [count,tip]
  exact h _ (ok.mp compat)

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

open PEqualNP.Outside.L_lib_2574.Geometry.Grid (Cell down up memDown memUp)
open PEqualNP.Outside.L_lib_2574.Geometry.Geom (obs lower upper score lastScore marked score_mono)

def positiveBits (b c : Bool) : Fin 3 → Bool := ![true,b,c]

theorem after_pin {X : Type*} [DecidableEq X] (site : List Bool → X) (I : Finset X)
    (ip : site [] ∈ I) (b c : Bool) (bval : decide (site [true] ∈ I) = b)
    (cval : decide (site [true,b] ∈ I) = c) :
    let y := positiveBits b c
    Leaf.sameTrace (Leaf.yesSites site y) (Leaf.noSites site y) I := by
  apply (Leaf.siteTrace ..).mpr
  intro i
  fin_cases i
  · change true = decide (site [] ∈ I)
    simp [ip]
  · exact bval.symm
  · exact cval.symm

theorem pinned_lower {n B : ℕ} (site : List Bool → Cell n) (pin : Cell n)
    (below : site [] ≤ pin) (budget : ∀ y, Leaf.compatible site y →
      B + (Leaf.uncertain site y).card ≤ n*n) :
    let q := site [true]
    let S := site [true,true]
    ∃ T : Cell n, B ≤ score (down pin ∪ down q) ∅ S ∧ B ≤ score (down pin) (up q) T := by
  classical
  intro q S
  let L (b : Bool) := site [true,b]
  have intervals (D U : Finset (Cell n)) (hd : lower D) (hu : upper U) (dis : Disjoint D U)
      (hp : pin∈D) (same : obs q L D = obs q L Uᶜ) : B ≤ D.card+U.card := by
    let b := decide (q ∈ D)
    let c := decide (L b ∈ D)
    let y := positiveBits b c
    have dsub : D ⊆ Uᶜ := fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis h)
    have td : Leaf.sameTrace (Leaf.yesSites site y) (Leaf.noSites site y) D := by
      apply after_pin site D (hd below hp) b c rfl rfl
    have bval : decide (q∈Uᶜ) = b := (congrArg Prod.fst same).symm
    have cval : decide (L b∈Uᶜ) = c := by
      have h := congrArg Prod.snd same
      change decide (L b∈D)=decide (L (decide (q∈Uᶜ))∈Uᶜ) at h
      simpa only [bval] using h.symm
    have tu : Leaf.sameTrace (Leaf.yesSites site y) (Leaf.noSites site y) Uᶜ :=
      after_pin site Uᶜ (dsub (hd below hp)) b c bval cval
    have cl : Leaf.ideal Uᶜ := by
      intro x t le mem
      exact Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp mem (hu le h))
    have fd := (Leaf.fits_iff _ _ _).mpr ⟨hd,td⟩
    have fu := (Leaf.fits_iff _ _ _).mpr ⟨cl,tu⟩
    have cap := budget y (fd.2.1.trans fd.2.2)
    have inc : Uᶜ \ D ⊆ Leaf.uncertain site y := by
      intro u h
      obtain ⟨upper,miss⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨fu.2.2 upper,fun k => miss (fd.2.1 k)⟩
    have le := Finset.card_le_card inc
    rw [Finset.card_sdiff_of_subset dsub,Finset.card_compl] at le
    simp only [Fintype.card_prod,Fintype.card_fin] at le
    omega
  let D := down pin
  have pd : pin∈D := memDown.mpr le_rfl
  have hd : lower D := fun _ _ xy m => memDown.mpr (xy.trans (memDown.mp m))
  have noUp : upper (up q) := fun _ _ xy m => memUp.mpr ((memUp.mp m).trans xy)
  have yy := lastScore pin q L intervals (D∪down q) ∅
    (PEqualNP.Outside.L_lib_2574.Geometry.Geom.lowerAdd hd q) (by simp [upper])
    (by simp) (Finset.mem_union_left _ pd) true (Finset.mem_union_right _ (memDown.mpr le_rfl))
  by_cases fq : q∈D
  · refine ⟨L true,yy,?_⟩
    have eq : D ∪ down q = D := Finset.union_eq_left.mpr (fun _ m => hd (memDown.mp m) fq)
    rw [eq] at yy
    exact yy.trans (score_mono Finset.Subset.rfl (Finset.empty_subset _) _)
  · refine ⟨L false,yy,?_⟩
    have du : Disjoint D (up q) := Finset.disjoint_left.mpr (fun _ m e => fq (hd (memUp.mp e) m))
    exact lastScore pin q L intervals D (up q) hd noUp du pd false (memUp.mpr le_rfl)

theorem pinned_pure {n r K : ℕ} (site : List Bool → Cell n) (pin : Cell n)
    (below : site [] ≤ pin) (budget : ∀ y, Leaf.compatible site y →
      3+r*(Leaf.uncertain site y).card+Leaf.tip site y ≤ K) :
    let D := down pin ∪ down (site [true]) ∪ down (site [true,true])
    Dᶜ.Nonempty → 4+r*Dᶜ.card ≤ K := by
  classical
  intro D free
  let y := positiveBits true true
  have bits (i : Fin 3) : y i = true := by fin_cases i <;> rfl
  have no : Leaf.noSites site y=∅ := by simp [Leaf.noSites,bits]
  have root : site [] ∈ D :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (memDown.mpr below))
  have qin : site [true] ∈ D :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (memDown.mpr le_rfl))
  have sin : site [true,true] ∈ D := Finset.mem_union_right _ (memDown.mpr le_rfl)
  have td := after_pin site D root true true (by simpa using qin) (by simpa using sin)
  have low : Leaf.ideal D := by
    apply PEqualNP.Outside.L_lib_2574.Geometry.Geom.lowerAdd
    apply PEqualNP.Outside.L_lib_2574.Geometry.Geom.lowerAdd
    exact fun _ _ le h => memDown.mpr (le.trans (memDown.mp h))
  have fd := (Leaf.fits_iff _ _ _).mpr ⟨low,td⟩
  have full : Leaf.upper (Leaf.noSites site y)=Finset.univ := by rw [no]; simp [Leaf.upper]
  have inc : Dᶜ ⊆ Leaf.uncertain site y := by
    intro x h
    apply Finset.mem_sdiff.mpr
    exact ⟨full ▸ Finset.mem_univ _,fun k => Finset.mem_compl.mp h (fd.2.1 k)⟩
  have non := free.mono inc
  have surcharge : Leaf.tip site y=1 := by
    simp [Leaf.tip,non.ne_empty,no]
  have cost := budget y (fd.2.1.trans fd.2.2)
  rw [surcharge] at cost
  have le := Nat.mul_le_mul_left r (Finset.card_le_card inc)
  omega

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

def reverseAxes {n : ℕ} (x : AnaGrid n) : AnaGrid n := (x.1.rev,x.2.rev)

theorem reverseAxes_sq {n : ℕ} : Function.Involutive (@reverseAxes n) := by
  intro x; simp [reverseAxes]

theorem reverseAxes_le {n : ℕ} (a b : AnaGrid n) : reverseAxes a ≤ reverseAxes b ↔ b ≤ a := by
  simp [reverseAxes,Prod.le_def,Fin.rev_le_rev]

theorem canonical_pin {n r K : ℕ} {site : List Bool → AnaGrid n} (cost : priced site r K) :
    ∃ t : List Bool → AnaGrid n, ∃ a : Fin n,
      priced t r K ∧ 2*(a.val+1) ≤ n+1 ∧ t [] ≤ (a,a.rev) := by
  have light : ∃ s : List Bool → AnaGrid n, priced s r K ∧
      (s []).1.val+(s []).2.val+2 ≤ n+1 := by
    by_cases good : (site []).1.val+(site []).2.val+2 ≤ n+1
    · exact ⟨site,cost,good⟩
    · refine ⟨mirrorTree reverseAxes site,mirror_price _ reverseAxes_sq reverseAxes_le cost,?_⟩
      change n-((site []).1.val+1)+(n-((site []).2.val+1))+2 ≤ n+1
      have x := (site []).1.isLt
      have y := (site []).2.isLt
      omega
  obtain ⟨s,hc,hl⟩ := light
  have sorted : ∃ t : List Bool → AnaGrid n, priced t r K ∧
      (t []).1.val+(t []).2.val+2 ≤ n+1 ∧ (t []).1.val ≤ (t []).2.val := by
    by_cases le : (s []).1.val ≤ (s []).2.val
    · exact ⟨s,hc,hl,le⟩
    · let t := mirrorTree anaDual (mirrorTree reverseAxes s)
      have val : t [] = ((s []).2, (s []).1) := by simp [t,mirrorTree,anaDual,reverseAxes]
      have tc := mirror_price _ (@anaDualSq n) (@anaDualLe n)
        (mirror_price _ reverseAxes_sq reverseAxes_le hc)
      refine ⟨t,tc,?_,?_⟩ <;> rw [val] <;> dsimp only <;> omega
  obtain ⟨t,tc,tl,ts⟩ := sorted
  refine ⟨t,(t []).1,tc,by omega,le_rfl,?_⟩
  change (t []).2.val ≤ n-((t []).1.val+1)
  omega

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

open PEqualNP.Outside.L_lib_2574.Geometry.Grid (Cell down up)
open PEqualNP.Outside.L_lib_2574.Geometry.Geom (score)

theorem actual_readers {b t z : ℕ} (hb : 0<b) (ht : 2≤t) {L : ℝ}
    (g : Mesh.goodWidth (b+2) t z L) :
    let n := b+1
    let r := 2*t+z-3
    let need := Mesh.density*((b+2:ℕ):ℝ)^2-L
    let B := ⌈need-1/(r:ℝ)⌉₊
    ∃ a : Fin n, ∃ q s v : Cell n, 2*(a.val+1) ≤ n+1 ∧
      B ≤ score (down (a,a.rev) ∪ down q) ∅ s ∧ B ≤ score (down (a,a.rev)) (up q) v ∧
      let D := down (a,a.rev) ∪ down q ∪ down s
      Dᶜ.Nonempty → need ≤ (D.card:ℝ) := by
  classical
  intro n r need B
  let K := Mesh.budget (b+2) t z
  have nr : 0 < r := by dsimp [r]; omega
  have rp : 0 < (r:ℝ) := by exact_mod_cast nr
  have cap : (K:ℝ) ≤ 4+(r:ℝ)*((n:ℝ)^2-need) := by
    change (K:ℝ) ≤ 4+(r:ℝ)*((((b+2:ℕ):ℝ)-1)^2-Mesh.density*((b+2:ℕ):ℝ)^2+L) at g
    dsimp only [n,need]
    push_cast at g ⊢
    linarith only [g]
  have recovery := (Mesh.mesh_recover ..).mp ((Mesh.budgetSpec hb ht K).mpr le_rfl)
  obtain ⟨site,_,cost⟩ := (Leaf.adaptiveExact (Mesh.small b) (Mesh.large b) Mesh.smallest
    Mesh.largest Mesh.bAt Mesh.fAt Mesh.sepAt t z K ht).mp recovery
  obtain ⟨st,a,priced,half,below⟩ := canonical_pin (site:=site) (r:=r) (K:=K) cost
  have cut (y : Fin 3 → Bool) (comp : Leaf.compatible st y) :
      B+(Leaf.uncertain st y).card ≤ n*n := by
    let free := (Leaf.uncertain st y).card
    have small : free ≤ n*n := by simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Finset.card_le_univ (Leaf.uncertain st y))
    have cost : 3+r*free ≤ K := by have e := priced y comp; dsimp [free]; omega
    have money : 3+(r:ℝ)*(free:ℝ) ≤ K := by exact_mod_cast cost
    suffices B ≤ n*n-free by dsimp only [free] at *; omega
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub small,Nat.cast_mul]
    apply le_of_mul_le_mul_left _ rp
    have one : (r:ℝ)*(1/(r:ℝ))=1 := by field_simp
    nlinarith only [money,cap,one]
  obtain ⟨v,aa,bb⟩ := pinned_lower st (a,a.rev) below cut
  refine ⟨a,st [true],st [true,true],v,half,aa,bb,?_⟩
  intro D positive
  have c := pinned_pure st (a,a.rev) below priced positive
  change 4+r*Dᶜ.card ≤ K at c
  rw [Finset.card_compl] at c
  simp only [Fintype.card_prod,Fintype.card_fin] at c
  have dsmall : D.card ≤ n*n := by simpa only [Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ D
  have dcast : ((n*n-D.card:ℕ):ℝ)=(n:ℝ)^2-(D.card:ℝ) := by rw [Nat.cast_sub dsmall,Nat.cast_mul,pow_two]
  have money : 4+(r:ℝ)*((n*n-D.card:ℕ):ℝ) ≤ K := by exact_mod_cast c
  rw [dcast] at money
  apply le_of_mul_le_mul_left _ rp
  nlinarith only [money,cap]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

def weightedCounts {S : ℕ} (p : AnaLayout S) (E δ : ℝ) : Prop :=
  let need := anaC anaHeight*(S:ℝ)^2-E
  need ≤ (p.X:ℝ)*p.Y+((p.U:ℝ)-p.X)*p.V ∧
  need ≤ (p.X:ℝ)*p.Y+((S:ℝ)-p.U)*(S-p.V) ∧
  need-δ ≤ (p.A:ℝ)*(S-p.A)+((S:ℝ)-p.X)*(S-p.Y)+((S:ℝ)-p.A)*p.Y/4

private theorem weightedPositive {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) {E δ : ℝ} (hc : weightedCounts p E δ)
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : anaR hn p ∈ yes)
    (hq : anaQ hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then anaU hn p else anaM hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℝ) ≤ (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2+E+(if qbit then 0 else δ) := by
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
  dsimp only [weightedCounts] at hc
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
  cases qbit <;> cases zbit <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero]
  · simp only [Bool.false_eq_true,ite_false] at hq hz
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
  · simp only [ite_true] at hq hz
    have h := anaYYyes yes no (q:=q) (z:=u) hq hz
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(u.1.val-q.1.val)*(u.2.val+1):ℕ):ℝ)) ≤ (n:ℝ)^2 := by exact_mod_cast h
    simp only [av8,av9,av12,av13,Nat.cast_add,Nat.cast_mul] at hR
    nlinarith only [hR,hc.1]

private theorem weightedSiteFacts {n : ℕ} (hn : 0 < n) (p : AnaLayout (n+1)) :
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

theorem weightedSites {n : ℕ} (hn : 2 ≤ n) (p : AnaLayout (n+1)) {E δ : ℝ} (hc : weightedCounts p E δ) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℝ)
        ≤ (n:ℝ)^2-anaC anaHeight*((n:ℝ)+1)^2+E+(if y 0 then (if y 1 then 0 else δ) else (if !(y 1) then 0 else δ)) := by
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
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := weightedSiteFacts pos p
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
  have first : Leaf.query site y 0=r := by simp [Leaf.query,site,anaSite,r]
  have second : Leaf.query site y 1=(if y 0 then q else anaDual q) := by
    cases h : y 0 <;> simp [Leaf.query,site,anaSite,q,h]
  have third : Leaf.query site y 2=(if y 0 then (if y 1 then u else m)
      else anaDual (if !y 1 then u else m)) := by
    cases h : y 0 <;> cases k : y 1 <;> simp [Leaf.query,site,anaSite,u,m,h,k]
  have a0 := mem 0
  have a1 := mem 1
  have a2 := mem 2
  rw [first] at a0
  rw [second] at a1
  rw [third] at a2
  constructor
  · rw [reads,first,second,third]
    cases a : y 0 <;> cases b : y 1 <;>
      simp [rq,ru,qu,rm,qm,rdq,rdu,rdm,distinct.eq_iff]
  change ((anaFree yes no).card:ℝ) ≤ _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2 ⊢
    exact weightedPositive pos p hc yes no (y 1) (y 2) a0 a1 a2
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2 ⊢
    rw [← anaDualCard yes no]
    apply weightedPositive pos p hc (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem mixed_tip {n : ℕ} (site : List Bool → AnaGrid n) (y : Fin 3 → Bool)
    (mixed : y 0 ≠ y 1) : Leaf.tip site y=0 := by
  have yes (i : Fin 3) (hi : y i = true) : (Leaf.yesSites site y).Nonempty :=
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  have no (i : Fin 3) (hi : y i = false) : (Leaf.noSites site y).Nonempty :=
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  apply ite_eq_left
  right
  cases h : y 0 <;> cases k : y 1
  · exact (mixed (h.trans k.symm)).elim
  · exact ⟨yes 1 k,no 0 h⟩
  · exact ⟨yes 0 h,no 1 k⟩
  · exact (mixed (h.trans k.symm)).elim

theorem good_of_weighted {b t z : ℕ} (hb : 0<b) (ht : 2≤t) {L : ℝ}
    (p : AnaLayout (b+1+1)) (hc : weightedCounts p L (1/((2*t+z-3:ℕ):ℝ))) :
    Mesh.goodWidth (b+2) t z L := by
  let r := 2*t+z-3
  have nr : 0<r := by dsimp [r]; omega
  have rp : 0<(r:ℝ) := by exact_mod_cast nr
  obtain ⟨site,ok⟩ := weightedSites (n:=b+1) (by omega) p hc
  let W := (((b+2:ℕ):ℝ)-1)^2-Mesh.density*((b+2:ℕ):ℝ)^2+L
  let U := 4+(r:ℝ)*W
  let price (y : Fin 3 → Bool) := 3+r*(Leaf.uncertain site y).card+Leaf.tip site y
  have bound (y : Fin 3 → Bool) : (price y:ℝ) ≤ U := by
    have card := (ok y).2
    rw [Mesh.densityEq] at card
    have wr : W=((b:ℝ)+1)^2-Mesh.density*((b:ℝ)+1+1)^2+L := by
      dsimp only [W]; push_cast; ring
    have size : ((Leaf.uncertain site y).card:ℝ) ≤ W+
        (if y 0 then (if y 1 then 0 else 1/(r:ℝ)) else (if !(y 1) then 0 else 1/(r:ℝ))) := by
      rw [wr]
      simpa only [Leaf.uncertain,Nat.cast_add,Nat.cast_one] using card
    have tip : Leaf.tip site y ≤ 1 := by unfold Leaf.tip; split <;> decide
    have up : (Leaf.tip site y:ℝ) ≤ 1 := by exact_mod_cast tip
    dsimp only [price,U]
    push_cast
    have one : (r:ℝ)*(1/(r:ℝ))=1 := by field_simp
    cases a : y 0 <;> cases c : y 1 <;> simp only [a,c,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,add_zero] at size
    · linarith only [mul_le_mul_of_nonneg_left size rp.le,up]
    · have h := mixed_tip site y (by simp [a,c])
      rw [h]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left size rp.le,one]
    · have h := mixed_tip site y (by simp [a,c])
      rw [h]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left size rp.le,one]
    · linarith only [mul_le_mul_of_nonneg_left size rp.le,up]
  have U0 := (Nat.cast_nonneg (price (fun _ => false))).trans (bound _)
  have least : Mesh.budget (b+2) t z ≤ ⌊U⌋₊ := by
    apply (Mesh.budgetSpec hb ht _).mp
    apply (Mesh.mesh_recover ..).mpr
    apply (Leaf.adaptiveExact (Mesh.small b) (Mesh.large b) Mesh.smallest Mesh.largest
      Mesh.bAt Mesh.fAt Mesh.sepAt t z _ ht).mpr
    exact ⟨site,fun y => (ok y).1,fun y _ => (Nat.le_floor_iff U0).mpr (bound y)⟩
  exact ((Nat.cast_le (α:=ℝ)).mpr least).trans (Nat.floor_le U0)

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem even_layout {S : ℕ} {a x y z w : ℤ} (hs : 2788 ≤ S) (wp : 0 < w)
    (es : Even (S:ℤ)) (ea : Even a) (ex : Even x) (ey : Even y)
    (hz : z = 5209*(S:ℤ)+40) (hw : w = 75*(S:ℤ)-4*y)
    (hb : 384*x+148*y-304*(S:ℤ)=40) (hd : 8*a-4*(S:ℤ)+y=2)
    (hn : z^2-5209*w^2 = -331776) {L : ℝ} (hL : 1/16 ≤ L) :
    ∃ layout : AnaLayout S, AnaCounts layout L := by
  obtain ⟨s',hS'⟩ := es
  obtain ⟨a',ha'⟩ := ea
  obtain ⟨x',hx'⟩ := ex
  obtain ⟨y',hy'⟩ := ey
  have halfS : (s':ℝ) = (S:ℝ)/2 := by
    have e : (S:ℝ)=(s':ℝ)+s' := by exact_mod_cast hS'
    linarith
  have halfA : (a':ℝ) = (a:ℝ)/2 := by
    have e : (a:ℝ)=(a':ℝ)+a' := by exact_mod_cast ha'
    linarith
  have halfX : (x':ℝ) = (x:ℝ)/2 := by
    have e : (x:ℝ)=(x':ℝ)+x' := by exact_mod_cast hx'
    linarith
  have halfY : (y':ℝ) = (y:ℝ)/2 := by
    have e : (y:ℝ)=(y':ℝ)+y' := by exact_mod_cast hy'
    linarith
  have facts := sharp_corner (S:ℝ) a x y z w (Real.sqrt 5209)
    (by exact_mod_cast hs) (by exact_mod_cast wp) (by exact_mod_cast hz) (by exact_mod_cast hw)
    (by exact_mod_cast hb) (by exact_mod_cast hd) (by exact_mod_cast hn)
    (Real.sq_sqrt (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  obtain ⟨ao,ax,xu,us,xm,ms,lo,ls,vo,vs,sy,ys,score,balance⟩ := facts
  let layout : AnaLayout S := {
    A := a, X := x, Y := y, U := s'+x', V := s', M := s'+a', L := y'
    horiz := by exact_mod_cast (show 0 < (a:ℝ) ∧ (a:ℝ) < x ∧ (x:ℝ) < s'+x' ∧
      (s':ℝ)+x' < S ∧ (x:ℝ)<s'+a' ∧ (s':ℝ)+a'<S by
        refine ⟨ao,ax,?_,?_,?_,?_⟩ <;> linarith only [xu,us,xm,ms,halfS,halfX,halfA])
    vert := by exact_mod_cast (show 0 < (y':ℝ) ∧ (y':ℝ)<(S:ℝ)-a ∧ 0 < (s':ℝ) ∧
      (s':ℝ)<(S:ℝ)-a ∧ (S:ℝ)-a<y ∧ (y:ℝ)<S by
        refine ⟨?_,?_,?_,?_,sy,ys⟩ <;> linarith only [lo,ls,vo,vs,halfS,halfY])
    mixX := by omega
    mixY := by omega }
  refine ⟨layout,?_⟩
  dsimp only [AnaCounts,layout]
  push_cast
  rw [Mesh.densityEq]
  unfold Mesh.density
  rw [halfS,halfX]
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [score,balance,hL]

theorem good_orbit : ∃ u v : ℤ, 1<u ∧ 0<v ∧ u^2-5209*v^2=1 ∧
    ∀ n : ℕ, ∃ S : ℕ, 2788 ≤ S ∧ (orbit u v n).1=5209*(S:ℤ)+40 ∧
      ∀ t z : ℕ, 2 ≤ t → ∀ L : ℝ, 1/16 ≤ L → Mesh.goodWidth S t z L := by
  obtain ⟨u,v,hu,hv,hp,uc,vc⟩ := preserving_unit
  refine ⟨u,v,hu,hv,hp,?_⟩
  intro n
  generalize ho : orbit u v n = point
  obtain ⟨z,w⟩ := point
  have facts := orbit_facts hu hv hp uc vc n
  rw [ho] at facts
  obtain ⟨zlo,wp,hn,zc,wc⟩ := facts
  obtain ⟨s,a,x,y,es,ea,ex,ey,hz,hw,hb,hd⟩ := decode zc wc
  have hs : 2788 ≤ s := by omega
  let S := s.toNat
  have Sval : (S:ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hS : 2788 ≤ S := by omega
  refine ⟨S,hS,by simpa only [Sval] using hz,?_⟩
  intro t zt ht L hL
  have lay := even_layout hS wp (Sval ▸ es) ea ex ey (Sval ▸ hz) (Sval ▸ hw)
    (Sval ▸ hb) (Sval ▸ hd) hn hL
  obtain ⟨b,hbS⟩ : ∃ b, S = b+2 := ⟨S-2,by omega⟩
  rw [hbS] at lay ⊢
  obtain ⟨layout,hc⟩ := lay
  exact good_of_weighted (by omega) ht layout
    ⟨hc.1,hc.2.1,(sub_le_self _ (by positivity)).trans hc.2.2⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

open PEqualNP.Outside.L_lib_2574.Geometry

def oriented (a : ℚ) (q s t : PolPt) : Prop :=
  (a,1-a) ≤ q ∧ q.1 ≤ q.2 ∧ q.1 ≤ s.1 ∧ s.2 ≤ q.2 ∧ q.1 ≤ t.1 ∧ t.2 ≤ 1-a

def orientedBox (d : PolBox) : Prop :=
  ∀ {a : ℚ} {q s t : PolPt}, d.In a q → polUnit s → polUnit t →
    48714/100000 ≤ min (polYesYes (a,1-a) q s) (polYesNo (a,1-a) q t) → oriented a q s t

theorem orientedTip {d : PolBox} (mode : Nat) (u : d.Unit) (ok : polTip mode d = true) : orientedBox d := by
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
  let bound := oriented a q s t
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


theorem orientedSide {d : PolBox} (u : d.Unit) (ok : sideTip d = true) : orientedBox d := by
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
  let bound := oriented a q s t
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



theorem orientedRun (plan : PolAxisPlan) {d : IPolBox} (u : d.toQ.Unit)
    (ok : fAxisRun plan d = true) : orientedBox d.toQ := by
  induction plan generalizing d with
  | tip m =>
    by_cases h : m=3
    · exact orientedSide u (iSideTipQ d (by simpa only [fAxisRun,ite_eq_left h] using ok))
    · exact orientedTip m u (iTipQ m d (by simpa only [fAxisRun,ite_eq_right h] using ok))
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


theorem orientedPlan (plan : PolAxisPlan) (accepted : fAxisRun plan iInitial=true) : orientedBox polInitial := by
  have e : iInitial.toQ = polInitial := by norm_num [iInitial,IPolBox.toQ,polInitial,iCoord]
  have u : polInitial.Unit := by norm_num [polInitial,PolBox.Unit]
  rw [← e]
  intro a q s t mem us ut h
  exact orientedRun plan (e.symm ▸ u) accepted mem us ut h

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem root_orientation : orientedBox Geometry.polInitial := by
  obtain ⟨plan,h⟩ := Geometry.checkedPlan
  exact orientedPlan plan h

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open PEqualNP.Outside.L_lib_2574.Geometry
open PEqualNP.Outside.L_lib_2574.Geometry.Grid
open PEqualNP.Outside.L_lib_2574.Geometry.Geom (score coordsUnit)

theorem exact_yes_scores {p q s : PolPt} (pq : p ≤ q) (qx : q.1 ≤ s.1) (sy : s.2 ≤ q.2) :
    polTriple p q s = q.1*q.2+(s.1-q.1)*s.2 ∧
    polYesYes p q s = min (q.1*q.2+(s.1-q.1)*s.2) (q.1*q.2+(1-s.1)*(1-s.2)) := by
  have ax := pq.1.trans qx
  have tri : polTriple p q s = q.1*q.2+(s.1-q.1)*s.2 := by
    simp only [polTriple,polPair,polMeet,polRect,min_eq_left pq.1,min_eq_left pq.2,min_eq_left ax,
      min_eq_left qx,min_eq_right sy]
    ring
  refine ⟨tri,?_⟩
  rw [polYesYes,tri]
  congr 1
  simp only [polPair,polMeet,polRect,polRef,min_eq_left pq.1,min_eq_left pq.2]
  ring

theorem exact_no_scores {p q v : PolPt} (pq : p ≤ q) (qx : q.1 ≤ v.1) (vy : v.2 ≤ p.2) :
    polYesNo p q v =
      min (p.1*p.2+(1-q.1)*(1-q.2)+(v.1-p.1)*v.2)
          (p.1*p.2+(1-q.1)*(1-q.2)+(1-v.1)*(q.2-v.2)) := by
  have vx := pq.1.trans qx
  have yq := vy.trans pq.2
  have cx : 1-v.1 ≤ 1-q.1 := by linarith
  have cy : 1-q.2 ≤ 1-v.2 := by linarith
  unfold polYesNo
  congr 1
  · simp only [polPair,polRect,polMeet,polRef,min_eq_left vx,min_eq_right vy]
    ring
  · simp only [polPair,polRect,polMeet,polRef,min_eq_left cy,min_eq_right cx]
    ring

structure NormalizedFrame (B S A X Y U V M J D : ℚ) : Prop where
  yes : B/S^2 ≤ (X/S)*(Y/S)+(U/S-X/S)*(V/S)
  cross : B/S^2 ≤ (X/S)*(Y/S)+(1-U/S)*(1-V/S)
  noYes : B/S^2 ≤ (A/S)*(1-A/S)+(1-X/S)*(1-Y/S)+(M/S-A/S)*(J/S)
  noNo : B/S^2 ≤ (A/S)*(1-A/S)+(1-X/S)*(1-Y/S)+(1-M/S)*(Y/S-J/S)
  pure : D/S^2 = (X/S)*(Y/S)+(U/S-X/S)*(V/S)
  ordered : A/S ≤ X/S ∧ 1-A/S ≤ Y/S ∧ X/S ≤ Y/S ∧ X/S ≤ U/S ∧ V/S ≤ Y/S ∧ X/S ≤ M/S ∧ J/S ≤ 1-A/S

theorem normalized_readers (orient : orientedBox polInitial) {n B : ℕ} (a : Fin n) (q s v : Cell n)
    (half : 2*(a.val+1) ≤ n+1) (cut : 48714*(n+1)^2 ≤ 100000*B)
    (yes : B ≤ score (down (a,a.rev) ∪ down q) ∅ s) (no : B ≤ score (down (a,a.rev)) (up q) v) :
    NormalizedFrame B (n+1) (a.val+1) (q.1.val+1) (q.2.val+1) (s.1.val+1) (s.2.val+1)
      (v.1.val+1) (v.2.val+1) (down (a,a.rev) ∪ down q ∪ down s).card := by
  let p : Cell n := (a,a.rev)
  have cp : coords p = (unitPos a,1-unitPos a) := by unfold coords; rw [unitRev]
  have Ay : (score (down p ∪ down q) ∅ s : ℚ) = square n * polYesYes (coords p) (coords q) (coords s) := by
    simp only [score,Finset.card_empty,Nat.add_zero,Finset.empty_union,Nat.cast_min,Nat.cast_add,
      tripleD,pairD,rectU,←mul_add,minScale,polYesYes]
  have An : (score (down p) (up q) v : ℚ) = square n * polYesNo (coords p) (coords q) (coords v) := by
    simp only [score,Nat.cast_min,Nat.cast_add,pairD,pairU,rectD,rectU,←mul_add,minScale,polYesNo]
  have pos : (0:ℚ) < (n:ℚ)+1 := by positivity
  have sq := sq_pos_of_pos pos
  have get (h : ℚ) {K : ℕ} (val : (K:ℚ) = square n*h) (hk : B≤K) : (B:ℚ)/((n:ℚ)+1)^2 ≤ h := by
    apply (div_le_iff₀ sq).mpr
    unfold square at val
    rw [mul_comm,←val]; exact_mod_cast hk
  have y := get _ Ay yes
  have m := get _ An no
  rw [cp] at y m
  have threshold : (48714/100000:ℚ) ≤ (B:ℚ)/((n:ℚ)+1)^2 := by
    apply (le_div_iff₀ sq).mpr
    have e : (48714:ℚ)*((n:ℚ)+1)^2 ≤ 100000*(B:ℚ) := by exact_mod_cast cut
    linarith only [e]
  have ha : unitPos a ≤ 1/2 := by
    apply (div_le_iff₀ pos).mpr
    have e : (2:ℚ)*((a.val:ℚ)+1) ≤ (n:ℚ)+1 := by exact_mod_cast half
    linarith only [e]
  have qu := coordsUnit q
  obtain ⟨pq,xy,qx,sy,qv,vy⟩ := orient ⟨(unitPosBounds a).1,ha,qu.1,qu.2.1,qu.2.2.1,qu.2.2.2⟩
    (coordsUnit s) (coordsUnit v) (threshold.trans (le_min y m))
  obtain ⟨tri,fy⟩ := exact_yes_scores pq qx sy
  rw [fy,le_min_iff] at y
  rw [exact_no_scores pq qv vy,le_min_iff] at m
  have ar := tripleD p q s
  rw [cp,tri] at ar
  have pure : ((down p ∪ down q ∪ down s).card:ℚ)/((n:ℚ)+1)^2 = _ :=
    (div_eq_iff sq.ne').mpr ((ar.trans (mul_comm _ _)))
  exact ⟨y.1,y.2,m.1,m.2,pure,pq.1,pq.2,xy,qx,sy,qv,vy⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open PEqualNP.Outside.L_lib_2574.Geometry

structure ScaledFrame (B S A X Y U V M J D : ℝ) : Prop where
  yes : B ≤ X*Y+(U-X)*V
  cross : B ≤ X*Y+(S-U)*(S-V)
  noYes : B ≤ A*(S-A)+(S-X)*(S-Y)+(M-A)*J
  noNo : B ≤ A*(S-A)+(S-X)*(S-Y)+(S-M)*(Y-J)
  pure : D = X*Y+(U-X)*V
  ordered : A ≤ X ∧ S-A ≤ Y ∧ X ≤ Y ∧ X ≤ U ∧ V ≤ Y ∧ X ≤ M ∧ J ≤ S-A

set_option maxHeartbeats 500000 in
theorem NormalizedFrame.scaled {B S A X Y U V M J D : ℚ} (f : NormalizedFrame B S A X Y U V M J D)
    (sp : 0<S) : ScaledFrame B S A X Y U V M J D := by
  obtain ⟨h1,h2,h3,h4,h5,ha,hb,hc,hd,he,hf,hg⟩ := f
  have lift (l r : ℚ) (h : l ≤ r) : (l:ℝ) ≤ r := by exact_mod_cast h
  have sz := sp.ne'
  have subnorm (w : ℚ) : 1-w/S = (S-w)/S := by field_simp
  simp only [subnorm,←sub_div,div_mul_div_comm,←add_div,pow_two] at h1 h2 h3 h4 h5 hb hg
  have pos := mul_pos sp sp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (div_le_div_iff_of_pos_right pos).mp h1
  · exact_mod_cast (div_le_div_iff_of_pos_right pos).mp h2
  · exact_mod_cast (div_le_div_iff_of_pos_right pos).mp h3
  · exact_mod_cast (div_le_div_iff_of_pos_right pos).mp h4
  · exact_mod_cast (div_left_inj₀ pos.ne').mp h5
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp ha | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp hb | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp hc | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp hd | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp he | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp hf | exact_mod_cast (div_le_div_iff_of_pos_right sp).mp hg

structure FrameFit (S A X Y E : ℝ) : Prop where
  dy : (Y-locHeight*S)^2 ≤ E
  dx : |X-S*polSecond (Y/S)| ≤ 4*E/S
  da : (A-(S/2-Y/8))^2 ≤ 3*E
  p : X*Y+(S-X)*S/4 ≤ Mesh.density*S^2+4*E
  m : A*(S-A)+(S-X)*(S-Y)+(S-A)*Y/4 ≤ Mesh.density*S^2+4*E

set_option maxHeartbeats 800000 in
theorem frame_fit {B S A X Y U V M J D E : ℝ} (f : ScaledFrame B S A X Y U V M J D)
    (sp : 0 < S) (half : 2*A ≤ S) (y1 : Y ≤ S) (u1 : U ≤ S) (v0 : 0 ≤ V) (v1 : V ≤ S)
    (m1 : M ≤ S) (j0 : 0 ≤ J) (tiny : E/S^2 ≤ 1/1024) (near : Mesh.density*S^2-E ≤ B) :
    FrameFit S A X Y E := by
  obtain ⟨h1,h2,h3,h4,_,ax,ay,xy,xu,vy,xm,jb⟩ := f
  have D1 := polWindow (S-X) S (U-X) V (by linarith only [xu]) (by linarith only [u1]) v0 v1
  have D2 := polWindow (S-A) Y (M-A) J (by linarith only [ax,xm]) (by linarith only [m1]) j0 (jb.trans ay)
  rw [show S-X-(U-X)=S-U by ring] at D1
  rw [show S-A-(M-A)=S-M by ring] at D2
  have p : B ≤ X*Y+(S-X)*S/4 :=
    (le_min h1 h2).trans (by rw [min_add_add_left]; linarith only [D1])
  have m : B ≤ A*(S-A)+(S-X)*(S-Y)+(S-A)*Y/4 :=
    (le_min h3 h4).trans (by rw [min_add_add_left]; linarith only [D2])
  have s2 := sq_pos_of_pos sp
  have mid : 1/2 ≤ Y/S := (le_div_iff₀ sp).mpr (by linarith only [ay,half])
  have y1' := (div_le_one sp).mpr y1
  have y0 : 0 ≤ Y := by linarith only [half,ay,sp]
  have hle : locHeight ≤ 1 := anaHeightBounds.2.le
  have he : 2*locHeight^2-75*locHeight+52=0 := anaHeightEq
  have yy : B/S^2 ≤ (X/S)*(Y/S)+(1-X/S)/4 := by
    apply (div_le_iff₀ s2).mpr
    convert p using 1; field_simp
  have yn : B/S^2 ≤ (A/S)*(1-A/S)+(1-X/S)*(1-Y/S)+(1-A/S)*(Y/S)/4 := by
    apply (div_le_iff₀ s2).mpr
    convert m using 1; field_simp
  have st := locStability mid y1' hle he yy yn
  have nb : Mesh.density-E/S^2 ≤ B/S^2 := by
    apply (le_div_iff₀ s2).mpr
    rwa [sub_mul,div_mul_cancel₀ _ s2.ne']
  obtain ⟨dy,dx⟩ := locateGrid sp tiny mid nb yy yn st
  have ascale : (A/S-(1/2-Y/S/8))^2*S^2=(A-(S/2-Y/8))^2 := by field_simp
  have da0 : (A/S-(1/2-Y/S/8))^2 ≤ 3*(E/S^2) := by
    rw [peakDensity] at st
    change (5209*Real.sqrt 5209-375203)/1536-E/S^2 ≤ _ at nb
    linarith only [st,nb,sq_nonneg (Y/S-locHeight)]
  have da : (A-(S/2-Y/8))^2 ≤ 3*E := by
    rw [←ascale]
    apply (mul_le_mul_of_nonneg_right da0 s2.le).trans
    rw [mul_assoc,div_mul_cancel₀ _ s2.ne']
  have peak := polPointwise locHeight (Y/S) he hle y1'
  have peakS := mul_le_mul_of_nonneg_right peak s2.le
  change polCubic (Y/S)*S^2 ≤ polCubic locHeight*S^2 at peakS
  rw [peakDensity] at peakS
  change polCubic (Y/S)*S^2 ≤ Mesh.density*S^2 at peakS
  let diff := X-S*polSecond (Y/S)
  have err : |diff| * S ≤ 4*E := (le_div_iff₀ sp).mp dx
  have abs1 : |Y-S/4| ≤ S := abs_le.mpr ⟨by linarith only [y0,sp],by linarith only [y1,sp]⟩
  have abs2 : |S-Y| ≤ S := abs_le.mpr ⟨by linarith only [y1,sp],by linarith only [y0]⟩
  have f1 : X*Y+(S-X)*S/4=polCubic (Y/S)*S^2+diff*(Y-S/4) := by
    dsimp [diff,polCubic,polSecond]; field_simp; ring
  have f2 : A*(S-A)+(S-X)*(S-Y)+(S-A)*Y/4=polCubic (Y/S)*S^2-(A-(S/2-Y/8))^2-diff*(S-Y) := by
    dsimp [diff,polCubic,polSecond]; field_simp; ring
  have bound {c : ℝ} (hc : |c| ≤ S) : |diff*c| ≤ 4*E := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans err
  exact ⟨dy,dx,da,by rw [f1]; linarith only [peakS,(abs_le.mp (bound abs1)).2],
    by rw [f2]; linarith only [peakS,(abs_le.mp (bound abs2)).1,sq_nonneg (A-(S/2-Y/8))]⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem rectangle_offsets (W H i j E : ℝ) (wpos : 0 < W) (hpos : 0 < H)
    (ix : 0 ≤ i) (iw : i ≤ W) (jy : 0 ≤ j) (jh : j ≤ H)
    (good : W*H-4*E ≤ 4*min (i*j) ((W-i)*(H-j))) :
    let d := 2*i-W
    let e := 2*j-H
    H*d^2 ≤ W*(4*E) ∧ W*e^2 ≤ H*(4*E) ∧ |W*e+H*d| ≤ 8*E := by
  intro d e
  have first := good.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have second := good.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have bounds : -(4*E+d*e) ≤ W*e+H*d ∧ W*e+H*d ≤ 4*E+d*e := by
    dsimp only [d,e]; constructor <;> nlinarith only [first,second]
  have xd : -W ≤ d ∧ d ≤ W := by dsimp [d]; constructor <;> linarith
  have ye : -H ≤ e ∧ e ≤ H := by dsimp [e]; constructor <;> linarith
  have signed : ∀ A t c V : ℝ, -V ≤ t → t ≤ V → -c ≤ A → A ≤ c → t*A ≤ V*c := by
    intro A t c V h1 h2 h3 h4
    rcases le_or_gt 0 t with ht | ht
    · exact (mul_le_mul_of_nonneg_left h4 ht).trans
        (mul_le_mul_of_nonneg_right h2 (by linarith))
    · nlinarith only [mul_le_mul_of_nonpos_left h3 ht.le,
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ c by linarith)]
  have dx := signed _ _ _ _ xd.1 xd.2 bounds.1 bounds.2
  have dy := signed _ _ _ _ ye.1 ye.2 bounds.1 bounds.2
  have sx : H*d^2 ≤ W*(4*E) := by nlinarith only [dx]
  have sy : W*e^2 ≤ H*(4*E) := by nlinarith only [dy]
  have product : d*e ≤ 4*E := by
    apply le_of_mul_le_mul_left _ (mul_pos wpos hpos)
    nlinarith only [mul_le_mul_of_nonneg_left sx hpos.le,
      mul_le_mul_of_nonneg_left sy wpos.le,sq_nonneg (H*d-W*e)]
  exact ⟨sx,sy,abs_le.mpr ⟨by linarith only [bounds.1,product],by linarith only [bounds.2,product]⟩⟩

set_option maxHeartbeats 800000 in
theorem finite_slope_separation (α : ℝ) (irr : Irrational α) (B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d e : ℤ, |d| ≤ (B:ℤ) → |e| ≤ (B:ℤ) →
      |(d:ℝ)+α*e| < δ → d = 0 ∧ e = 0 := by
  classical
  let interval := Finset.Icc (-(B:ℤ)) (B:ℤ)
  let pairs := ((interval ×ˢ interval).erase ((0,0) : ℤ×ℤ))
  let gaps := insert (1:ℝ) (pairs.image (fun p => |(p.1:ℝ)+α*p.2|))
  have nonempty : gaps.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let δ := gaps.min' nonempty
  have positive : ∀ d e : ℤ, (d,e) ≠ (0,0) → 0 < |(d:ℝ)+α*e| := by
    intro d e ne
    apply abs_pos.mpr
    intro zero
    by_cases he : e = 0
    · subst e
      simp only [Int.cast_zero,mul_zero,add_zero,Int.cast_eq_zero] at zero
      exact ne (by simp [zero])
    · apply irr.ne_rational (-d) e
      apply (eq_div_iff (by exact_mod_cast he : (e:ℝ) ≠ 0)).mpr
      push_cast
      linarith
  have pos : 0 < δ := by
    have mem := Finset.min'_mem gaps nonempty
    rcases Finset.mem_insert.mp mem with one | item
    · change 0 < gaps.min' nonempty; rw [one]; norm_num
    · obtain ⟨⟨d,e⟩,ne,val⟩ := Finset.mem_image.mp item
      change 0 < gaps.min' nonempty
      rw [←val]
      exact positive d e (Finset.mem_erase.mp ne).1
  refine ⟨δ,pos,?_⟩
  intro d e hd he lt
  by_contra! fail
  have ne : (d,e) ≠ (0,0) := by rintro h; cases h; simp at fail
  have dp : d ∈ interval := Finset.mem_Icc.mpr (abs_le.mp hd)
  have ep : e ∈ interval := Finset.mem_Icc.mpr (abs_le.mp he)
  have pair : (d,e) ∈ pairs := Finset.mem_erase.mpr ⟨ne,Finset.mem_product.mpr ⟨dp,ep⟩⟩
  have mem : |(d:ℝ)+α*e| ∈ gaps :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ pair)
  exact (not_lt_of_ge (Finset.min'_le gaps _ mem)) lt

theorem midpoint_at_fixed_tolerance (α E C : ℝ) (irr : Irrational α)
    (e0 : 0 ≤ E) (c0 : 0 ≤ C) :
    ∃ N : ℕ, ∀ W H i j : ℤ, (N:ℤ) ≤ H → 0 < W → 0 < H →
      W ≤ 4*H → H ≤ 4*W → 0 ≤ i → i ≤ W → 0 ≤ j → j ≤ H →
      |(W:ℝ)-α*H| ≤ C →
      (W:ℝ)*H-4*E ≤ 4*min ((i:ℝ)*j) (((W:ℝ)-i)*(H-j)) →
      2*i = W ∧ 2*j = H := by
  obtain ⟨B,hB⟩ := exists_nat_gt (16*E+1)
  obtain ⟨δ,hδ,sep⟩ := finite_slope_separation α irr B
  obtain ⟨N,hN⟩ := exists_nat_gt ((8*E+C*B)/δ)
  refine ⟨N,?_⟩
  intro W H i j large hw hh wh hhW ix iw jy jh fit good
  let d := 2*i-W
  let e := 2*j-H
  have hwR : 0 < (W:ℝ) := by exact_mod_cast hw
  have hhR : 0 < (H:ℝ) := by exact_mod_cast hh
  obtain ⟨sx,sy,bound⟩ := rectangle_offsets W H i j E hwR hhR
    (by exact_mod_cast ix) (by exact_mod_cast iw) (by exact_mod_cast jy) (by exact_mod_cast jh) good
  have dx : (d:ℝ) = 2*(i:ℝ)-W := by dsimp [d]; push_cast; ring
  have ey : (e:ℝ) = 2*(j:ℝ)-H := by dsimp [e]; push_cast; ring
  rw [←dx] at sx bound
  rw [←ey] at sy bound
  have hwh : (W:ℝ) ≤ 4*H := by exact_mod_cast wh
  have hhw : (H:ℝ) ≤ 4*W := by exact_mod_cast hhW
  have d2 : (d:ℝ)^2 ≤ 16*E := by
    apply le_of_mul_le_mul_left _ hhR
    nlinarith only [sx,mul_le_mul_of_nonneg_right hwh e0]
  have e2 : (e:ℝ)^2 ≤ 16*E := by
    apply le_of_mul_le_mul_left _ hwR
    nlinarith only [sy,mul_le_mul_of_nonneg_right hhw e0]
  have get {x : ℝ} (h : x^2 ≤ 16*E) : |x| ≤ B :=
    abs_le.mpr ⟨by nlinarith only [h,hB,sq_nonneg (x+1/2)],
      by nlinarith only [h,hB,sq_nonneg (x-1/2)]⟩
  have eb := get e2
  have correction : |((W:ℝ)-α*H)*e| ≤ C*B := by
    rw [abs_mul]
    exact mul_le_mul fit eb (abs_nonneg _) c0
  have near : |(H:ℝ)*((d:ℝ)+α*e)| ≤ 8*E+C*B := by
    rw [show (H:ℝ)*((d:ℝ)+α*e)=((W:ℝ)*e+H*d)-((W:ℝ)-α*H)*e by ring]
    exact (abs_sub _ _).trans (add_le_add bound correction)
  rw [abs_mul,abs_of_pos hhR] at near
  have nH : (N:ℝ) ≤ H := by exact_mod_cast large
  have lt : |(d:ℝ)+α*e| < δ := by
    apply lt_of_mul_lt_mul_left _ hhR.le
    calc
      _ ≤ 8*E+C*B := near
      _ < (N:ℝ)*δ := (div_lt_iff₀ hδ).mp hN
      _ ≤ (H:ℝ)*δ := mul_le_mul_of_nonneg_right nH hδ.le
  obtain ⟨dz,ez⟩ := sep d e (by exact_mod_cast get d2) (by exact_mod_cast eb) lt
  exact ⟨sub_eq_zero.mp dz,sub_eq_zero.mp ez⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open PEqualNP.Outside.L_lib_2574.Geometry

noncomputable def yesSlope : ℝ := (20+37*locHeight)/96
noncomputable def noSlope : ℝ := (44-locHeight)/52

theorem slopes : Irrational yesSlope ∧ Irrational noSlope ∧
    (1/3 ≤ yesSlope ∧ yesSlope ≤ 1) ∧ (1/3 ≤ noSlope ∧ noSlope ≤ 1) ∧
    yesSlope = 1-polSecond locHeight ∧ (noSlope-1/8)*locHeight=1/2 := by
  have hi : Irrational (Real.sqrt (5209:ℝ)) := by
    simpa using (irrational_sqrt_natCast_iff (n:=5209)).mpr (by decide +kernel)
  have hh : Irrational locHeight := by
    simpa [locHeight] using (hi.ratCast_sub (q:=75)).div_ratCast (q:=4) (by norm_num)
  have yy : Irrational yesSlope := by
    simpa [yesSlope] using (((hh.ratCast_mul (q:=37) (by norm_num)).ratCast_add (q:=20)).div_ratCast (q:=96) (by norm_num))
  have nn : Irrational noSlope := by
    simpa [noSlope] using (hh.ratCast_sub (q:=44)).div_ratCast (q:=52) (by norm_num)
  have h1 : locHeight < 1 := anaHeightBounds.2
  have h0 : 1/2 ≤ locHeight := by
    have bound : Real.sqrt 5209 ≤ 73 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    unfold locHeight; linarith only [bound]
  have eh : 2*locHeight^2-75*locHeight+52=0 := anaHeightEq
  have e : polSecond locHeight = (76-37*locHeight)/96 := anaFHeight
  refine ⟨yy,nn,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · unfold yesSlope; linarith only [h0]
  · unfold yesSlope; linarith only [h1]
  · unfold noSlope; linarith only [h1]
  · unfold noSlope; linarith only [h0]
  · rw [e]; unfold yesSlope; ring
  · unfold noSlope; nlinarith only [eh]

theorem frame_slopes {S A X Y E : ℝ} (sp : 1 ≤ S) (ep : 1 ≤ E) (f : FrameFit S A X Y E) :
    |(S-X)-yesSlope*S| ≤ 10*(E+1) ∧ |(S-A)-noSlope*Y| ≤ 10*(E+1) := by
  obtain ⟨_,_,_,nb,ys,ns⟩ := slopes
  have h1 : locHeight ≤ 1 := anaHeightBounds.2.le
  have h0 : 0 ≤ locHeight := anaHeightBounds.1.le
  let dy := Y-locHeight*S
  let da := A-(S/2-Y/8)
  let k := -7/6+locHeight/24
  have db : |dy| ≤ E+1 := abs_le.mpr ⟨by nlinarith only [f.dy,sq_nonneg (dy+1/2)],
    by nlinarith only [f.dy,sq_nonneg (dy-1/2)]⟩
  have da2 : da^2 ≤ 3*E := f.da
  have ab : |da| ≤ 3*E+1 := abs_le.mpr ⟨by nlinarith only [da2,sq_nonneg (da+1/2)],
    by nlinarith only [da2,sq_nonneg (da-1/2)]⟩
  have kb : |k| ≤ 2 := abs_le.mpr ⟨by dsimp [k]; linarith only [h0],by dsimp [k];linarith only [h1]⟩
  have tb : |X-(S*polSecond locHeight+k*dy)| ≤ 5*E := (locateTangent (by linarith) f.dy f.dx).trans
    (div_le_self (by linarith) sp)
  have nc : |noSlope-1/8| ≤ 1 := abs_le.mpr ⟨by linarith only [nb.1],by linarith only [nb.2]⟩
  have bound (c : ℝ) {K : ℝ} (ck : |c| ≤ K) : |c*dy| ≤ K*(E+1) := by
    rw [abs_mul]; exact mul_le_mul ck db (abs_nonneg _) ((abs_nonneg _).trans ck)
  constructor
  · rw [ys,show S-X-(1-polSecond locHeight)*S= -(X-(S*polSecond locHeight+k*dy))-k*dy by ring]
    apply (abs_sub _ _).trans
    rw [abs_neg]; linarith only [tb,bound k kb,ep]
  · rw [show S-A-noSlope*Y = -da-(noSlope-1/8)*dy by
          dsimp only [da,dy]; linear_combination -S*ns]
    apply (abs_sub _ _).trans
    rw [abs_neg]; linarith only [ab,bound (noSlope-1/8) nc,ep]

theorem force_midpoints (E : ℝ) (e1 : 1≤E) : ∃ N : ℕ, ∀ S A X Y U V M J : ℤ, ∀ B D : ℝ,
    (N:ℤ) ≤ S → S ≤ 2*Y → U ≤ S → 0 ≤ V → V ≤ S → M ≤ S → 0 ≤ J →
    ScaledFrame B S A X Y U V M J D → FrameFit S A X Y E → Mesh.density*(S:ℝ)^2-E ≤ B →
    2*U=S+X ∧ 2*V=S ∧ 2*M=S+A ∧ 2*J=Y := by
  let C := 10*(E+1)
  have cp : 0 ≤ C := by dsimp [C]; linarith only [e1]
  obtain ⟨yi,ni,ybound,nbound,_,_⟩ := slopes
  obtain ⟨ky,fy⟩ := midpoint_at_fixed_tolerance yesSlope (5*E) C yi (by linarith) cp
  obtain ⟨kn,fn⟩ := midpoint_at_fixed_tolerance noSlope (5*E) C ni (by linarith) cp
  obtain ⟨k,hk⟩ := exists_nat_gt (24*C+2)
  refine ⟨2*(ky+kn+k+1),?_⟩
  intro S A X Y U V M J B D large ylarge u1 v0 v1 m1 j0 f fit near
  have sk : 2*(k:ℤ) ≤ S := by omega
  have skR : 2*(k:ℝ) ≤ S := by exact_mod_cast sk
  have yk : (k:ℤ) ≤ Y := by omega
  have ykR : (k:ℝ) ≤ Y := by exact_mod_cast yk
  have sl := frame_slopes (by linarith only [skR,hk,cp]) e1 fit
  have rel (W H : ℤ) (c : ℝ) (b : 1/3 ≤ c ∧ c ≤ 1) (h : (k:ℤ) ≤ H) (r : |(W:ℝ)-c*H| ≤ C) :
      0 < W ∧ 0 < H ∧ W ≤ 4*H ∧ H ≤ 4*W := by
    have hh : (k:ℝ) ≤ H := by exact_mod_cast h
    have hp : 0 < (H:ℝ) := by linarith only [hk,hh,cp]
    have lh := mul_le_mul_of_nonneg_right b.1 hp.le
    have uh := mul_le_mul_of_nonneg_right b.2 hp.le
    have lo := (abs_le.mp r).1
    have hi := (abs_le.mp r).2
    refine ⟨?_,by exact_mod_cast hp,?_,?_⟩
    · exact_mod_cast (show 0 < (W:ℝ) by linarith only [lo,lh,hh,hk,cp])
    · exact_mod_cast (show (W:ℝ) ≤ 4*H by linarith only [hi,uh,hh,hk,cp])
    · exact_mod_cast (show (H:ℝ) ≤ 4*W by linarith only [lo,lh,hh,hk,cp])
  obtain ⟨wp,hp,r1,r2⟩ := rel (S-X) S yesSlope ybound (by omega) (by push_cast; exact sl.1)
  obtain ⟨wq,hq,r3,r4⟩ := rel (S-A) Y noSlope nbound yk (by push_cast; exact sl.2)
  obtain ⟨h1,h2,h3,h4,_,ax,sy,_,xu,_,xm,jb⟩ := f
  have au : A ≤ X := by exact_mod_cast ax
  have xU : X ≤ U := by exact_mod_cast xu
  have xM : X ≤ M := by exact_mod_cast xm
  have jy : J ≤ Y := by exact_mod_cast jb.trans sy
  have yes := fy (S-X) S (U-X) V (by omega) wp hp r1 r2 (by omega) (by omega) v0 v1
    (by push_cast; exact sl.1) (by
      push_cast; rw [show (S:ℝ)-X-(U-X)=S-U by ring]; rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact le_min (by linarith only [fit.p,near,h1]) (by linarith only [fit.p,near,h2]))
  have no := fn (S-A) Y (M-A) J (by omega) wq hq r3 r4 (by omega) (by omega) j0 jy
    (by push_cast; exact sl.2) (by
      push_cast; rw [show (S:ℝ)-A-(M-A)=S-M by ring]; rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact le_min (by linarith only [fit.m,near,h3]) (by linarith only [fit.m,near,h4]))
  omega

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open PEqualNP.Outside.L_lib_2574.Geometry (polInitial)

structure ExactCorners (S : ℕ) (A X Y : ℤ) (L δ E : ℝ) : Prop where
  evenS : Even (S:ℤ)
  evenA : Even A
  evenX : Even X
  evenY : Even Y
  lowerP : Mesh.density*(S:ℝ)^2-L ≤ (X:ℝ)*Y+(S-X)*(S:ℝ)/4
  lowerM : Mesh.density*(S:ℝ)^2-L-δ ≤ (A:ℝ)*(S-A)+(S-X:ℝ)*(S-Y)+(S-A:ℝ)*Y/4
  height : ((Y:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.locHeight*S)^2 ≤ E
  tangent : |(X:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.MeshFrequency.line S Y| ≤ 5*E/S
  offset : ((A:ℝ)-((S:ℝ)/2-Y/8))^2 ≤ 3*E

theorem actual_corners (orient : orientedBox polInitial) (t z : ℕ) (ht : 2 ≤ t) (L : ℝ) (lp : 0 ≤ L) :
    let E := max 1 L + 1
    let r := 2*t+z-3
    ∃ N : ℕ, ∀ S : ℕ, N ≤ S → Mesh.goodWidth S t z L → ∃ A X Y : ℤ, ExactCorners S A X Y L (1/(r:ℝ)) E := by
  classical
  intro E r
  have ep : 1 ≤ E := by dsimp only [E]; linarith only [le_max_left (1:ℝ) L]
  have eL : L+1 ≤ E := by dsimp only [E]; linarith only [le_max_right (1:ℝ) L]
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have delta : 1/(r:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr rp
  obtain ⟨N,force⟩ := force_midpoints E ep
  obtain ⟨K,large⟩ := exists_nat_gt (1000000*E+4)
  refine ⟨N+K+4,?_⟩
  intro S hS good
  obtain ⟨k,rfl⟩ : ∃ k, S=k+2 := ⟨S-2,by omega⟩
  let n := k+1
  let W := k+2
  let need := Mesh.density*(W:ℝ)^2-L
  let B := ⌈need-1/(r:ℝ)⌉₊
  have hk : 0<k := by omega
  have sz : n+1=W := rfl
  have s4 : 4 ≤ W := by dsimp [W]; omega
  have ws : 0 < (W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have kW : (K:ℝ) ≤ W := by exact_mod_cast (show K≤W by dsimp [W];omega)
  have small : E ≤ (W:ℝ)^2/1000000 := by
    nlinarith only [large,kW,sq_nonneg ((W:ℝ)-1),ep]
  have tiny : E/(W:ℝ)^2 ≤ 1/1024 := (div_le_iff₀ (sq_pos_of_pos ws)).mpr (by linarith only [small,sq_nonneg (W:ℝ)])
  have lower : need-1/(r:ℝ) ≤ B := Nat.le_ceil _
  have near : Mesh.density*(W:ℝ)^2-E ≤ B := by dsimp only [need] at lower; linarith only [lower,delta,eL]
  have margin : 48714/100000+1/1000000 ≤ Mesh.density := by
    have b : (72173402/1000000 : ℝ) ≤ Real.sqrt 5209 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    unfold Mesh.density; linarith only [b]
  have cut : 48714*(n+1)^2 ≤ 100000*B := by
    rw [sz]; exact_mod_cast (show (48714:ℝ)*(W:ℝ)^2 ≤ 100000*(B:ℝ) by
      linarith only [near,small,mul_le_mul_of_nonneg_right margin (sq_nonneg (W:ℝ))])
  obtain ⟨a,q,s,v,half,yes,no,pure⟩ := actual_readers hk ht good
  let A : ℤ := a.val+1
  let X : ℤ := q.1.val+1
  let Y : ℤ := q.2.val+1
  let U : ℤ := s.1.val+1
  let V : ℤ := s.2.val+1
  let M : ℤ := v.1.val+1
  let J : ℤ := v.2.val+1
  let D := PEqualNP.Outside.L_lib_2574.Geometry.Grid.down (a,a.rev) ∪ PEqualNP.Outside.L_lib_2574.Geometry.Grid.down q ∪ PEqualNP.Outside.L_lib_2574.Geometry.Grid.down s
  have norm := normalized_readers (B:=B) orient a q s v half cut yes no
  have f : ScaledFrame B W A X Y U V M J D.card := by
    have e := norm.scaled (by positivity)
    dsimp only [W,A,X,Y,U,V,M,J,n,D] at *
    push_cast at e ⊢
    convert e using 1; ring
  have bound (b : Fin n) : (b.val:ℤ)+1 ≤ W := by have e := b.isLt; dsimp only [W,n] at *; omega
  have halfI : 2*A ≤ (W:ℤ) := by dsimp only [A,W]; exact_mod_cast half
  have ord : (W:ℤ)-A ≤ Y := by exact_mod_cast f.ordered.2.1
  have largeY : (W:ℤ) ≤ 2*Y := by omega
  have yb : Y ≤ (W:ℤ) := bound q.2
  have ub : U ≤ (W:ℤ) := bound s.1
  have vb : V ≤ (W:ℤ) := bound s.2
  have mb : M ≤ (W:ℤ) := bound v.1
  have fit := frame_fit f ws (by exact_mod_cast halfI) (by exact_mod_cast yb)
    (by exact_mod_cast ub) (by dsimp [V]; positivity) (by exact_mod_cast vb)
    (by exact_mod_cast mb) (by dsimp [J]; positivity) tiny near
  obtain ⟨uu,vv,mm,jj⟩ := force W A X Y U V M J B D.card (by exact_mod_cast (show N≤W by dsimp [W];omega))
    largeY (bound _) (by dsimp [V];omega) (bound _) (bound _) (by dsimp [J];omega) f fit near
  have du : 2*(U:ℝ)=(W:ℝ)+X := by exact_mod_cast uu
  have dv : 2*(V:ℝ)=(W:ℝ) := by exact_mod_cast vv
  have dm : 2*(M:ℝ)=(W:ℝ)+A := by exact_mod_cast mm
  have dj : 2*(J:ℝ)=(Y:ℝ) := by exact_mod_cast jj
  have dp : (D.card:ℝ) = (X:ℝ)*Y+(W-X)*(W:ℝ)/4 := by
    rw [f.pure]; linear_combination (V:ℝ)/2*du+((W:ℝ)-X)/4*dv
  have mn : (B:ℝ) ≤ (A:ℝ)*(W-A)+(W-X:ℝ)*(W-Y)+(W-A:ℝ)*Y/4 := by
    apply f.noYes.trans; apply le_of_eq
    linear_combination (J:ℝ)/2*dm+((W:ℝ)-A)/4*dj
  have paid : need ≤ D.card := by
    by_cases h : Dᶜ.Nonempty
    · exact pure h
    · have univ : D=Finset.univ := by simpa only [Finset.not_nonempty_iff_eq_empty,Finset.compl_eq_empty_iff] using h
      rw [univ,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      have low : Mesh.density ≤ 1/2 := by
        have b : Real.sqrt 5209 ≤ 72174/1000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        unfold Mesh.density; linarith only [b]
      have cap := mul_le_mul_of_nonneg_right low (sq_nonneg (W:ℝ))
      have z4 : (4:ℝ) ≤ W := by exact_mod_cast s4
      dsimp only [need,W,n] at *
      push_cast at cap z4 ⊢
      nlinarith only [cap,lp,sq_nonneg ((k:ℝ)-1),z4]
  refine ⟨A,X,Y,⟨V,by omega⟩,⟨M-V,by omega⟩,⟨U-V,by omega⟩,⟨J,by omega⟩,
    paid.trans dp.le,lower.trans mn,fit.dy,?_,fit.da⟩
  exact PEqualNP.Outside.L_lib_2574.Geometry.locateTangent ws fit.dy fit.dx

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open PEqualNP.Outside.L_lib_2574.Geometry (locHeight polSecond anaFHeight)

set_option maxHeartbeats 600000 in
theorem decoded_ranges {S A X Y Z W b d : ℝ}
    (zz : Z=5209*S+b) (ww : W=75*S-4*Y) (bx : 384*X+148*Y-304*S=b) (da : 8*A-4*S+Y=d)
    (large : 1000*(|b|+|d|+|Z-Real.sqrt 5209*W|+1) ≤ S) :
    (40*S ≤ 100*A ∧ 100*A ≤ 43*S) ∧ (48*S ≤ 100*X ∧ 100*X ≤ 55*S) ∧
    69*S ≤ 100*Y ∧ 100*Y ≤ 72*S := by
  let r := Real.sqrt 5209
  let h := locHeight
  let T := Z-r*W
  let dy := Y-h*S
  have rr : r^2=5209 := Real.sq_sqrt (by norm_num)
  have rb : 72.17 ≤ r ∧ r ≤ 72.18 := ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
  have hb : 0.705 ≤ h ∧ h ≤ 0.7075 := by dsimp only [h,locHeight]; change _ ≤ (75-r)/4 ∧ (75-r)/4 ≤ _; constructor <;> linarith only [rb.1,rb.2]
  have ht : T-b=4*r*dy := by dsimp only [T,dy,h,locHeight]; rw [zz,ww]; change 5209*S+b-r*(75*S-4*Y)-b=4*r*(Y-(75-r)/4*S); linear_combination -S*rr
  have bt : |4*r*dy| ≤ |T|+|b| := by rw [←ht]; exact abs_sub _ _
  rw [abs_mul,abs_of_pos (by linarith only [rb.1] : 0<4*r)] at bt
  change 1000*(|b|+|d|+|T|+1) ≤ S at large
  have ss : 0 ≤ S := by linarith only [large,abs_nonneg b,abs_nonneg d,abs_nonneg T]
  have yabs : |dy| ≤ S/1000 := by
    have i := mul_le_mul_of_nonneg_right (show 1 ≤ 4*r by linarith only [rb.1]) (abs_nonneg dy)
    linarith only [i,bt,large,abs_nonneg d]
  have hS := mul_le_mul_of_nonneg_right hb.1 ss
  have hT := mul_le_mul_of_nonneg_right hb.2 ss
  have yl : 70*S ≤ 100*Y ∧ 100*Y ≤ 71*S := by
    rcases abs_le.mp yabs with ⟨l,u⟩
    dsimp only [dy] at l u
    constructor <;> linarith only [l,u,hS,hT,ss]
  have bb := abs_le.mp (show |b| ≤ S/1000 by linarith only [large,abs_nonneg T,abs_nonneg d])
  have dd := abs_le.mp (show |d| ≤ S/1000 by linarith only [large,abs_nonneg T,abs_nonneg b])
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [yl.1,yl.2,ss,bx,da,bb.1,bb.2,dd.1,dd.2]

set_option maxHeartbeats 700000 in
theorem good_of_decoded {S : ℕ} {A X Y Z W b d : ℤ} {t z : ℕ} {L : ℝ} (ht : 2 ≤ t)
    (es : Even (S:ℤ)) (ea : Even A) (ex : Even X) (ey : Even Y)
    (zz : Z=5209*(S:ℤ)+b) (ww : W=75*(S:ℤ)-4*Y) (bx : 384*X+148*Y-304*(S:ℤ)=b) (da : 8*A-4*S+Y=d)
    (large : 1000*(|(b:ℝ)|+|(d:ℝ)|+|(Z:ℝ)-Real.sqrt 5209*W|+1) ≤ S)
    (p : Mesh.density*(S:ℝ)^2-L ≤ (X:ℝ)*Y+(S-X)*(S:ℝ)/4)
    (m : Mesh.density*(S:ℝ)^2-L-1/((2*t+z-3:ℕ):ℝ) ≤ (A:ℝ)*(S-A)+(S-X:ℝ)*(S-Y)+(S-A:ℝ)*Y/4) :
    Mesh.goodWidth S t z L := by
  obtain ⟨k,rfl⟩ : ∃ k, S=k+2 := by
    have s2 : 2 ≤ S := by exact_mod_cast (show (2:ℝ) ≤ S by linarith only [large,abs_nonneg (b:ℝ),abs_nonneg (d:ℝ),abs_nonneg ((Z:ℝ)-Real.sqrt 5209*W)])
    exact ⟨S-2,by omega⟩
  let S := k+2
  change 1000*(|(b:ℝ)|+|(d:ℝ)|+|(Z:ℝ)-Real.sqrt 5209*W|+1) ≤ (S:ℝ) at large
  have rs : 3 ≤ S := by exact_mod_cast (show (3:ℝ) ≤ S by linarith only [large,abs_nonneg (b:ℝ),abs_nonneg (d:ℝ),abs_nonneg ((Z:ℝ)-Real.sqrt 5209*W)])
  have hb : 0 < k := by dsimp [S] at rs; omega
  obtain ⟨ha,hx,hy⟩ := decoded_ranges (S:=(S:ℝ)) (A:=(A:ℝ)) (X:=(X:ℝ)) (Y:=(Y:ℝ)) (Z:=(Z:ℝ)) (W:=(W:ℝ)) (b:=(b:ℝ)) (d:=(d:ℝ))
    (by exact_mod_cast zz) (by exact_mod_cast ww) (by exact_mod_cast bx) (by exact_mod_cast da) large
  have ai : 40*(S:ℤ) ≤ 100*A ∧ 100*A ≤ 43*S := by exact_mod_cast ha
  have xi : 48*(S:ℤ) ≤ 100*X ∧ 100*X ≤ 55*S := by exact_mod_cast hx
  have yi : 69*(S:ℤ) ≤ 100*Y ∧ 100*Y ≤ 72*S := by exact_mod_cast hy
  obtain ⟨s',se⟩ := es
  obtain ⟨a',ae⟩ := ea
  obtain ⟨x',xe⟩ := ex
  obtain ⟨y',ye⟩ := ey
  change (S:ℤ) = _ at se
  let lay : AnaLayout S := ⟨A,X,Y,s'+x',s',s'+a',y',by omega,by omega,by omega,by omega⟩
  apply good_of_weighted hb ht lay
  have sv : 2*(s':ℝ)=(S:ℝ) := by exact_mod_cast (show 2*s'=(S:ℤ) by omega)
  have xv : 2*(x':ℝ)=(X:ℝ) := by exact_mod_cast (show 2*x'=X by omega)
  change Mesh.density*(S:ℝ)^2-L ≤ _ at p
  change Mesh.density*(S:ℝ)^2-L-_ ≤ _ at m
  dsimp only [weightedCounts,lay]
  rw [Mesh.densityEq]
  push_cast only [Int.cast_add]
  refine ⟨p.trans_eq ?_,p.trans_eq ?_,m⟩
  · change (X:ℝ)*Y+(S-X)*(S:ℝ)/4 = (X:ℝ)*Y+(s'+x'-X)*s'
    rw [←sv,←xv]; ring
  · change (X:ℝ)*Y+(S-X)*(S:ℝ)/4 = (X:ℝ)*Y+(S-(s'+x'))*(S-s')
    rw [←sv,←xv]; ring

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

noncomputable def cornerGap (N b d : ℝ) : ℝ := (N-b^2+16*5209*d^2)/(1024*5209)
noncomputable def cornerBase (N b d : ℝ) : ℝ :=
  let r := Real.sqrt 5209
  (3*b^2+16*r*(74-r)*d^2-1024*r*(74-r)*cornerGap N b d)/(3072*r)

theorem deficit_identity {s a x y z w b d N : ℝ} (zz : z=5209*s+b) (ww : w=75*s-4*y)
    (bx : 384*x+148*y-304*s=b) (da : 8*a-4*s+y=d) (norm : z^2-5209*w^2=N) :
    let T := z-Real.sqrt 5209*w
    let p := x*y+(s-x)*s/4
    let m := a*(s-a)+(s-x)*(s-y)+(s-a)*y/4
    p-m=cornerGap N b d ∧ Mesh.density*s^2-p=cornerBase N b d+T*(T-4*b)/(3072*Real.sqrt 5209) := by
  intro T p m
  let r := Real.sqrt 5209
  have rr : r^2=5209 := Real.sq_sqrt (by norm_num)
  have rp : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have gap : p-m=cornerGap N b d := by
    dsimp [cornerGap]; rw [←norm,zz,ww,←bx,←da]; dsimp [p,m]; ring
  refine ⟨gap,?_⟩
  have eq : 3072*r*(Mesh.density*s^2-p) = T*(T-4*b)+3*b^2+16*r*(74-r)*d^2-1024*r*(74-r)*(p-m) := by
    dsimp only [T,p,m,Mesh.density]
    change 3072*r*((5209*r-375203)/1536*s^2-(x*y+(s-x)*s/4)) = (z-r*w)*((z-r*w)-4*b)+3*b^2+16*r*(74-r)*d^2-1024*r*(74-r)*_
    rw [zz,ww,←bx,←da]
    ring_nf; simp only [rr]; ring
  rw [gap] at eq
  dsimp only [cornerBase]
  change _ = _/(3072*r)+_/(3072*r)
  rw [←add_div,eq_div_iff (show 3072*r ≠ 0 by positivity)]
  linarith only [eq]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

theorem eventual_quadratic_threshold (a b c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ accepted : Prop, ∀ x : ℝ, 0 < x → x < δ →
      (a*x^2+b*x+c ≤ 0 ↔ accepted) := by
  have sign (u v : ℝ) (vp : 0 < v) : u*v ≤ 0 ↔ u ≤ 0 := by
    simpa only [zero_mul] using (mul_le_mul_iff_left₀ vp : u*v ≤ 0*v ↔ u ≤ 0)
  have neighborhood (f : ℝ → ℝ) (hf : Continuous f) (nz : f 0 ≠ 0) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → (f x ≤ 0 ↔ f 0 ≤ 0) := by
    have val : 0 < |f 0| := abs_pos.mpr nz
    obtain ⟨δ,pos,near⟩ := (Metric.continuousAt_iff.mp hf.continuousAt) |f 0| val
    refine ⟨δ,pos,?_⟩
    intro x xp xl
    have hit := near (show dist x 0 < δ by simpa [Real.dist_eq,abs_of_pos xp] using xl)
    rw [Real.dist_eq] at hit
    rcases lt_or_gt_of_ne nz with neg | gt
    · rw [abs_of_neg neg] at hit
      have lim := (abs_lt.mp hit).2
      exact iff_of_true (by linarith) neg.le
    · rw [abs_of_pos gt] at hit
      have lim := (abs_lt.mp hit).1
      exact iff_of_false (by linarith) (not_le_of_gt gt)
  by_cases cz : c = 0
  · subst c
    by_cases bz : b = 0
    · subst b
      refine ⟨1,by norm_num,a≤0,?_⟩
      intro x xp _
      simpa using sign a (x^2) (sq_pos_of_pos xp)
    · obtain ⟨δ,pos,stable⟩ := neighborhood (fun x => a*x+b) (by fun_prop) (by simpa using bz)
      refine ⟨δ,pos,b≤0,?_⟩
      intro x xp xl
      rw [show a*x^2+b*x+0=(a*x+b)*x by ring,sign _ _ xp]
      simpa using stable x xp xl
  · obtain ⟨δ,pos,stable⟩ := neighborhood (fun x => a*x^2+b*x+c) (by fun_prop) (by simpa using cz)
    exact ⟨δ,pos,c≤0,fun x xp xl => by simpa using stable x xp xl⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

noncomputable def embedding : ℤ√5209 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 5209, by
    rw [← sq]; exact Real.sq_sqrt (by norm_num)⟩

theorem embedding_eq (p : ℤ√5209) :
    embedding p = (p.re:ℝ)+(p.im:ℝ)*Real.sqrt 5209 := rfl

theorem bounded_seeds (e f : ℤ√5209) (inverse : e*f=1) (norm_one : f.norm=1)
    (growth : 1 < embedding e) (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℕ, ∀ p : ℤ√5209, 1 ≤ embedding p → |(p.norm:ℝ)| ≤ K →
      ∃ q : ℤ√5209, ∃ n : ℕ, |q.re| ≤ (B:ℤ) ∧ |q.im| ≤ (B:ℤ) ∧
        1 ≤ embedding q ∧ embedding q < embedding e ∧ q.norm = p.norm ∧ p=e^n*q := by
  obtain ⟨B,hB⟩ := exists_nat_gt (embedding e+K)
  refine ⟨B,?_⟩
  intro p hp hn
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near hp growth
  let q := f^n*p
  have reconstruction : p = e^n*q := by
    dsimp [q]; rw [← mul_assoc,← mul_pow,inverse,one_pow,one_mul]
  have prod := congrArg embedding reconstruction
  rw [map_mul,map_pow] at prod
  have pow_pos : 0 < (embedding e)^n := pow_pos (zero_lt_one.trans growth) _
  have stripLo : 1 ≤ embedding q := by
    apply le_of_mul_le_mul_left _ pow_pos
    simpa only [mul_one,←prod] using lo
  have stripHi : embedding q < embedding e := by
    apply lt_of_mul_lt_mul_left _ pow_pos.le
    rw [←prod,←pow_succ]
    exact hi
  have norm : q.norm = p.norm := by
    change (f^n*p).norm=p.norm
    rw [Zsqrtd.norm_mul]
    change (Zsqrtd.normMonoidHom (f^n))*p.norm=p.norm
    rw [map_pow]
    change f.norm^n*p.norm=p.norm
    rw [norm_one,one_pow,one_mul]
  let conjugate := (q.re:ℝ)-(q.im:ℝ)*Real.sqrt 5209
  have factor : embedding q * conjugate = (q.norm:ℝ) := by
    rw [embedding_eq]
    dsimp only [conjugate,Zsqrtd.norm]
    push_cast
    linear_combination -((q.im:ℝ)^2)*Real.sq_sqrt (by norm_num : (0:ℝ)≤5209)
  have con : |conjugate| ≤ K := by
    apply le_trans _ hn
    rw [←norm,←factor,abs_mul,abs_of_nonneg (by linarith : 0 ≤ embedding q)]
    exact le_mul_of_one_le_left (abs_nonneg conjugate) stripLo
  have sqlo : 1 ≤ Real.sqrt 5209 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have cBounds := abs_le.mp con
  have range : |(q.re:ℝ)| ≤ B ∧ |(q.im:ℝ)| ≤ B := by
    rw [embedding_eq] at stripLo stripHi
    dsimp [conjugate] at cBounds
    constructor
    · rw [abs_le]; constructor <;> linarith only [hB,hK,growth,stripLo,stripHi,cBounds.1,cBounds.2]
    · rw [abs_le]
      rcases le_or_gt (q.im:ℝ) 0 with h | h
      · constructor
        · nlinarith only [mul_le_mul_of_nonpos_left sqlo h,hB,hK,growth,stripLo,cBounds.2]
        · linarith only [h,Nat.cast_nonneg (α:=ℝ) B]
      · constructor
        · linarith only [h,Nat.cast_nonneg (α:=ℝ) B]
        · nlinarith only [mul_le_mul_of_nonneg_left sqlo h.le,hB,hK,stripHi,cBounds.1]
  exact ⟨q,n,by exact_mod_cast range.1,by exact_mod_cast range.2,stripLo,stripHi,norm,reconstruction⟩

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574

open PEqualNP.Outside.L_lib_2574.Geometry (anaFHeight)

theorem strip_envelope {s x y L : ℝ} (hL : 1 ≤ L)
    (dy : |y-PEqualNP.Outside.L_lib_2574.Geometry.anaHeight*s| ≤ 2*Real.sqrt L)
    (dx : |x-PEqualNP.Outside.L_lib_2574.Geometry.MeshFrequency.line s y| ≤ 10*L/s)
    (hs : 2*(3840*L+8*Real.sqrt 5209*Real.sqrt L)+1 ≤ s) :
    let r := Real.sqrt 5209
    let b := 384*x+148*y-304*s
    let z := 5209*s+b
    let w := 75*s-4*y
    |b| ≤ 3840*L+8*r*Real.sqrt L ∧ 1 ≤ z+r*w ∧
      |z^2-5209*w^2| ≤ 10419*(3840*L) := by
  intro r b z w
  have rr : r^2 = 5209 := Real.sq_sqrt (by norm_num)
  have rp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have sp : 1 ≤ s := by
    have := Real.sqrt_nonneg L
    change 2*(3840*L+8*r*Real.sqrt L)+1 ≤ s at hs
    nlinarith only [hs,hL,mul_nonneg rp.le this]
  let D := y-PEqualNP.Outside.L_lib_2574.Geometry.anaHeight*s
  let T := z-r*w
  let H := z+r*w
  let C := 3840*L
  let B := C+8*r*Real.sqrt L
  have eq : T = 384*(x-PEqualNP.Outside.L_lib_2574.Geometry.MeshFrequency.line s y) := by
    dsimp only [T,z,w,b,PEqualNP.Outside.L_lib_2574.Geometry.MeshFrequency.line]
    rw [anaFHeight]
    dsimp only [PEqualNP.Outside.L_lib_2574.Geometry.anaHeight]
    change _ = 384*(x-(s*((76-37*((75-r)/4))/96)+(-7/6+((75-r)/4)/24)*(y-(75-r)/4*s)))
    linear_combination -s*rr
  have small : |T| * s ≤ C := by
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<384)]
    have e := (le_div_iff₀ (by linarith : 0<s)).mp dx
    dsimp [C]; linarith only [e]
  have tc : |T| ≤ C := (le_mul_of_one_le_right (abs_nonneg T) sp).trans small
  have bd : b = T-4*r*D := by
    dsimp only [T,z,w,D,PEqualNP.Outside.L_lib_2574.Geometry.anaHeight]
    change _ = 5209*s+b-r*(75*s-4*y)-4*r*(y-(75-r)/4*s)
    linear_combination s*rr
  have shift : |4*r*D| ≤ 8*r*Real.sqrt L := by
    rw [abs_mul,abs_of_pos (show 0 < 4*r by positivity)]
    linarith only [mul_le_mul_of_nonneg_left dy (by positivity : 0 ≤ 4*r)]
  have ab : |b| ≤ B := by
    rw [bd]; exact (abs_sub _ _).trans (by dsimp only [B]; linarith only [tc,shift])
  have hEq : H-10418*s = b-4*r*D := by
    dsimp only [H,z,w,D,PEqualNP.Outside.L_lib_2574.Geometry.anaHeight]
    change 5209*s+b+r*(75*s-4*y)-10418*s=b-4*r*(y-(75-r)/4*s)
    linear_combination s*rr
  have range : |H-10418*s| ≤ 2*B := by
    rw [hEq]
    calc
      _ ≤ |b|+|4*r*D| := abs_sub _ _
      _ ≤ 2*B := by dsimp only [B,C] at *; linarith only [ab,shift,hL]
  have bS : 2*B+1 ≤ s := hs
  have hbnd := abs_le.mp range
  have hl : 1 ≤ H := by linarith only [hbnd.1,bS,sp]
  have hu : H ≤ 10419*s := by linarith only [hbnd.2,bS]
  refine ⟨ab,hl,?_⟩
  have norm : z^2-5209*w^2=T*H := by
    dsimp [T,H]; linear_combination w^2*rr
  rw [norm,abs_mul,abs_of_pos (by linarith : 0 < H)]
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg T), small]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574.OrbitFrame

def EvenFrame (b d Z W : ℤ) : Prop :=
  ∃ s a x y : ℤ, Even s ∧ Even a ∧ Even x ∧ Even y ∧
    Z=5209*s+b ∧ W=75*s-4*y ∧ 384*x+148*y-304*s=b ∧ 8*a-4*s+y=d

private theorem even_frame_shift {b d Z W Z' W' : ℤ}
    (hz : modulus ∣ Z'-Z) (hw : modulus ∣ W'-W) :
    EvenFrame b d Z W → EvenFrame b d Z' W' := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨j,hj⟩ := hw
  rintro ⟨s,a,x,y,⟨es,hs⟩,⟨ea,ha⟩,⟨ex,hx⟩,⟨ey,hy⟩,z,w,bb,dd⟩
  dsimp [modulus] at hi hj
  refine ⟨s+3072*i,a-5664*i+500064*j,x-19768*i+1541864*j,y+57600*i-4000512*j,
    ⟨es+1536*i,?_⟩,⟨ea-2832*i+250032*j,?_⟩,⟨ex-9884*i+770932*j,?_⟩,
    ⟨ey+28800*i-2000256*j,?_⟩,?_,?_,?_,?_⟩ <;> omega

theorem even_frame_congr {b d Z W Z' W' : ℤ}
    (hz : modulus ∣ Z'-Z) (hw : modulus ∣ W'-W) :
    EvenFrame b d Z' W' ↔ EvenFrame b d Z W := by
  have backZ : modulus ∣ Z-Z' := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨-i,by linear_combination -hi⟩
  have backW : modulus ∣ W-W' := by
    obtain ⟨j,hj⟩ := hw
    exact ⟨-j,by linear_combination -hj⟩
  exact ⟨even_frame_shift backZ backW,even_frame_shift hz hw⟩

private theorem step_residue {u v : ℤ} (uc : modulus ∣ u-1) (vc : modulus ∣ v)
    (seed : ℤ√5209) :
    let unit : ℤ√5209 := ⟨u,v⟩
    (modulus ∣ (unit*seed).re-seed.re) ∧ (modulus ∣ (unit*seed).im-seed.im) := by
  obtain ⟨c,hc⟩ := uc
  obtain ⟨e,he⟩ := vc
  have ueq : u=1+modulus*c := by linarith only [hc]
  change (modulus ∣ u*seed.re+5209*v*seed.im-seed.re) ∧
    (modulus ∣ u*seed.im+v*seed.re-seed.im)
  refine ⟨⟨c*seed.re+5209*e*seed.im,?_⟩,⟨c*seed.im+e*seed.re,?_⟩⟩ <;>
    rw [ueq,he] <;> ring

theorem even_frame_at_index {u v : ℤ} (uc : modulus ∣ u-1) (vc : modulus ∣ v)
    (seed : ℤ√5209) (b d : ℤ) (n : ℕ) :
    let unit : ℤ√5209 := ⟨u,v⟩
    EvenFrame b d (unit^n*seed).re (unit^n*seed).im ↔ EvenFrame b d seed.re seed.im := by
  let unit : ℤ√5209 := ⟨u,v⟩
  change EvenFrame b d (unit^n*seed).re (unit^n*seed).im ↔ EvenFrame b d seed.re seed.im
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    have residue := step_residue uc vc (unit^n*seed)
    exact (even_frame_congr residue.1 residue.2).trans ih

theorem finite_eventual_disjunction {I : Type} [Fintype I] (P : I → ℕ → Prop)
    (h : ∀ i, ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, P i n ↔ flag) :
    ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, (∃ i, P i n) ↔ flag := by
  classical
  choose bound flag spec using h
  let N := (Finset.univ : Finset I).sup bound
  refine ⟨N,∃ i, flag i,fun n hn => ?_⟩
  exact exists_congr fun i => spec i n ((Finset.le_sup (f:=bound) (Finset.mem_univ i)).trans hn)

theorem corner_bounds_eventual {U : ℝ} (hU : 1<U) (base b beta L j pay : ℝ) :
    let D := fun n : ℕ =>
      let T := beta/U^n
      base+T*(T-4*b)/(3072*Real.sqrt 5209)
    ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, (D n ≤ L ∧ D n+j ≤ L+pay) ↔ flag := by
  let den := 3072*Real.sqrt (5209:ℝ)
  let qa := beta^2/den
  let qb := -(4*b*beta)/den
  obtain ⟨d₁,p₁,f₁,h₁⟩ := eventual_quadratic_threshold qa qb (base-L)
  obtain ⟨d₂,p₂,f₂,h₂⟩ := eventual_quadratic_threshold qa qb (base+j-L-pay)
  let d := min d₁ d₂
  have dp : 0<d := lt_min p₁ p₂
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/d) hU
  refine ⟨N,f₁∧f₂,fun n hn => ?_⟩
  have pu : 0<U^n := pow_pos (zero_lt_one.trans hU) _
  let x := 1/U^n
  have xp : 0<x := one_div_pos.mpr pu
  have xd : x<d := by
    apply (div_lt_iff₀ pu).mpr
    have h := (div_lt_iff₀ dp).mp (hN.trans_le (pow_le_pow_right₀ hU.le hn))
    simpa [mul_comm] using h
  have eq : beta/U^n*(beta/U^n-4*b)/den = qa*x^2+qb*x := by
    unfold qa qb x
    simp only [div_eq_mul_inv,one_mul]
    ring
  simp only
  change (base + beta/U^n*(beta/U^n-4*b)/den ≤ L ∧
    base + beta/U^n*(beta/U^n-4*b)/den + j ≤ L+pay) ↔ f₁∧f₂
  rw [eq,← h₁ x xp (xd.trans_le (min_le_left _ _)),← h₂ x xp (xd.trans_le (min_le_right _ _))]
  exact and_congr (by constructor <;> intro h <;> linarith only [h])
    (by constructor <;> intro h <;> linarith only [h])

end PEqualNP.Outside.L_lib_2574.OrbitFrame

namespace PEqualNP.Outside.L_lib_2574

theorem count_geometric_ray (f : ℕ → ℕ) (incr : StrictMono f)
    (U a b : ℝ) (unit : 1 < U) (ap : 0 < a) (bp : 0 < b)
    (bounds : ∀ n : ℕ, a*U^n ≤ f n ∧ (f n:ℝ) ≤ b*U^n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.range (X+1)).filter (fun i => f i ≤ X)).card : ℝ) -
        Real.log X / Real.log U| ≤ C := by
  have lp : 0 < Real.log U := Real.log_pos unit
  have up : 0 < U := zero_lt_one.trans unit
  let C := (Real.log U+|Real.log a|+|Real.log b|)/Real.log U
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro X hX
  have positive : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have nonneg := Real.log_nonneg (by exact_mod_cast hX : 1 ≤ (X:ℝ))
  have beyond : ∃ i : ℕ, X < f i := ⟨X+1,lt_of_lt_of_le (Nat.lt_succ_self X) (incr.id_le (X+1))⟩
  let cut := Nat.find beyond
  have last : X < f cut := Nat.find_spec beyond
  have below {i : ℕ} (h : i < cut) : f i ≤ X := Nat.le_of_not_gt (Nat.find_min beyond h)
  have hits : (Finset.range (X+1)).filter (fun i => f i ≤ X) = Finset.range cut := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · intro h
      by_contra! ge
      exact (not_lt_of_ge h.2) (last.trans_le (incr.monotone ge))
    · intro h
      have low := below h
      exact ⟨Nat.lt_succ_of_le ((incr.id_le i).trans low),low⟩
  rw [hits,Finset.card_range]
  have right : Real.log X ≤ (cut:ℝ)*Real.log U+|Real.log b| := by
    have top : (X:ℝ) ≤ b*U^cut :=
      (show (X:ℝ) ≤ f cut by exact_mod_cast last.le).trans (bounds cut).2
    have log := Real.log_le_log positive top
    rw [Real.log_mul bp.ne' (pow_pos up _).ne',Real.log_pow] at log
    linarith only [log,le_abs_self (Real.log b)]
  have left : (cut:ℝ)*Real.log U ≤ Real.log X+Real.log U+|Real.log a| := by
    cases h : cut with
    | zero => simp only [Nat.cast_zero,zero_mul]; linarith only [lp,nonneg,abs_nonneg (Real.log a)]
    | succ j =>
      have low : a*U^j ≤ (X:ℝ) := (bounds j).1.trans
        (by exact_mod_cast below (i:=j) (by omega))
      have log := Real.log_le_log (mul_pos ap (pow_pos up _)) low
      rw [Real.log_mul ap.ne' (pow_pos up _).ne',Real.log_pow] at log
      push_cast
      linarith only [log,neg_abs_le (Real.log a)]
  rw [abs_le]
  dsimp only [C]
  constructor
  · apply le_of_mul_le_mul_right _ lp
    field_simp [lp.ne']
    nlinarith only [right,lp,abs_nonneg (Real.log a)]
  · apply le_of_mul_le_mul_right _ lp
    field_simp [lp.ne']
    nlinarith only [left,abs_nonneg (Real.log b)]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574.OrbitWidth

noncomputable def width (U a b c : ℝ) (n : ℕ) := a*U^n + (b/U^n-c)

private theorem error_bound {U : ℝ} (hU : 1<U) (b c : ℝ) (n : ℕ) :
    |b/U^n-c| ≤ |b|+|c| := by
  have hn : 0 < U^n := pow_pos (by linarith) _
  calc
    |b/U^n-c| ≤ |b/U^n|+|c| := abs_sub _ _
    _ ≤ |b|+|c| := by
      rw [abs_div,abs_of_pos hn]
      exact add_le_add_left (div_le_self (abs_nonneg _) (one_le_pow₀ hU.le)) _

private theorem eventuallyMulLarge {U d : ℝ} (hU : 1<U) (hd : 0<d) (E : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, E < d*U^n := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (E/d) hU
  refine ⟨N,fun n hn => ?_⟩
  have h := (div_lt_iff₀ hd).mp (hN.trans_le (pow_le_pow_right₀ hU.le hn))
  simpa [mul_comm] using h

private theorem index_separation {U a a' : ℝ} (hU : 1<U) (aMax : a<U)
    (aMin' : 1≤a') (b c b' c' : ℝ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n < m → width U a b c n < width U a' b' c' m := by
  have hp : 0<U := by linarith
  have hgap : 0<a'*U-a :=
    sub_pos.mpr (aMax.trans_le (by nlinarith [mul_le_mul_of_nonneg_right aMin' hp.le]))
  obtain ⟨N,bd⟩ := eventuallyMulLarge hU hgap (|b|+|c|+(|b'|+|c'|))
  refine ⟨N,fun n m hn nm => ?_⟩
  have p : U^(n+1) ≤ U^m := pow_le_pow_right₀ hU.le nm
  have pp := mul_le_mul_of_nonneg_left p (show 0 ≤ a' by linarith)
  rw [pow_succ] at pp
  have lo := (abs_le.mp (error_bound hU b' c' m)).1
  have hi := (abs_le.mp (error_bound hU b c n)).2
  unfold width
  nlinarith [bd n hn]

private theorem leading_separation {U a a' : ℝ} (hU : 1<U) (lt : a<a')
    (b c b' c' : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, width U a b c n < width U a' b' c' n := by
  obtain ⟨N,bd⟩ := eventuallyMulLarge hU (sub_pos.mpr lt) (|b|+|c|+(|b'|+|c'|))
  refine ⟨N,fun n hn => ?_⟩
  have lo := (abs_le.mp (error_bound hU b' c' n)).1
  have hi := (abs_le.mp (error_bound hU b c n)).2
  unfold width
  nlinarith [bd n hn]

private theorem same_index {U : ℝ} (hU : 1<U) (a b c a' b' c' : ℝ) :
    ∃ N : ℕ, ∀ n≥N, width U a b c n = width U a' b' c' n →
      a=a' ∧ b=b' ∧ c=c' := by
  rcases lt_trichotomy a a' with lt | eq | gt
  · obtain ⟨N,h⟩ := leading_separation hU lt b c b' c'
    exact ⟨N,fun n hn he => ((h n hn).ne he).elim⟩
  · subst a'
    by_cases same : c=c'
    · subst c'
      refine ⟨0,fun n _ he => ⟨rfl,?_,rfl⟩⟩
      have hn : 0 < U^n := pow_pos (by linarith) _
      have he' : b/U^n = b'/U^n := by unfold width at he; linarith
      have eq := congrArg (fun t : ℝ => t*U^n) he'
      simpa [div_mul_cancel₀ _ hn.ne'] using eq
    · have hp : 0 < |c-c'| := abs_pos.mpr (sub_ne_zero.mpr same)
      obtain ⟨N,bd⟩ := eventuallyMulLarge hU hp |b-b'|
      refine ⟨N,fun n hn eq => ?_⟩
      have np : 0 < U^n := pow_pos (by linarith) _
      have e : (b-b')/U^n = c-c' := by
        rw [sub_div]
        unfold width at eq
        linarith
      have small : |(b-b')/U^n| < |c-c'| := by
        rw [abs_div,abs_of_pos np]
        exact (div_lt_iff₀ np).mpr (bd n hn)
      exact ((lt_irrefl _) (e ▸ small)).elim
  · obtain ⟨N,h⟩ := leading_separation hU gt b' c' b c
    exact ⟨N,fun n hn he => ((h n hn).ne he.symm).elim⟩

theorem eventual_width_injective {U a a' : ℝ} (hU : 1<U)
    (range : 1≤a ∧ a<U) (range' : 1≤a' ∧ a'<U) (b c b' c' : ℝ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → width U a b c n = width U a' b' c' m →
      n=m ∧ a=a' ∧ b=b' ∧ c=c' := by
  obtain ⟨N₁,h₁⟩ := index_separation hU range.2 range'.1 b c b' c'
  obtain ⟨N₂,h₂⟩ := index_separation hU range'.2 range.1 b' c' b c
  obtain ⟨N₃,h₃⟩ := same_index hU a b c a' b' c'
  refine ⟨max N₁ (max N₂ N₃),fun n m hn hm eq => ?_⟩
  have h₁n : N₁ ≤ n := (le_max_left _ _).trans hn
  have h₂m : N₂ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have h₃n : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  rcases lt_trichotomy n m with lt|equal|gt
  · exact ((h₁ n m h₁n lt).ne eq).elim
  · subst m
    exact ⟨rfl,h₃ n h₃n eq⟩
  · exact ((h₂ m n h₂m gt).ne eq.symm).elim

theorem common_tail_injective {I : Type} [Fintype I] {U : ℝ} (hU : 1 < U)
    (a b c : I → ℝ) (range : ∀ i, 1 ≤ a i ∧ a i < U)
    (records : Function.Injective (fun i => (a i,b i,c i))) :
    ∃ N : ℕ, Function.Injective
      (fun p : I × ℕ => width U (a p.1) (b p.1) (c p.1) (p.2+N)) := by
  classical
  choose bound distinct using fun i j : I =>
    eventual_width_injective hU (range i) (range j) (b i) (c i) (b j) (c j)
  let N := (Finset.univ : Finset (I × I)).sup (fun p => bound p.1 p.2)
  refine ⟨N,?_⟩
  rintro ⟨i,n⟩ ⟨j,m⟩ eq
  have hN : bound i j ≤ N := Finset.le_sup (s := Finset.univ)
    (f := fun p : I × I => bound p.1 p.2) (Finset.mem_univ (i,j))
  obtain ⟨nm,ha,hb,hc⟩ := distinct i j (n+N) (m+N) (by omega) (by omega) eq
  have par : (a i,b i,c i) = (a j,b j,c j) := by rw [ha,hb,hc]
  exact Prod.ext (records par) (by omega)

theorem tail_growth {U a : ℝ} (hU : 1 < U) (range : 1 ≤ a ∧ a < U) (b c : ℝ) :
    ∃ N : ℕ, ∀ K ≥ N, ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      StrictMono (fun n : ℕ => width U a b c (n+K)) ∧
      ∀ n : ℕ, lo*U^n ≤ width U a b c (n+K) ∧ width U a b c (n+K) ≤ hi*U^n := by
  have up := zero_lt_one.trans hU
  obtain ⟨N₁,increase⟩ := index_separation hU range.2 range.1 b c b c
  obtain ⟨N₂,growth⟩ := eventuallyMulLarge hU (show 0 < a/2 by linarith [range.1]) (|b|+|c|)
  refine ⟨max N₁ N₂,fun K hK => ⟨(a/2)*U^K,(3*a/2)*U^K,?_,?_,?_,?_⟩⟩
  · exact mul_pos (by linarith [range.1]) (pow_pos up _)
  · exact mul_pos (by linarith [range.1]) (pow_pos up _)
  · intro n m hnm
    apply increase (n+K) (m+K)
    · exact (le_max_left _ _).trans (hK.trans (by omega))
    · omega
  · intro n
    have e := error_bound hU b c (n+K)
    have g := growth (n+K) ((le_max_right _ _).trans (hK.trans (by omega)))
    have p : U^K*U^n = U^(n+K) := by rw [pow_add,mul_comm]
    constructor
    · calc
        (a/2)*U^K*U^n = (a/2)*U^(n+K) := by rw [mul_assoc,p]
        _ ≤ width U a b c (n+K) := by
          unfold width
          linarith only [(abs_le.mp e).1,g]
    · calc
        width U a b c (n+K) ≤ (3*a/2)*U^(n+K) := by
          unfold width
          linarith only [(abs_le.mp e).2,g]
        _ = (3*a/2)*U^K*U^n := by rw [mul_assoc,p]

end PEqualNP.Outside.L_lib_2574.OrbitWidth

namespace PEqualNP.Outside.L_lib_2574.FiniteCount

open Finset

theorem count_disjoint_rays {I : Type} [Fintype I] (good : ℕ → Prop)
    (exception : Finset ℕ) (f : I → ℕ → ℕ)
    (inj : Function.Injective (fun p : I × ℕ => f p.1 p.2))
    (incr : ∀ i, StrictMono (f i)) (U : ℝ) (unit : 1 < U)
    (a b : I → ℝ) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i)
    (bounds : ∀ i n, a i*U^n ≤ f i n ∧ (f i n:ℝ) ≤ b i*U^n)
    (membership : ∀ x, x ∉ exception → (good x ↔ ∃ i n, f i n=x)) :
    letI : DecidablePred good := Classical.decPred _
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.range (X+1)).filter good).card : ℝ) -
        (Fintype.card I:ℝ)*Real.log X / Real.log U| ≤ C := by
  classical
  choose C Cpos Cbound using fun i : I =>
    count_geometric_ray (f i) (incr i) U (a i) (b i) unit (ap i) (bp i) (bounds i)
  refine ⟨(exception.card:ℝ)+∑ i : I, C i,add_nonneg (by positivity) (sum_nonneg fun i _ => Cpos i),?_⟩
  intro X hX
  let steps (i : I) := (range (X+1)).filter (fun n => f i n ≤ X)
  let pairs := (univ : Finset I).sigma steps
  let value (p : Sigma (fun _ : I => ℕ)) := f p.1 p.2
  let values := pairs.image value
  let actual := (range (X+1)).filter good
  have injective : Function.Injective value := by
    rintro ⟨i,n⟩ ⟨j,m⟩ eq
    have same : (i,n) = (j,m) := inj eq
    injection same with hi hn
    cases hi
    cases hn
    rfl
  have val_card : values.card = ∑ i : I, (steps i).card := by
    rw [card_image_of_injective pairs injective,card_sigma]
  have val_spec (x : ℕ) : x∈values ↔ x≤X ∧ ∃ i n, f i n=x := by
    simp only [values,mem_image,pairs,mem_sigma,mem_univ,true_and,steps,mem_filter,mem_range,value]
    constructor
    · rintro ⟨⟨i,n⟩,⟨_,h⟩,rfl⟩
      exact ⟨h,i,n,rfl⟩
    · rintro ⟨h,i,n,rfl⟩
      have low : n < X+1 := Nat.lt_succ_of_le (((incr i).id_le n).trans h)
      exact ⟨⟨i,n⟩,⟨low,h⟩,rfl⟩
  have left : actual⊆values∪exception := by
    intro x h
    apply mem_union.mpr
    by_cases exc : x∈exception
    · exact Or.inr exc
    · have m := mem_filter.mp h
      exact Or.inl ((val_spec x).mpr ⟨by have := mem_range.mp m.1; omega,(membership x exc).mp m.2⟩)
  have right : values⊆actual∪exception := by
    intro x h
    apply mem_union.mpr
    by_cases exc : x∈exception
    · exact Or.inr exc
    · have m := (val_spec x).mp h
      exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),(membership x exc).mpr m.2⟩)
  have cl : actual.card ≤ values.card + exception.card :=
    (card_le_card left).trans (card_union_le values exception)
  have cr : values.card ≤ actual.card + exception.card :=
    (card_le_card right).trans (card_union_le actual exception)
  have excBound : |(actual.card:ℝ)-(values.card:ℝ)| ≤ exception.card := by
    have clo : (actual.card:ℝ) ≤ (values.card:ℝ) + (exception.card:ℝ) := by exact_mod_cast cl
    have cro : (values.card:ℝ) ≤ (actual.card:ℝ) + (exception.card:ℝ) := by exact_mod_cast cr
    rw [abs_le]
    exact ⟨by linarith,by linarith⟩
  let L : ℝ := Real.log X / Real.log U
  have sumEq : (values.card:ℝ) - (Fintype.card I:ℝ)*Real.log X/Real.log U =
      ∑ i : I, (((steps i).card:ℝ) - L) := by
    rw [val_card,Nat.cast_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [card_univ,L,mul_div_assoc]
  have rayBound : |(values.card:ℝ)-(Fintype.card I:ℝ)*Real.log X/Real.log U| ≤ ∑ i : I, C i := by
    rw [sumEq]
    refine (abs_sum_le_sum_abs (fun i : I => ((steps i).card:ℝ)-L) univ).trans ?_
    exact sum_le_sum fun i _ => Cbound i X hX
  exact (abs_sub_le _ (values.card:ℝ) _).trans (add_le_add excBound rayBound)

end PEqualNP.Outside.L_lib_2574.FiniteCount

namespace PEqualNP.Outside.L_lib_2574.OrbitFamily

open OrbitWidth FiniteCount
open Finset

theorem count_accepted_orbits {I : Type} [Fintype I] (good : ℕ → Prop) (accepted : I → Prop)
    (f : I → ℕ → ℕ) (a b c : I → ℝ) (U scale : ℝ)
    (hU : 1 < U) (hscale : 0 < scale)
    (range : ∀ i, accepted i → 1 ≤ a i ∧ a i < U)
    (records : ∀ i j, accepted i → accepted j → (a i,b i,c i) = (a j,b j,c j) → i=j)
    (formula : ∀ i, accepted i → ∃ N : ℕ, ∀ n ≥ N, (f i n:ℝ)*scale = width U (a i) (b i) (c i) n)
    (necessary : ∃ E : ℕ, ∀ x ≥ E, good x → ∃ i n, accepted i ∧ f i n=x)
    (sufficient : ∀ i, accepted i → ∃ N : ℕ, ∀ n ≥ N, good (f i n))
    (trigger : Prop) (positive : trigger → ∀ E : ℕ, ∃ x ≥ E, good x) :
    letI : DecidablePred good := Classical.decPred _
    ∃ m : ℕ, (trigger → 0 < m) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.range (X+1)).filter good).card:ℝ) -
        (m:ℝ)*Real.log (X:ℝ)/Real.log U| ≤ C := by
  classical
  let J := {i : I // accepted i}
  let _ : Fintype J := inferInstance
  let α (i : J) := a i.val
  let β (i : J) := b i.val
  let γ (i : J) := c i.val
  have distinct : Function.Injective (fun i : J => (α i,β i,γ i)) := by
    intro i j eq
    exact Subtype.ext (records i.val j.val i.property j.property eq)
  obtain ⟨N,inj⟩ := common_tail_injective hU α β γ (fun i => range i.val i.property) distinct
  obtain ⟨E,cover⟩ := necessary
  choose cut formulaAt using fun i : J => formula i.val i.property
  choose start goodAt using fun i : J => sufficient i.val i.property
  choose growth grows using fun i : J => tail_growth hU (range i.val i.property) (β i) (γ i)
  let budget (i : J) := max (cut i) (max (start i) (growth i))
  let K := max N (univ.sup budget)
  have nK : N≤K := le_max_left _ _
  have all (i : J) : budget i ≤ K :=
    (Finset.le_sup (f:=budget) (Finset.mem_univ i)).trans (le_max_right _ _)
  have cutK (i : J) : cut i ≤ K := (le_max_left _ _).trans (all i)
  have startK (i : J) : start i ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (all i))
  have growthK (i : J) : growth i ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (all i))
  let ray (i : J) (n : ℕ) := f i.val (n+K)
  have formed (i : J) (n : ℕ) :
      (ray i n:ℝ)*scale = width U (α i) (β i) (γ i) (n+K) :=
    formulaAt i (n+K) ((cutK i).trans (by omega))
  have rayInj : Function.Injective (fun p : J × ℕ => ray p.1 p.2) := by
    rintro ⟨i,n⟩ ⟨j,m⟩ eq
    have eq' := congrArg (fun s : ℕ => (s:ℝ)*scale) eq
    change (ray i n:ℝ)*scale = (ray j m:ℝ)*scale at eq'
    rw [formed i n,formed j m] at eq'
    have eqTail :
        width U (α i) (β i) (γ i) ((n+(K-N))+N) =
        width U (α j) (β j) (γ j) ((m+(K-N))+N) := by
      rw [Nat.add_assoc,Nat.sub_add_cancel nK,Nat.add_assoc,Nat.sub_add_cancel nK]
      exact eq'
    have eql : (i,n+(K-N)) = (j,m+(K-N)) := inj eqTail
    have first := congrArg Prod.fst eql
    have second := congrArg Prod.snd eql
    exact Prod.ext first (by dsimp only at second; omega)
  choose lo hi lop hip increasing estimates using fun i : J => grows i K (growthK i)
  have rayMono (i : J) : StrictMono (ray i) := by
    intro n m less
    have showLt := increasing i less
    change width U (α i) (β i) (γ i) (n+K) <
      width U (α i) (β i) (γ i) (m+K) at showLt
    rw [← formed i n,← formed i m] at showLt
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hscale).mp showLt
  have rayBounds (i : J) (n : ℕ) :
      (lo i / scale)*U^n ≤ (ray i n:ℝ) ∧ (ray i n:ℝ) ≤ (hi i / scale)*U^n := by
    obtain ⟨lower,upper⟩ := estimates i n
    change lo i*U^n ≤ width U (α i) (β i) (γ i) (n+K) at lower
    change width U (α i) (β i) (γ i) (n+K) ≤ hi i*U^n at upper
    rw [← formed i n] at lower
    rw [← formed i n] at upper
    constructor
    · rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hscale).mpr lower
    · rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hscale).mpr upper
  let exception := Finset.range E ∪ (univ : Finset J).biUnion (fun i => (Finset.range K).image (f i.val))
  have sameSet (x : ℕ) (notExc : x∉exception) :
      good x ↔ ∃ i n, ray i n=x := by
    constructor
    · intro h
      have large : E ≤ x := by
        by_contra! sm
        exact notExc (mem_union_left _ (mem_range.mpr sm))
      obtain ⟨i,n,ok,eq⟩ := cover x large h
      let ii : J := ⟨i,ok⟩
      have ge : K ≤ n := by
        by_contra! small
        exact notExc (mem_union_right _ (mem_biUnion.mpr
          ⟨ii,mem_univ _,mem_image.mpr ⟨n,mem_range.mpr small,eq⟩⟩))
      exact ⟨ii,n-K,by simpa [ray,ii,Nat.sub_add_cancel ge] using eq⟩
    · rintro ⟨i,n,eq⟩
      exact eq ▸ goodAt i (n+K) ((startK i).trans (by omega))
  have cnt :=
    count_disjoint_rays good exception ray rayInj rayMono U hU
      (fun i => lo i / scale) (fun i => hi i / scale)
      (fun i => div_pos (lop i) hscale) (fun i => div_pos (hip i) hscale) rayBounds sameSet
  refine ⟨Fintype.card J,?_,cnt⟩
  intro h
  obtain ⟨x,hx,goodX⟩ := positive h E
  obtain ⟨i,_,hi,_⟩ := cover x hx goodX
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

end PEqualNP.Outside.L_lib_2574.OrbitFamily

namespace PEqualNP.Outside.L_lib_2574.PellProjection

open OrbitFrame OrbitWidth

abbrev Box (A B : ℕ) := Fin (2*A+1) × Fin (2*B+1) × Fin (2*B+1)

def signed {A : ℕ} (x : Fin (2*A+1)) : ℤ := (x.val:ℤ)-A
def shift {A B : ℕ} (i : Box A B) : ℤ := signed i.1
def seed {A B : ℕ} (i : Box A B) : ℤ√5209 := ⟨signed i.2.1,signed i.2.2⟩

private theorem signed_surjective {A : ℕ} {x : ℤ} (bounded : |x| ≤ (A:ℤ)) :
    ∃ i : Fin (2*A+1), signed i=x := by
  have a := abs_le.mp bounded
  refine ⟨⟨(x+A).toNat,by omega⟩,?_⟩
  change (((x+A).toNat:ℕ):ℤ)-A=x
  rw [Int.toNat_of_nonneg (by omega)]
  ring

private theorem signed_injective {A : ℕ} : Function.Injective (signed (A:=A)) := by
  intro a b h
  apply Fin.ext
  unfold signed at h
  omega

theorem record_exists {A B : ℕ} (b : ℤ) (s : ℤ√5209)
    (hb : |b| ≤ (A:ℤ)) (hs : |s.re| ≤ (B:ℤ)) (ht : |s.im| ≤ (B:ℤ)) :
    ∃ i : Box A B, shift i=b ∧ seed i=s := by
  obtain ⟨u,up⟩ := signed_surjective hb
  obtain ⟨v,vp⟩ := signed_surjective hs
  obtain ⟨w,wp⟩ := signed_surjective ht
  exact ⟨(u,v,w),up,Zsqrtd.ext vp wp⟩

private theorem two_embeddings_inj {s t : ℤ√5209}
    (e : embedding s=embedding t) (f : embedding (star s)=embedding (star t)) : s=t := by
  simp only [embedding_eq] at e
  simp only [embedding_eq,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg] at f
  apply Zsqrtd.ext
  · have eq : (s.re:ℝ)=(t.re:ℝ) := by linarith only [e,f]
    exact_mod_cast eq
  · have eq : (s.im:ℝ)*Real.sqrt 5209=(t.im:ℝ)*Real.sqrt 5209 := by linarith only [e,f]
    have nz := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5209)).ne'
    have hi : (s.im:ℝ)=(t.im:ℝ) := mul_right_cancel₀ nz eq
    exact_mod_cast hi

theorem record_parameters_injective {A B : ℕ} : Function.Injective
    (fun i : Box A B => (embedding (seed i),embedding (star (seed i)),2*(shift i:ℝ))) := by
  intro i j eq
  have e := congrArg Prod.fst eq
  have f := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) eq
  have g := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) eq
  have sd := two_embeddings_inj e f
  have re := congrArg Zsqrtd.re sd
  have im := congrArg Zsqrtd.im sd
  have b : (shift i:ℝ)=(shift j:ℝ) := by dsimp only at g; linarith only [g]
  have bs : shift i=shift j := by exact_mod_cast b
  exact Prod.ext (signed_injective bs) (Prod.ext (signed_injective re) (signed_injective im))

def projectedWidth (e s : ℤ√5209) (b : ℤ) (n : ℕ) : ℕ :=
  Int.toNat (((e^n*s).re - b)/5209)

private theorem embedding_star_of_unit (e : ℤ√5209) (norm : e.norm=1) (hU : 1<embedding e) :
    embedding (star e)=1/embedding e := by
  have ep := (zero_lt_one.trans hU).ne'
  apply (eq_div_iff ep).mpr
  have one : e*star e=1 := by rw [← Zsqrtd.norm_eq_mul_conj,norm]; norm_num
  have em := congrArg embedding one
  rw [map_mul,map_one] at em
  simpa only [mul_comm] using em

theorem expanded_width (e s : ℤ√5209) (b : ℤ) (norm : e.norm=1)
    (hU : 1<embedding e) (n : ℕ) :
    width (embedding e) (embedding s) (embedding (star s)) (2*(b:ℝ)) n =
      2*(((e^n*s).re:ℝ)-(b:ℝ)) := by
  have emb : embedding (e^n*s) = (embedding e)^n * embedding s := by rw [map_mul,map_pow]
  have conj : embedding (star (e^n*s)) = embedding (star s)/(embedding e)^n := by
    rw [star_mul,star_pow,map_mul,map_pow,embedding_star_of_unit e norm hU,div_pow,one_pow]
    ring
  have sum : embedding (e^n*s)+embedding (star (e^n*s)) = 2*((e^n*s).re:ℝ) := by
    simp only [embedding_eq,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg]
    ring
  unfold width
  rw [emb,conj] at sum
  linarith only [sum]

theorem projected_formula {u v : ℤ} (uc : modulus ∣ u-1) (vc : modulus ∣ v)
    (s : ℤ√5209) (b d : ℤ) (frame : EvenFrame b d s.re s.im)
    (range : 1 ≤ embedding s ∧ embedding s < embedding (⟨u,v⟩ : ℤ√5209))
    (norm : (⟨u,v⟩ : ℤ√5209).norm=1)
    (hU : 1 < embedding (⟨u,v⟩ : ℤ√5209)) :
    let e : ℤ√5209 := ⟨u,v⟩
    ∃ N : ℕ, ∀ n ≥ N, (projectedWidth e s b n:ℝ)*10418 =
      width (embedding e) (embedding s) (embedding (star s)) (2*(b:ℝ)) n := by
  let e : ℤ√5209 := ⟨u,v⟩
  change ∃ N : ℕ, ∀ n ≥ N, (projectedWidth e s b n:ℝ)*10418 =
    width (embedding e) (embedding s) (embedding (star s)) (2*(b:ℝ)) n
  obtain ⟨N,growth⟩ := tail_growth hU range (embedding (star s)) (2*(b:ℝ))
  obtain ⟨lo,_,lop,_,_,bounds⟩ := growth N le_rfl
  refine ⟨N,fun n hn => ?_⟩
  have wp : 0 < width (embedding e) (embedding s) (embedding (star s)) (2*(b:ℝ)) n := by
    have lp := (bounds (n-N)).1
    rw [Nat.sub_add_cancel hn] at lp
    exact (mul_pos lop (pow_pos (zero_lt_one.trans hU) _)).trans_le lp
  have framed : EvenFrame b d (e^n*s).re (e^n*s).im := (even_frame_at_index uc vc s b d n).mpr frame
  obtain ⟨w,a,x,y,ew,ea,ex,ey,z,_,_,_⟩ := framed
  have zR : ((e^n*s).re:ℝ) = 5209*(w:ℝ)+(b:ℝ) := by exact_mod_cast z
  have exp := expanded_width e s b norm hU n
  rw [zR] at exp
  have positive : 0 ≤ (w:ℝ) := by linarith only [wp,exp]
  have hInt : 0 ≤ w := by exact_mod_cast positive
  have denom : ((e^n*s).re-b)/5209=w := by omega
  have castW : (w.toNat:ℝ)=(w:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hInt
  unfold projectedWidth
  rw [denom,castW,exp]
  ring

end PEqualNP.Outside.L_lib_2574.PellProjection

namespace PEqualNP.Outside.L_lib_2574
open OrbitFrame PellProjection

noncomputable def framePass (unit seed : ℤ√5209) (b d : ℤ) (L pay : ℝ) (n : ℕ) : Prop :=
  let N := (seed.norm:ℝ)
  let t := embedding (star seed)/(embedding unit)^n
  let h := cornerBase N b d+t*(t-4*b)/(3072*Real.sqrt 5209)
  EvenFrame b d seed.re seed.im ∧ h ≤ L ∧ h+cornerGap N b d ≤ L+pay

theorem pass_eventual (unit seed : ℤ√5209) (b d : ℤ) (L pay : ℝ) (hU : 1 < embedding unit) :
    ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, framePass unit seed b d L pay n ↔ flag := by
  obtain ⟨N,F,h⟩ := corner_bounds_eventual hU (cornerBase seed.norm b d) b (embedding (star seed))
    L (cornerGap seed.norm b d) pay
  exact ⟨N,EvenFrame b d seed.re seed.im ∧ F,fun n hn => and_congr_right (fun _ => h n hn)⟩

theorem orbit_coordinates (e s : ℤ√5209) (h : e.norm=1) (g : 1<embedding e) (n : ℕ) :
    let p := e^n*s
    (p.re:ℝ)-Real.sqrt 5209*p.im = embedding (star s)/(embedding e)^n ∧ p.norm=s.norm := by
  intro p
  have exp := expanded_width e s 0 h g n
  simp only [Int.cast_zero,mul_zero,sub_zero,OrbitWidth.width] at exp
  have prod : embedding p=(embedding e)^n*embedding s := by dsimp [p]; rw [map_mul,map_pow]
  rw [embedding_eq] at prod
  change embedding s*(embedding e)^n+embedding (star s)/(embedding e)^n=2*(p.re:ℝ) at exp
  refine ⟨by nlinarith only [exp,prod],?_⟩
  change (Zsqrtd.normMonoidHom ((e^n)*s)) = s.norm
  rw [map_mul,map_pow]; change e.norm^n*s.norm=s.norm
  rw [h,one_pow,one_mul]

theorem pass_at_coordinates (unit : ℤ√5209) (hu : unit.norm=1) (hU : 1<embedding unit)
    (seed : ℤ√5209) (n : ℕ) (b d : ℤ) (L pay : ℝ) (S A X Y : ℤ)
    (zz : (unit^n*seed).re=5209*S+b) (ww : (unit^n*seed).im=75*S-4*Y)
    (bx : 384*X+148*Y-304*S=b) (da : 8*A-4*S+Y=d) :
    let p := (X:ℝ)*Y+(S-X)*(S:ℝ)/4
    let m := (A:ℝ)*(S-A)+(S-X:ℝ)*(S-Y)+(S-A:ℝ)*Y/4
    framePass unit seed b d L pay n ↔ EvenFrame b d seed.re seed.im ∧
      Mesh.density*(S:ℝ)^2-L ≤ p ∧ Mesh.density*(S:ℝ)^2-L-pay ≤ m := by
  intro p m
  let pt := unit^n*seed
  obtain ⟨Tc,N⟩ := orbit_coordinates unit seed hu hU n
  have Nm : (pt.re:ℝ)^2-5209*(pt.im:ℝ)^2 = (seed.norm:ℝ) := by
    rw [←N]; dsimp only [Zsqrtd.norm]; push_cast; ring
  obtain ⟨j,gap⟩ := deficit_identity (s:=(S:ℝ)) (a:=(A:ℝ)) (x:=(X:ℝ)) (y:=(Y:ℝ))
    (z:=(pt.re:ℝ)) (w:=(pt.im:ℝ)) (b:=(b:ℝ)) (d:=(d:ℝ)) (N:=(seed.norm:ℝ))
    (by exact_mod_cast zz) (by exact_mod_cast ww) (by exact_mod_cast bx) (by exact_mod_cast da) Nm
  change p-m=cornerGap seed.norm b d at j
  change Mesh.density*(S:ℝ)^2-p = cornerBase seed.norm b d+_*(_-4*b)/(3072*Real.sqrt 5209) at gap
  change (pt.re:ℝ)-Real.sqrt 5209*pt.im=_ at Tc
  rw [Tc] at gap
  dsimp only [framePass]
  apply and_congr_right; intro _
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b,gap,j]

theorem frame_record_good {u v : ℤ} (uc : modulus ∣ u-1) (vc : modulus ∣ v)
    (seed : ℤ√5209) (b d : ℤ) (t z : ℕ) (ht : 2≤t) (L : ℝ)
    (unit : ℤ√5209) (eu : unit=⟨u,v⟩) (norm : unit.norm=1) (hU : 1<embedding unit)
    (range : 1≤embedding seed ∧ embedding seed<embedding unit) :
    ∃ N : ℕ, ∀ n ≥ N, framePass unit seed b d L (1/((2*t+z-3:ℕ):ℝ)) n →
      Mesh.goodWidth (projectedWidth unit seed b n) t z L := by
  obtain ⟨N,step⟩ := OrbitWidth.tail_growth hU range (embedding (star seed)) (2*(b:ℝ))
  obtain ⟨lo,hi,lop,_,_,bd⟩ := step N le_rfl
  let C := 1000*(|(b:ℝ)|+|(d:ℝ)|+|embedding (star seed)|+1)
  have cp : 0<C := by dsimp [C]; positivity
  obtain ⟨M,large⟩ := pow_unbounded_of_one_lt (10418*C/lo) hU
  refine ⟨M+N,?_⟩
  intro n hn ok
  let pt := unit^n*seed
  have even0 := ok.1
  subst unit
  obtain ⟨s,a,x,y,es,ea,ex,ey,zz,ww,bx,da⟩ := (even_frame_at_index uc vc seed b d n).mpr even0
  have Sc : (pt.re:ℝ)=5209*(s:ℝ)+(b:ℝ) := by exact_mod_cast zz
  have form := expanded_width _ seed b norm hU n
  change _=2*((pt.re:ℝ)-(b:ℝ)) at form
  rw [Sc] at form
  have lb := (bd (n-N)).1
  rw [Nat.sub_add_cancel (by omega : N≤n)] at lb
  have big : C ≤ (s:ℝ) := by
    have l := (div_lt_iff₀ lop).mp (large.trans_le (pow_le_pow_right₀ hU.le (by omega : M ≤ n-N)))
    linarith only [lb,l,form]
  have s0 : 0 ≤ s := by exact_mod_cast (show 0 ≤ (s:ℝ) by linarith only [big,cp])
  let S := s.toNat
  have castS : (S:ℤ)=s := Int.toNat_of_nonneg s0
  have sR : (S:ℝ)=(s:ℝ) := by exact_mod_cast castS
  have proj : projectedWidth ⟨u,v⟩ seed b n=S := by
    unfold projectedWidth
    change ((pt.re-b)/5209).toNat=S
    have sd : (pt.re-b)/5209=s := by change pt.re=5209*s+b at zz; omega
    rw [sd]
  obtain ⟨_,p,m⟩ := (pass_at_coordinates _ norm hU seed n b d L _ s a x y zz ww bx da).mp ok
  have T := (orbit_coordinates (⟨u,v⟩ : ℤ√5209) seed norm hU n).1
  change (pt.re:ℝ)-Real.sqrt 5209*pt.im = _ at T
  have Tsmall : |(pt.re:ℝ)-Real.sqrt 5209*pt.im| ≤ |embedding (star seed)| := by
    rw [T,abs_div,abs_of_pos (pow_pos (zero_lt_one.trans hU) n)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hU.le)
  rw [proj]
  apply good_of_decoded (Z:=pt.re) (W:=pt.im) (b:=b) (d:=d) ht (castS ▸ es) ea ex ey
    (castS ▸ zz) (castS ▸ ww) (castS ▸ bx) (castS ▸ da)
  · rw [sR]; dsimp [C] at big; linarith only [Tsmall,big]
  · rwa [sR]
  · rwa [sR]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574
open OrbitFrame PellProjection
open PEqualNP.Outside.L_lib_2574.Geometry (polInitial)

theorem frame_record_cover (orient : orientedBox polInitial) {u v : ℤ}
    (uc : modulus ∣ u-1) (vc : modulus ∣ v) (unit : ℤ√5209) (eu : unit=⟨u,v⟩)
    (hu : unit.norm=1) (hU : 1<embedding unit) (t z : ℕ) (ht : 2≤t) (L : ℝ) (lp : 0≤L) :
    ∃ A B D E : ℕ, ∀ S ≥ E, Mesh.goodWidth S t z L →
      ∃ b : ℤ, ∃ seed : ℤ√5209, ∃ n : ℕ, ∃ d : ℤ, |b|≤(A:ℤ) ∧ |seed.re|≤(B:ℤ) ∧
        |seed.im|≤(B:ℤ) ∧ |d|≤(D:ℤ) ∧ (1≤embedding seed ∧ embedding seed<embedding unit) ∧
        projectedWidth unit seed b n=S ∧ framePass unit seed b d L (1/((2*t+z-3:ℕ):ℝ)) n := by
  let E := max 1 L+1
  have ep : 1≤E := by dsimp only [E]; linarith only [le_max_left (1:ℝ) L]
  let C := 3840*E+8*Real.sqrt 5209*Real.sqrt E
  let K := 10419*(3840*E)
  have kp : 0≤K := by dsimp [K]; linarith only [ep]
  obtain ⟨N,physical⟩ := actual_corners orient t z ht L lp
  obtain ⟨B,cover⟩ := bounded_seeds unit (star unit)
    (by rw [←Zsqrtd.norm_eq_mul_conj,hu]; norm_num) ((Zsqrtd.norm_conj _).trans hu) hU K kp
  obtain ⟨A,hA⟩ := exists_nat_gt C
  obtain ⟨D,hD⟩ := exists_nat_gt (8*(3*E+1))
  obtain ⟨H,hH⟩ := exists_nat_gt (2*C+1)
  refine ⟨A,B,D,N+H+1,?_⟩
  intro S hS good
  obtain ⟨a,x,y,f⟩ := physical S (by omega) good
  let b : ℤ := 384*x+148*y-304*S
  let d : ℤ := 8*a-4*S+y
  let pt : ℤ√5209 := ⟨5209*(S:ℤ)+b,75*(S:ℤ)-4*y⟩
  have ec : (H:ℝ) ≤ S := by exact_mod_cast (show H≤S by omega)
  have sp : 0 < (S:ℝ) := by exact_mod_cast (show 0<S by omega)
  have e0 : 0 ≤ E := by linarith
  have dy : |(y:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.anaHeight*S| ≤ 2*Real.sqrt E := by
    apply le_of_sq_le_sq _ (by positivity); rw [sq_abs,mul_pow,Real.sq_sqrt e0]
    change ((y:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.locHeight*S)^2 ≤ 2^2*E
    have hh : ((y:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.locHeight*S)^2 ≤ E := f.height
    linarith only [ep,hh]
  have dx : |(x:ℝ)-PEqualNP.Outside.L_lib_2574.Geometry.MeshFrequency.line S y| ≤ 10*E/S :=
    f.tangent.trans (div_le_div_of_nonneg_right (by linarith only [ep] : 5*E≤10*E) sp.le)
  obtain ⟨br,pr,nr⟩ := strip_envelope ep dy dx (by dsimp only [C] at hH; linarith only [hH,ec])
  have ab : |b| ≤ (A:ℤ) := by
    have r : |(b:ℝ)| ≤ C := by dsimp only [b,C]; push_cast; exact br
    exact_mod_cast r.trans hA.le
  have aa : ((a:ℝ)-((S:ℝ)/2-(y:ℝ)/8))^2 ≤ 3*E := f.offset
  have da : |(d:ℝ)| ≤ 8*(3*E+1) := by
    have x : (d:ℝ)=8*((a:ℝ)-((S:ℝ)/2-(y:ℝ)/8)) := by dsimp [d]; push_cast; ring
    rw [x,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply abs_le.mpr
    constructor <;> nlinarith only [aa,sq_nonneg (((a:ℝ)-((S:ℝ)/2-(y:ℝ)/8))+1/2),
      sq_nonneg (((a:ℝ)-((S:ℝ)/2-(y:ℝ)/8))-1/2)]
  have dd : |d| ≤ (D:ℤ) := by exact_mod_cast da.trans hD.le
  have big : 1≤embedding pt := by rw [embedding_eq]; dsimp [pt,b]; push_cast; nlinarith only [pr]
  have nk : |(pt.norm:ℝ)| ≤ K := by
    dsimp [pt,b,Zsqrtd.norm,K]; push_cast; convert nr using 1; ring_nf
  obtain ⟨seed,n,re,im,lo,hi,_,recon⟩ := cover pt big nk
  have zz : (unit^n*seed).re=5209*(S:ℤ)+b := by rw [←recon]
  have ww : (unit^n*seed).im=75*(S:ℤ)-4*y := by rw [←recon]
  have fra : EvenFrame b d (unit^n*seed).re (unit^n*seed).im :=
    ⟨S,a,x,y,f.evenS,f.evenA,f.evenX,f.evenY,zz,ww,rfl,rfl⟩
  have even0 : EvenFrame b d seed.re seed.im := by
    subst unit; exact (even_frame_at_index uc vc seed b d n).mp fra
  have pass := (pass_at_coordinates unit hu hU seed n b d L (1/((2*t+z-3:ℕ):ℝ)) (S:ℤ) a x y zz ww rfl rfl).mpr
    ⟨even0,by exact_mod_cast f.lowerP,by exact_mod_cast f.lowerM⟩
  refine ⟨b,seed,n,d,ab,re,im,dd,⟨lo,hi⟩,?_,pass⟩
  dsimp only [projectedWidth]
  rw [show ((unit^n*seed).re-b)/5209=(S:ℤ) by omega,Int.toNat_natCast]

end PEqualNP.Outside.L_lib_2574

namespace PEqualNP.Outside.L_lib_2574.PellProjection

open OrbitFrame OrbitFamily
open Finset

def normalized {A B : ℕ} (e : ℤ√5209) (i : Box A B) : Prop :=
  1 ≤ embedding (seed i) ∧ embedding (seed i) < embedding e

theorem count_projected_orbits {A B : ℕ} {D : Type} [Fintype D]
    (e : ℤ√5209) (norm : e.norm=1) (hU : 1 < embedding e)
    (uc : modulus ∣ e.re-1) (vc : modulus ∣ e.im)
    (good : ℕ → Prop) (offset : D → ℤ) (pass : Box A B → D → ℕ → Prop)
    (frame : ∀ i d n, pass i d n → EvenFrame (shift i) (offset d) (seed i).re (seed i).im)
    (stable : ∀ i d, ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, pass i d n ↔ flag)
    (cover : ∃ E : ℕ, ∀ x ≥ E, good x → ∃ i d n, normalized e i ∧ pass i d n ∧
      projectedWidth e (seed i) (shift i) n=x)
    (certain : ∀ i d, normalized e i → ∃ N : ℕ, ∀ n ≥ N, pass i d n →
      good (projectedWidth e (seed i) (shift i) n))
    (trigger : Prop) (positive : trigger → ∀ E : ℕ, ∃ x ≥ E, good x) :
    letI : DecidablePred good := Classical.decPred _
    ∃ m : ℕ, (trigger → 0 < m) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.range (X+1)).filter good).card:ℝ) -
        (m:ℝ)*Real.log (X:ℝ)/Real.log (embedding e)| ≤ C := by
  classical
  let I := Box A B
  let ray (i : I) := projectedWidth e (seed i) (shift i)
  let ok (i : I) (n : ℕ) := ∃ d, normalized e i ∧ pass i d n
  have status (i : I) : ∃ N : ℕ, ∃ flag : Prop, ∀ n ≥ N, ok i n ↔ flag := by
    apply finite_eventual_disjunction
    intro d
    obtain ⟨N,s,ev⟩ := stable i d
    exact ⟨N,normalized e i ∧ s,fun n hn => and_congr Iff.rfl (ev n hn)⟩
  choose bound accepted eqv using status
  have facts (i : I) (hi : accepted i) : normalized e i ∧
      ∃ d, EvenFrame (shift i) (offset d) (seed i).re (seed i).im := by
    obtain ⟨d,h,p⟩ := (eqv i (bound i) le_rfl).mpr hi
    exact ⟨h,d,frame i d _ p⟩
  have eventualFormula (i : I) (hi : accepted i) :
      ∃ N : ℕ, ∀ n ≥ N, (ray i n:ℝ)*10418 =
        OrbitWidth.width (embedding e) (embedding (seed i)) (embedding (star (seed i))) (2*(shift i:ℝ)) n := by
    obtain ⟨h,d,decoded⟩ := facts i hi
    exact projected_formula uc vc (seed i) (shift i) (offset d) decoded h norm hU
  have enough (i : I) (d : D) :
      ∃ N : ℕ, ∀ n ≥ N, normalized e i → pass i d n → good (ray i n) := by
    by_cases h : normalized e i
    · obtain ⟨N,ev⟩ := certain i d h
      exact ⟨N,fun n hn _ pass => ev n hn pass⟩
    · exact ⟨0,fun _ _ yes => (h yes).elim⟩
  choose sufficientAt sufficientProof using enough
  have eventualGood (i : I) (hi : accepted i) : ∃ N : ℕ, ∀ n ≥ N, good (ray i n) := by
    let T := (univ : Finset D).sup (sufficientAt i)
    refine ⟨max (bound i) T,fun n hn => ?_⟩
    obtain ⟨d,h,ps⟩ := (eqv i n ((le_max_left _ _).trans hn)).mpr hi
    have hT : sufficientAt i d ≤ T := Finset.le_sup (f:=sufficientAt i) (mem_univ d)
    exact sufficientProof i d n (hT.trans ((le_max_right _ _).trans hn)) h ps
  have necessary : ∃ E : ℕ, ∀ x ≥ E, good x → ∃ i n, accepted i ∧ ray i n=x := by
    obtain ⟨E,ev⟩ := cover
    let K := (univ : Finset I).sup bound
    let small := (univ : Finset I).biUnion (fun i => (Finset.range K).image (ray i))
    refine ⟨max E (small.sup id+1),fun x hx hxg => ?_⟩
    obtain ⟨i,d,n,fit,pass,eq⟩ := ev x ((le_max_left _ _).trans hx) hxg
    have large : K≤n := by
      by_contra! hn
      have hs : x∈small := mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨n,mem_range.mpr hn,eq⟩⟩
      have bound : x ≤ small.sup id := Finset.le_sup (f:=id) hs
      have upper := (le_max_right E (small.sup id+1)).trans hx
      omega
    have bi : bound i ≤ K := Finset.le_sup (f:=bound) (mem_univ i)
    exact ⟨i,n,(eqv i n (bi.trans large)).mp ⟨d,fit,pass⟩,eq⟩
  exact count_accepted_orbits good accepted ray (fun i => embedding (seed i))
    (fun i => embedding (star (seed i))) (fun i => 2*(shift i:ℝ)) (embedding e) 10418
    hU (by norm_num) (fun i hi => (facts i hi).1)
    (fun _ _ _ _ eq => record_parameters_injective eq)
    eventualFormula necessary eventualGood trigger positive

end PEqualNP.Outside.L_lib_2574.PellProjection

namespace PEqualNP.Outside.L_lib_2574

open PellProjection
open PEqualNP.Outside.L_lib_2574.Geometry (polInitial)

private theorem orbit_grows {u v : ℤ} (hu : 1 < u) (hv : 0 < v) (n : ℕ) :
    14522732+(n:ℤ) ≤ (orbit u v n).1 ∧ 0 < (orbit u v n).2 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
    simp only [orbit]
    generalize eq : orbit u v n = p at ih ⊢
    obtain ⟨x,y⟩ := p
    obtain ⟨bound,py⟩ := ih
    dsimp only at bound py ⊢
    have px : 1 ≤ x := by omega
    have up : 2 ≤ u := by omega
    constructor
    · push_cast
      nlinarith only [bound,mul_nonneg (show 0 ≤ u-2 by omega)
        (show 0 ≤ x-1 by omega),mul_nonneg hv.le py.le,up,px]
    · positivity

private theorem good_unbounded (t z : ℕ) (ht : 2≤t) (L : ℝ) (hL : 1/16≤L)
    (E : ℕ) : ∃ S ≥ E, Mesh.goodWidth S t z L := by
  obtain ⟨u,v,hu,hv,_,h⟩ := good_orbit
  let n := 5209*E
  obtain ⟨S,_,freq,good⟩ := h n
  have low := (orbit_grows hu hv n).1
  rw [freq] at low
  refine ⟨S,?_,good t z ht L hL⟩
  dsimp [n] at low
  omega

theorem accepted_mesh_count (orient : orientedBox polInitial) {u v : ℤ}
    (uc : modulus ∣ u-1) (vc : modulus ∣ v) (unit : ℤ√5209) (eu : unit=⟨u,v⟩)
    (norm : unit.norm=1) (hU : 1 < embedding unit) (t z : ℕ) (ht : 2≤t) (L : ℝ) (lp : 0≤L) :
    letI : DecidablePred (fun S => Mesh.goodWidth S t z L) := Classical.decPred _
    ∃ m : ℕ, (1/16 ≤ L → 0 < m) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 3 X).filter (fun S => Mesh.goodWidth S t z L)).card:ℝ) -
          (m:ℝ)*Real.log (X:ℝ)/Real.log (embedding unit)| ≤ C := by
  classical
  subst unit
  let e : ℤ√5209 := ⟨u,v⟩
  let good (s : ℕ) := Mesh.goodWidth s t z L
  let pay := (1:ℝ)/((2*t+z-3:ℕ):ℝ)
  obtain ⟨A,B,D,E,actual⟩ := frame_record_cover orient uc vc e rfl norm hU t z ht L lp
  let offset (d : Fin (2*D+1)) := signed d
  let pass (i : Box A B) (d : Fin (2*D+1)) (n : ℕ) := framePass e (seed i) (shift i) (offset d) L pay n
  have cover : ∃ E : ℕ, ∀ x ≥ E, good x → ∃ i d n, normalized e i ∧ pass i d n ∧
      projectedWidth e (seed i) (shift i) n=x := by
    refine ⟨E,fun x hx hxg => ?_⟩
    obtain ⟨b,s,n,d,hb,hs,hi,hd,hN,eq,f⟩ := actual x hx hxg
    obtain ⟨i,ib,is⟩ := record_exists b s hb hs hi
    have hdd := abs_le.mp hd
    let j : Fin (2*D+1) := ⟨(d+D).toNat,by omega⟩
    have eqj : offset j=d := by
      change (((d+D).toNat:ℕ):ℤ)-D=d
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    refine ⟨i,j,n,?_,?_,?_⟩
    · simpa only [normalized,is] using hN
    · change framePass e (seed i) (shift i) (offset j) L pay n
      rw [is,ib,eqj]
      exact f
    · simpa only [is,ib] using eq
  obtain ⟨m,mp,C,Cp,estimate⟩ := count_projected_orbits e norm hU uc vc good offset pass
    (fun i d n h => h.1)
    (fun i d => pass_eventual e (seed i) (shift i) (offset d) L pay hU)
    cover
    (fun i d rn => frame_record_good uc vc (seed i) (shift i) (offset d) t z ht L e rfl norm hU rn)
    (1/16≤L) (good_unbounded t z ht L)
  refine ⟨m,mp,C+3,by linarith,fun X hX => ?_⟩
  let small := (Finset.Icc 3 X).filter good
  let full := (Finset.range (X+1)).filter good
  have inside : small ⊆ full := by
    intro x hx
    have hit := Finset.mem_filter.mp hx
    have bound := (Finset.mem_Icc.mp hit.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hit.2⟩
  have outside : full ⊆ small ∪ Finset.range 3 := by
    intro x hx
    obtain ⟨le,g⟩ := Finset.mem_filter.mp hx
    have leX := Finset.mem_range.mp le
    by_cases low : 3 ≤ x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low,by omega⟩,g⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have ge : (small.card:ℝ) ≤ (full.card:ℝ) := by exact_mod_cast Finset.card_le_card inside
  have le : (full.card:ℝ) ≤ (small.card:ℝ)+3 := by
    exact_mod_cast (Finset.card_le_card outside).trans (by simpa using Finset.card_union_le small (Finset.range 3))
  have diff : |(small.card:ℝ)-(full.card:ℝ)| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (abs_sub_le _ (full.card:ℝ) _).trans (by linarith only [diff,estimate X hX])

end PEqualNP.Outside.L_lib_2574

open PEqualNP.Outside.L_lib_2574 in
theorem PEqualNP.Outside.L_lib_2574 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
 (∃ u v : Nat, 0 < v ∧ u^2 = 1+5209*v^2 ∧
   let unitValue : ℝ := (u : ℝ)+(v : ℝ)*Real.sqrt 5209
   ∀ t z : Nat, 2 ≤ t → ∀ L : ℝ, 0 ≤ L →
     let r := 2*t+z-3
     ∃ m : Nat, ((1/16 : ℝ) ≤ L → 0 < m) ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
       ∀ X : Nat, 1 ≤ X →
         let good := (Finset.Icc 3 X).filter (fun S =>
           (Q S t z : ℝ) ≤ 4+(r : ℝ)*(((S : ℝ)-1)^2-density*(S : ℝ)^2+L))
         |(good.card : ℝ)-(m : ℝ)*Real.log (X : ℝ)/Real.log unitValue| ≤ C₀)) := by
  classical
  refine ⟨Mesh.budget,fun _ hb => Mesh.physicalBudget hb,?_⟩
  obtain ⟨u,v,hu,hv,hp,uc,vc⟩ := preserving_unit
  let U := u.toNat
  let V := v.toNat
  have uI : (U:ℤ)=u := Int.toNat_of_nonneg (by omega)
  have vI : (V:ℤ)=v := Int.toNat_of_nonneg (by omega)
  have pell : (U:ℤ)^2=1+5209*(V:ℤ)^2 := by rw [uI,vI]; linarith only [hp]
  have vp : 0<V := by omega
  refine ⟨U,V,vp,by exact_mod_cast pell,?_⟩
  let unit : ℤ√5209 := ⟨u,v⟩
  have norm : unit.norm=1 := by dsimp [unit,Zsqrtd.norm]; linear_combination hp
  have ur : (1:ℝ)<u := by exact_mod_cast hu
  have vr : (0:ℝ)<v := by exact_mod_cast hv
  have growth : 1<embedding unit := by
    change 1<(u:ℝ)+(v:ℝ)*Real.sqrt 5209
    linarith only [ur,mul_pos vr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5209))]
  have unitR : (U:ℝ)+(V:ℝ)*Real.sqrt 5209 = embedding unit := by
    change _=(u:ℝ)+(v:ℝ)*Real.sqrt 5209
    rw [show (U:ℝ)=(u:ℝ) by exact_mod_cast uI,show (V:ℝ)=(v:ℝ) by exact_mod_cast vI]
  dsimp only
  intro t z ht L lp
  rw [unitR]
  exact accepted_mesh_count root_orientation uc vc unit rfl norm growth t z ht L lp
