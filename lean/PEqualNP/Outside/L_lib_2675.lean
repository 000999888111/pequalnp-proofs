import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2675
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

namespace Grid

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

theorem unitRev {n : Nat} (t : Fin n) : unitPos t.rev=1-unitPos t := by
  have h : (t.rev.val : ℚ)+(t.val : ℚ)+1=n := by
    exact_mod_cast (show t.rev.val+t.val+1=n by change n-(t.val+1)+t.val+1=n; have := t.isLt; omega)
  change (((n-(t.val+1) : Nat) : ℚ)+(t.val:ℚ)+1) = n at h
  dsimp [unitPos]; field_simp; linarith

end Grid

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

def cell {n} (x : T) (hx : x∈board n) : Cell n :=
  let u := Finset.mem_product.mp hx
  (⟨x.1-1,by have := Finset.mem_Icc.mp u.1; omega⟩,
   ⟨x.2-1,by have := Finset.mem_Icc.mp u.2; omega⟩)

def lower {n} (d : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → y∈d → x∈d
def upper {n} (u : Finset (Cell n)) := ∀ ⦃x y⦄, x≤y → x∈u → y∈u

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

end Geom
namespace Geom
open Grid

def pos (n : Nat) (v : T) : PolPt := ((v.1:ℚ)/(n+1:ℚ),(v.2:ℚ)/(n+1:ℚ))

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
  let zero : Fin (b+1) := ⟨0, by omega⟩
  let one : Fin (b+1) := ⟨1, by omega⟩
  let site (xs : List Bool) : Site b :=
    match xs.length with
    | 0 => (zero, zero)
    | 1 => (zero, one)
    | _ => (one, zero)
  have nd (y : Fin 3 → Bool) : (List.ofFn (Leaf.query site y)).Nodup := by
    have reads (f : Fin 3 → Site b) : List.ofFn f=[f 0,f 1,f 2] := rfl
    rw [reads]
    simp [Leaf.query,site,zero,one]
  let R := Leaf.recover (small b) (large b) bAt fAt t z
  have ex : ∃ q, R q := by
    refine ⟨4+(2*t+z-3)*Fintype.card (Site b),?_⟩
    apply Leaf.recoverUpper _ _ smallest largest bAt fAt sepAt _ _ _ ht site nd
    intro y _
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) _
  have table : ∃ v : ℕ, ∀ q, canRead b t z q (idealsDrawn b) ↔ v≤q :=
    ⟨Nat.find ex,fun q => (mesh_recover b t z q).trans ⟨Nat.find_min' ex,
      fun bound => Leaf.recover_mono (Nat.find_spec ex) bound⟩⟩
  simpa only [budget,Nat.add_sub_cancel,dite_eq_left table] using table.choose_spec q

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

namespace Leaf
end Leaf

namespace Mesh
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

namespace MidRigid
open Filter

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
theorem pointGrid {n : ℕ} (q : Cell n) :
    point ((n:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)=coords q := by
  simp [point,coords,unitPos]

theorem rootGrid {n : ℕ} (a : Fin n) : rootPt ((n:ℤ)+1) ((a.val:ℤ)+1)=coords (a,a.rev) := by
  unfold coords rootPt
  rw [unitRev]
  simp [unitPos]
end Grid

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

end Pell2608
namespace MidRigid
noncomputable def pArea (S X Y : ℤ) : ℝ := (X:ℝ)*Y+((S:ℝ)-X)*S/4
noncomputable def fArea (S A X Y : ℤ) : ℝ := (A:ℝ)*(S-A)+((S:ℝ)-X)*(S-Y)+((S:ℝ)-A)*Y/4
end MidRigid
namespace Price2675

theorem layoutBudget {b t z : ℕ} (hb : 0<b) (ht : 2≤t) {E : ℝ}
    (p : AnaLayout (b+1+1)) (hc : AnaCounts p E) :
    (Mesh.budget (b+2) t z:ℝ) ≤ 4+((2*t+z-3:ℕ):ℝ)*
      (((b:ℝ)+1)^2-polCubic anaHeight*((b:ℝ)+2)^2+E) := by
  obtain ⟨site,hs⟩ := anaPolicySites (by omega : 2≤b+1) p hc
  let r := 2*t+z-3
  let W := ((b:ℝ)+1)^2-polCubic anaHeight*((b:ℝ)+2)^2+E
  let U := 4+(r:ℝ)*W
  have price (y : Fin 3 → Bool) : ((4+r*(Leaf.uncertain site y).card:ℕ):ℝ) ≤ U := by
    change _ ≤ 4+(r:ℝ)*W
    push_cast
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
    have e := (hs y).2
    simpa only [W,Leaf.uncertain,anaC,polCubic,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      show (b:ℝ)+1+1=(b:ℝ)+2 by ring] using e
  have u0 : 0≤U := (Nat.cast_nonneg _).trans (price (fun _ => false))
  have least : Mesh.budget (b+2) t z ≤ ⌊U⌋₊ := by
    apply (Mesh.budgetSpec hb ht _).mp
    apply (Mesh.mesh_recover ..).mpr
    apply Leaf.recoverUpper (Mesh.small b) (Mesh.large b) Mesh.smallest Mesh.largest
      Mesh.bAt Mesh.fAt Mesh.sepAt t z _ ht site (fun y => (hs y).1)
    intro y _
    exact (Nat.le_floor_iff u0).mpr (price y)
  exact ((Nat.cast_le (α:=ℝ)).mpr least).trans (Nat.floor_le u0)

theorem benchmark {b t z : ℕ} (large : 1000000000000000000 ≤ b+2) (ht : 2≤t) :
    polCubic anaHeight*((b:ℝ)+2)^2 - 6501*((b:ℝ)+2)^(2/3:ℝ) ≤
      (Pell2608.targetCount (b+1) (2*t+z-3) (Mesh.budget (b+2) t z):ℝ) := by
  let r := 2*t+z-3
  let q := Mesh.budget (b+2) t z
  let S : ℝ := (b:ℝ)+2
  let H := S^(2/3:ℝ)
  obtain ⟨layout,hp⟩ := anaUniformLayout (b+2) large
  have bu := layoutBudget (t:=t) (z:=z) (by omega : 0<b) ht layout hp
  have castS : ((b+2:ℕ):ℝ)=S := by dsimp [S]; push_cast; rfl
  rw [castS] at bu
  change (q:ℝ) ≤ 4+(r:ℝ)*(((b:ℝ)+1)^2-polCubic anaHeight*S^2+6500*H) at bu
  have one : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have rp : (0:ℝ)<r := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (by dsimp [S]; linarith [Nat.cast_nonneg (α:=ℝ) b]) (by norm_num)
  have upper : ((q:ℝ)-3)/r ≤ ((b:ℝ)+1)^2-polCubic anaHeight*S^2+6500*H+1 := by
    apply (div_le_iff₀ rp).mpr
    nlinarith only [bu,one]
  have tgt := Nat.le_ceil (((b+1:ℕ):ℝ)^2-((q:ℝ)-3)/r)
  change _ ≤ (Pell2608.targetCount (b+1) r q:ℝ) at tgt
  push_cast at tgt
  change polCubic anaHeight*S^2-6501*H ≤ (Pell2608.targetCount (b+1) r q:ℝ)
  linarith only [tgt,upper,hH]

end Price2675

namespace Opening2675

def score (s X Y w₁ w₂ A : ℤ) : ℤ :=
  4*A*(s-A) + 4*(s-X)*(s-Y) + (s-A)*Y + w₁*w₂ - |(s-A)*w₂+Y*w₁|

def penalty (s Y w₁ w₂ A : ℤ) : ℤ :=
  (8*A-4*s+Y)^2 + 16*|(s-A)*w₂+Y*w₁|

theorem penalty_nonneg (s Y w₁ w₂ A : ℤ) : 0 ≤ penalty s Y w₁ w₂ A := by
  unfold penalty
  positivity

theorem scores (s X Y w₁ w₂ A A' : ℤ) :
    16*(score s X Y w₁ w₂ A' - score s X Y w₁ w₂ A) =
    penalty s Y w₁ w₂ A - penalty s Y w₁ w₂ A' := by
  unfold score penalty
  ring

theorem score_rect {s X Y w₁ w₂ A a b : ℤ}
    (ha : 2*a = s+A+w₁) (hb : 2*b = Y+w₂) :
    score s X Y w₁ w₂ A =
      4*(A*(s-A)+(s-X)*(s-Y)+min ((a-A)*b) ((s-a)*(Y-b))) := by
  unfold score
  have f : 4*((a-A)*b) = (s-A+w₁)*(Y+w₂) := by
    calc
      _ = (2*a-2*A)*(2*b) := by ring
      _ = _ := by rw [ha, hb]; ring
  have g : 4*((s-a)*(Y-b)) = (s-A-w₁)*(Y-w₂) := by
    calc
      _ = (2*s-2*a)*(2*Y-2*b) := by ring
      _ = _ := by rw [ha, hb]; ring
  rcases le_total ((a-A)*b) ((s-a)*(Y-b)) with hl|hr
  · rw [min_eq_left hl, abs_of_nonpos (show (s-A)*w₂+Y*w₁ ≤ 0 by nlinarith)]
    nlinarith
  · rw [min_eq_right hr, abs_of_nonneg (show 0 ≤ (s-A)*w₂+Y*w₁ by nlinarith)]
    nlinarith

theorem local_clip (d L v : ℤ)
    (lo : d^2 + 16*|L| ≤ (d-16)^2 + 16*|L+2*v|)
    (hi : d^2 + 16*|L| ≤ (d+16)^2 + 16*|L-2*v|) :
    |d| ≤ |v| + 16 ∧ (|d-v| ≤ 16 ∨ |d+v| ≤ 16 ∨ (v ≠ 0 ∧ |L| ≤ 2*|v|)) := by
  have lo' : d ≤ 8+(|L+2*v|-|L|)/2 := by
    have h : 2*d ≤ 16 + (|L+2*v|-|L|) := by nlinarith only [lo]
    omega
  have hi' : -d ≤ 8+(|L-2*v|-|L|)/2 := by
    have h : -2*d ≤ 16 + (|L-2*v|-|L|) := by nlinarith only [hi]
    omega
  have le₁ : |L+2*v| ≤ |L|+2*|v| := by
    simpa [abs_mul] using abs_add_le L (2*v)
  have le₂ : |L-2*v| ≤ |L|+2*|v| := by
    simpa [sub_eq_add_neg, abs_mul] using abs_add_le L (-(2*v))
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  by_cases hv : v = 0
  · subst v
    simp at lo' hi' ⊢
    exact abs_le.mpr ⟨by omega, by omega⟩
  by_cases hsmall : |L| ≤ 2*|v|
  · exact Or.inr (Or.inr ⟨hv,hsmall⟩)
  have vl := neg_abs_le v
  have vr := le_abs_self v
  by_cases hp : 0 ≤ L
  · rw [abs_of_nonneg hp] at hsmall
    rw [abs_of_nonneg hp, abs_of_nonneg (show 0 ≤ L+2*v by omega)] at lo'
    rw [abs_of_nonneg hp, abs_of_nonneg (show 0 ≤ L-2*v by omega)] at hi'
    exact Or.inl (abs_le.mpr ⟨by omega, by omega⟩)
  · have hn : L ≤ 0 := by omega
    rw [abs_of_nonpos hn] at hsmall
    rw [abs_of_nonpos hn, abs_of_nonpos (show L+2*v ≤ 0 by omega)] at lo'
    rw [abs_of_nonpos hn, abs_of_nonpos (show L-2*v ≤ 0 by omega)] at hi'
    exact Or.inr (Or.inl (abs_le.mpr ⟨by omega, by omega⟩))

theorem clipped (s X Y w₁ w₂ A : ℤ) :
    ∃ A' : ℤ, (A'-A)%2 = 0 ∧ score s X Y w₁ w₂ A ≤ score s X Y w₁ w₂ A' ∧
      |8*A'-4*s+Y| ≤ |w₂|+16 ∧
      (|8*A'-4*s+Y-w₂| ≤ 16 ∨ |8*A'-4*s+Y+w₂| ≤ 16 ∨
        (w₂ ≠ 0 ∧ |(s-A')*w₂+Y*w₁| ≤ 2*|w₂|)) := by
  classical
  let p := penalty s Y w₁ w₂
  let F : ℕ → Prop := fun k => ∃ B : ℤ, (B-A)%2=0 ∧ p B = (k:ℤ)
  have exF : ∃ k, F k := ⟨(p A).toNat, A, by simp,
    (Int.toNat_of_nonneg (penalty_nonneg s Y w₁ w₂ A)).symm⟩
  obtain ⟨B, hB, hval⟩ := Nat.find_spec exF
  have least : ∀ C : ℤ, (C-A)%2=0 → p B ≤ p C := by
    intro C hc
    have eqC : ((p C).toNat:ℤ) = p C := Int.toNat_of_nonneg (penalty_nonneg s Y w₁ w₂ C)
    have h := Nat.find_min' exF (show F (p C).toNat from ⟨C,hc,eqC.symm⟩)
    omega
  have lo := least (B-2) (by omega)
  have hi := least (B+2) (by omega)
  dsimp [p,penalty] at lo hi
  let d := 8*B-4*s+Y
  let L := (s-B)*w₂+Y*w₁
  have lo' : d^2+16*|L| ≤ (d-16)^2+16*|L+2*w₂| := by
    rw [show d-16=8*(B-2)-4*s+Y by dsimp [d]; ring,
      show L+2*w₂=(s-(B-2))*w₂+Y*w₁ by dsimp [L]; ring]
    exact lo
  have hi' : d^2+16*|L| ≤ (d+16)^2+16*|L-2*w₂| := by
    rw [show d+16=8*(B+2)-4*s+Y by dsimp [d]; ring,
      show L-2*w₂=(s-(B+2))*w₂+Y*w₁ by dsimp [L]; ring]
    exact hi
  have start := least A (by simp)
  have rel := scores s X Y w₁ w₂ A B
  exact ⟨B,hB,by dsimp [p] at start; omega, local_clip d L w₂ lo' hi'⟩

theorem price_mono {r cells pp pm old newer : ℤ} (hr : 0 ≤ r) (hv : old ≤ newer) :
    3+max (max (r*(cells-pp)+1) (r*(cells-pm))) (r*(cells-newer)) ≤
      3+max (max (r*(cells-pp)+1) (r*(cells-pm))) (r*(cells-old)) := by
  have hh := mul_le_mul_of_nonneg_left (show cells-newer ≤ cells-old by omega) hr
  omega

theorem admissible {s X Y u₁ u₂ w₁ w₂ A i j a b : ℤ} (hs : 100 ≤ s)
    (hX : 48*s ≤ 100*X ∧ 100*X ≤ 55*s) (hY : 68*s ≤ 100*Y ∧ 100*Y ≤ 73*s)
    (hu₁ : 25*|u₁| ≤ s) (hu₂ : 25*|u₂| ≤ s)
    (hw₁ : 25*|w₁| ≤ s) (hw₂ : 25*|w₂| ≤ s)
    (hA : |8*A-4*s+Y| ≤ |w₂|+16)
    (hi : 2*i=s+X+u₁) (hj : 2*j=s+u₂) (ha : 2*a=s+A+w₁) (hb : 2*b=Y+w₂) :
    1 ≤ A ∧ 2*A ≤ s ∧ A < X ∧ X < Y ∧ s-A < Y ∧ Y < s ∧
    X < i ∧ i < s ∧ 0 < j ∧ j < Y ∧ X < a ∧ a < s ∧ 0 < b ∧ b < s-A := by
  have l₁ := neg_abs_le u₁
  have l₂ := neg_abs_le u₂
  have l₃ := neg_abs_le w₁
  have l₄ := neg_abs_le w₂
  have g₁ := le_abs_self u₁
  have g₂ := le_abs_self u₂
  have g₃ := le_abs_self w₁
  have g₄ := le_abs_self w₂
  rcases abs_le.mp hA with ⟨al,ar⟩
  rcases hX with ⟨xl,xr⟩
  rcases hY with ⟨yl,yr⟩
  repeat' apply And.intro
  all_goals omega

end Opening2675

namespace Opening2675

theorem reopen {s X Y u₁ u₂ w₁ w₂ A i j a b r : ℤ} (hr : 0 ≤ r)
    (hs : 100 ≤ s) (hX : 48*s ≤ 100*X ∧ 100*X ≤ 55*s)
    (hY : 68*s ≤ 100*Y ∧ 100*Y ≤ 73*s)
    (hu₁ : 25*|u₁| ≤ s) (hu₂ : 25*|u₂| ≤ s)
    (hw₁ : 25*|w₁| ≤ s) (hw₂ : 25*|w₂| ≤ s)
    (hi : 2*i=s+X+u₁) (hj : 2*j=s+u₂) (ha : 2*a=s+A+w₁) (hb : 2*b=Y+w₂) :
    ∃ C c : ℤ, 2*c = s+C+w₁ ∧
      (|8*C-4*s+Y-w₂| ≤ 16 ∨ |8*C-4*s+Y+w₂| ≤ 16 ∨
        (w₂ ≠ 0 ∧ |(s-C)*w₂+Y*w₁| ≤ 2*|w₂|)) ∧
      (1 ≤ C ∧ 2*C ≤ s ∧ C < X ∧ X < Y ∧ s-C < Y ∧ Y < s ∧
       X < i ∧ i < s ∧ 0 < j ∧ j < Y ∧ X < c ∧ c < s ∧ 0 < b ∧ b < s-C) ∧
      ∀ pure₁ pure₂ cells : ℤ,
       3+max (max (r*(cells-pure₁)+1) (r*(cells-pure₂)))
        (r*(cells-(C*(s-C)+(s-X)*(s-Y))-min ((c-C)*b) ((s-c)*(Y-b)))) ≤
       3+max (max (r*(cells-pure₁)+1) (r*(cells-pure₂)))
        (r*(cells-(A*(s-A)+(s-X)*(s-Y))-min ((a-A)*b) ((s-a)*(Y-b)))) := by
  obtain ⟨C,hC,sc,around,clip⟩ := clipped s X Y w₁ w₂ A
  let c := (s+C+w₁)/2
  have hc : 2*c=s+C+w₁ := by dsimp [c]; omega
  refine ⟨C,c,hc,clip,admissible hs hX hY hu₁ hu₂ hw₁ hw₂ around hi hj hc hb,?_⟩
  rw [score_rect ha hb,score_rect hc hb] at sc
  intro pure₁ pure₂ cells
  have lim := price_mono (cells:=cells) (pp:=pure₁) (pm:=pure₂) hr
    (show A*(s-A)+(s-X)*(s-Y)+min ((a-A)*b) ((s-a)*(Y-b)) ≤
      C*(s-C)+(s-X)*(s-Y)+min ((c-C)*b) ((s-c)*(Y-b)) by omega)
  simpa only [sub_add_eq_sub_sub] using lim

end Opening2675

namespace Opening2675

theorem coarseStrip {a x y x' y' B H : ℝ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (ha : |a| ≤ 2) (h₁ : |y'-y| ≤ B*H) (h₂ : |x'-x-a*(y'-y)| * H ≤ B) :
    |x'-x| ≤ 3*(B*H) := by
  have ne := mul_le_mul_of_nonneg_left hH (abs_nonneg (x'-x-a*(y'-y)))
  have ne' := mul_le_mul_of_nonneg_left hH hB
  have e := mul_le_mul ha h₁ (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
  rw [←abs_mul] at e
  have tri := abs_add_le (x'-x-a*(y'-y)) (a*(y'-y))
  rw [sub_add_cancel] at tri
  linarith

theorem coarse {s : ℤ} {B H h x θ ψ : ℝ} {q u w : ℤ×ℤ}
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hH : 1 ≤ H) (hsmall : 200*(B*H) ≤ s)
    (hr : 70/100 ≤ h ∧ h ≤ 71/100) (xr : 51/100 ≤ x ∧ x ≤ 53/100)
    (θr : |θ| ≤ 2) (ψr : |ψ| ≤ 2)
    (qw : |(q.2:ℝ)-h*s| ≤ B*H ∧ |(q.1:ℝ)-x*s-θ*((q.2:ℝ)-h*s)| * H ≤ B)
    (uw : |(u.2:ℝ)-0| ≤ B*H ∧ |(u.1:ℝ)-0-(x-1)*((u.2:ℝ)-0)| * H ≤ B)
    (ww : |(w.2:ℝ)-0| ≤ B*H ∧ |(w.1:ℝ)-0-ψ*((w.2:ℝ)-0)| * H ≤ B) :
    (48*s ≤ 100*q.1 ∧ 100*q.1 ≤ 55*s) ∧ (68*s ≤ 100*q.2 ∧ 100*q.2 ≤ 73*s) ∧
      25*|u.1| ≤ s ∧ 25*|u.2| ≤ s ∧ 25*|w.1| ≤ s ∧ 25*|w.2| ≤ s := by
  have s0 : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have hh := abs_le.mp qw.1
  have xx := abs_le.mp (coarseStrip hH hB θr qw.1 qw.2)
  have ur := coarseStrip hH hB (abs_le.mpr (show -2 ≤ x-1 ∧ x-1 ≤ 2 by constructor <;> linarith [xr.1,xr.2])) uw.1 uw.2
  have wr := coarseStrip hH hB ψr ww.1 ww.2
  simp only [sub_zero] at ur wr uw ww
  have hx₁ := mul_le_mul_of_nonneg_right xr.1 s0
  have hx₂ := mul_le_mul_of_nonneg_right xr.2 s0
  have hy₁ := mul_le_mul_of_nonneg_right hr.1 s0
  have hy₂ := mul_le_mul_of_nonneg_right hr.2 s0
  repeat' apply And.intro
  · exact_mod_cast (show 48*(s:ℝ)≤100*(q.1:ℝ) by linarith only [hx₁,xx.1,hsmall,s0])
  · exact_mod_cast (show 100*(q.1:ℝ)≤55*(s:ℝ) by linarith only [hx₂,xx.2,hsmall,s0])
  · exact_mod_cast (show 68*(s:ℝ)≤100*(q.2:ℝ) by linarith only [hy₁,hh.1,hsmall,s0])
  · exact_mod_cast (show 100*(q.2:ℝ)≤73*(s:ℝ) by linarith only [hy₂,hh.2,hsmall,s0])
  · exact_mod_cast (show 25*|(u.1:ℝ)| ≤ s by linarith only [ur,hsmall,abs_nonneg (u.1:ℝ)])
  · exact_mod_cast (show 25*|(u.2:ℝ)| ≤ s by linarith only [uw.1,hsmall,abs_nonneg (u.2:ℝ)])
  · exact_mod_cast (show 25*|(w.1:ℝ)| ≤ s by linarith only [wr,hsmall,abs_nonneg (w.1:ℝ)])
  · exact_mod_cast (show 25*|(w.2:ℝ)| ≤ s by linarith only [ww.1,hsmall,abs_nonneg (w.2:ℝ)])

theorem constants (h x : ℝ) (he : h=(75-Real.sqrt 5209)/4)
    (xe : x=4/3-7*h/6+h^2/48) :
    (70/100 ≤ h ∧ h ≤ 71/100) ∧ (51/100 ≤ x ∧ x ≤ 53/100) ∧
      |-7/6+h/24| ≤ 2 ∧ |-(1/(2*h)+1/8)| ≤ 2 := by
  have sq := Real.sq_sqrt (by norm_num : 0 ≤ (5209:ℝ))
  have sn := Real.sqrt_nonneg (5209:ℝ)
  have hl : 7066/10000 ≤ h := by nlinarith
  have hu : h ≤ 7067/10000 := by nlinarith
  have hn : 0 < 2*h := by linarith
  have hq : 1/(2*h) ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have hd : 0 ≤ 1/(2*h) := by positivity
  rw [abs_le,abs_le]
  repeat' apply And.intro
  all_goals nlinarith [mul_nonneg (le_of_lt hn) (sub_nonneg.mpr hu)]

end Opening2675

namespace Strip2675
def Bad (a : ℝ) : Prop := ∃ c : ℝ, 0<c ∧ ∀ (m l : ℤ), m≠0 → c ≤ |(m:ℝ)| *|(l:ℝ)-a*m|

theorem thetaBad : Bad PEqualNP.Outside.L_lib_2675.sepSlope := by
  refine ⟨1/121,by norm_num,?_⟩
  intro m l hm
  by_cases h : |(l:ℝ)-PEqualNP.Outside.L_lib_2675.sepSlope*(m:ℝ)| ≤ 1
  · have := PEqualNP.Outside.L_lib_2675.slopeGap m l hm h
    linarith
  · have m0 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
    nlinarith [mul_nonneg (sub_nonneg.mpr m0) (abs_nonneg ((l:ℝ)-PEqualNP.Outside.L_lib_2675.sepSlope*(m:ℝ)))]

theorem badAffine {a t : ℝ} (ba : Bad a) (A B C : ℤ) (hB : B≠0) (hC : C≠0)
    (eq : (C:ℝ)*t=(A:ℝ)+(B:ℝ)*a) : Bad t := by
  obtain ⟨c,hc,gap⟩ := ba
  have bp : 0 < |(B:ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  have cp : 0 < |(C:ℝ)| := abs_pos.mpr (by exact_mod_cast hC)
  refine ⟨c/(|(B:ℝ)| *|(C:ℝ)|),by positivity,?_⟩
  intro m l hm
  have gg := gap (B*m) (C*l-A*m) (mul_ne_zero hB hm)
  have id : ((C*l-A*m:ℤ):ℝ)-a*(B*m:ℤ)=(C:ℝ)*((l:ℝ)-t*m) := by
    push_cast
    linear_combination (m:ℝ)*eq
  rw [id,Int.cast_mul,abs_mul,abs_mul] at gg
  apply (div_le_iff₀ (mul_pos bp cp)).mpr
  convert gg using 1; ring

noncomputable def h : ℝ := (75-Real.sqrt 5209)/4
noncomputable def x : ℝ := 4/3-7*h/6+h^2/48
noncomputable def th : ℝ := -7/6+h/24
noncomputable def mu : ℝ := -(1/(2*h)+1/8)
theorem theThree : Bad th ∧ Bad (x-1) ∧ Bad mu := by
  have hsq : (Real.sqrt 5209)^2=5209 := Real.sq_sqrt (by norm_num)
  have hp : 0<h := by unfold h; nlinarith [Real.sqrt_nonneg (5209:ℝ)]
  refine ⟨thetaBad,badAffine (a:=th) thetaBad (-44) (-37) 4 (by decide) (by decide) ?_,
    badAffine (a:=th) thetaBad (-4) 6 13 (by decide) (by decide) ?_⟩
  · unfold x th h
    push_cast
    linear_combination hsq/192
  · unfold mu th
    push_cast
    field_simp [hp.ne']
    unfold h
    nlinarith only [hsq]
end Strip2675

namespace Strip2675
def win (B : ℕ) (H a y x : ℝ) (p : ℤ × ℤ) : Prop :=
  |(p.2:ℝ)-y| ≤ (B:ℝ)*H ∧ |(p.1:ℝ)-x-a*((p.2:ℝ)-y)| *H ≤ B

private theorem sameFloor (r s : ℝ) (he : ⌊r⌋=⌊s⌋) : |r-s| < 1 := by
  have a := Int.floor_le r
  have b := Int.lt_floor_add_one r
  have c := Int.floor_le s
  have d := Int.lt_floor_add_one s
  rw [he] at a b
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem windowCover (B : ℕ) (a : ℝ) (ha : Bad a) : ∃ K : ℕ, ∀ H y x : ℝ, 2*(B:ℝ)<H →
    ∃ P : Finset (ℤ×ℤ), P.card≤K ∧ ∀ p, win B H a y x p → p∈P := by
  classical
  obtain ⟨c,hc,gap⟩ := ha
  obtain ⟨D,hd⟩ := exists_nat_gt ((2*(B:ℝ)+1)/c)
  have dK := (div_lt_iff₀ hc).mp hd
  have dp : (0:ℝ)<D := lt_trans (by positivity) hd
  refine ⟨2*(D*B)+3,?_⟩
  intro H y x hH
  have H0 : 0<H := lt_of_le_of_lt (by positivity) hH
  let key := fun p : ℤ×ℤ => ⌊(D:ℝ)*((p.2:ℝ)-y)/H⌋
  let keys := Finset.Icc (-(D*B:ℕ):ℤ) ((D*B:ℕ):ℤ)
  have inside (p : ℤ×ℤ) (hw : win B H a y x p) : key p ∈ keys := by
    have v := abs_le.mp hw.1
    have lower := mul_le_mul_of_nonneg_left v.1 dp.le
    have upper := mul_le_mul_of_nonneg_left v.2 dp.le
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      apply (le_div_iff₀ H0).mpr
      linarith only [lower]
    · apply (Int.lt_add_one_iff.mp ?_)
      apply Int.floor_lt.mpr
      push_cast
      apply (div_lt_iff₀ H0).mpr
      nlinarith only [upper,H0]
  have inj (p q : ℤ×ℤ) (hp : win B H a y x p) (hq : win B H a y x q)
      (eq : key p=key q) : p=q := by
    let m := p.2-q.2
    let l := p.1-q.1
    have tr := sameFloor _ _ eq
    have tr' : (D:ℝ)*|(m:ℝ)| < H := by
      have rep : (D:ℝ)*((p.2:ℝ)-y)/H-(D:ℝ)*((q.2:ℝ)-y)/H=D*(m:ℝ)/H := by
        dsimp [m]; push_cast; ring
      rw [rep,abs_div,abs_of_pos H0,abs_mul,abs_of_pos dp] at tr
      exact (div_lt_one H0).mp tr
    have err : |(l:ℝ)-a*(m:ℝ)| *H ≤ 2*B := by
      have rep : (l:ℝ)-a*(m:ℝ)=((p.1:ℝ)-x-a*((p.2:ℝ)-y))-((q.1:ℝ)-x-a*((q.2:ℝ)-y)) := by
        dsimp [l,m]; push_cast; ring
      rw [rep]
      have e := mul_le_mul_of_nonneg_right (abs_sub ((p.1:ℝ)-x-a*((p.2:ℝ)-y)) ((q.1:ℝ)-x-a*((q.2:ℝ)-y))) H0.le
      linarith only [e,hp.2,hq.2]
    have mz : m=0 := by
      by_contra ne
      have g := gap m l ne
      have big := mul_le_mul_of_nonneg_left g (mul_nonneg dp.le H0.le)
      have small := mul_le_mul tr'.le err (by positivity) H0.le
      have strict := mul_lt_mul_of_pos_right dK H0
      nlinarith only [small,big,strict,H0]
    have lz : l=0 := by
      by_contra ne
      have la : (1:ℝ)≤ |(l:ℝ)| := by exact_mod_cast Int.one_le_abs ne
      simp only [mz,Int.cast_zero,mul_zero,sub_zero] at err
      nlinarith [mul_nonneg (sub_nonneg.mpr la) H0.le]
    exact Prod.ext (sub_eq_zero.mp lz) (sub_eq_zero.mp mz)
  let pick (k : ℤ) : ℤ×ℤ := if e : ∃ p, win B H a y x p ∧ key p=k then e.choose else (0,0)
  refine ⟨keys.image pick,Finset.card_image_le.trans ?_,?_⟩
  · simp [keys,Int.card_Icc]
    omega
  · intro p hp
    apply Finset.mem_image.mpr
    refine ⟨key p,inside p hp,?_⟩
    have e : ∃ q, win B H a y x q ∧ key q=key p := ⟨p,hp,rfl⟩
    simp only [pick,dite_eq_left e]
    exact inj e.choose p e.choose_spec.1 hp e.choose_spec.2
end Strip2675

namespace Strip2675
noncomputable def lane (k b : ℤ) : Finset ℤ := by
  classical
  exact if e : ∃ A : ℤ, |k*A-b| ≤ 2*|k| then
    Finset.Icc (e.choose-4) (e.choose+4) else ∅

theorem cardLane (k b : ℤ) : (lane k b).card ≤ 9 := by
  classical
  unfold lane
  split_ifs <;> simp [Int.card_Icc]; omega

theorem inLane (k b A : ℤ) (hk : k≠0) (ha : |k*A-b| ≤ 2*|k|) : A∈lane k b := by
  classical
  have e : ∃ A : ℤ, |k*A-b| ≤ 2*|k| := ⟨A,ha⟩
  have h := e.choose_spec
  have bound : |k| * |A-e.choose| ≤ |k| *4 := by
    rw [←abs_mul,show k*(A-e.choose) = (k*A-b)-(k*e.choose-b) by ring]
    linarith [abs_sub (k*A-b) (k*e.choose-b)]
  have bb := abs_le.mp ((mul_le_mul_iff_right₀ (abs_pos.mpr hk)).mp bound)
  simp only [lane,dite_eq_left e,Finset.mem_Icc]
  omega

def allowed (s Y : ℤ) (w : ℤ × ℤ) (A : ℤ) : Prop :=
  |8*A-4*s+Y-w.2| ≤ 16 ∨ |8*A-4*s+Y+w.2| ≤ 16 ∨
  (w.2≠0 ∧ |(s-A)*w.2+Y*w.1| ≤ 2*|w.2|)

noncomputable def openingSet (s Y : ℤ) (w : ℤ×ℤ) : Finset ℤ :=
  (lane 8 (4*s-Y+w.2) ∪ lane 8 (4*s-Y-w.2)) ∪ lane w.2 (s*w.2+Y*w.1)

theorem openingCard (s Y : ℤ) (w : ℤ×ℤ) : (openingSet s Y w).card≤27 := by
  unfold openingSet
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 27 := by linarith [cardLane 8 (4*s-Y+w.2),cardLane 8 (4*s-Y-w.2),cardLane w.2 (s*w.2+Y*w.1)]

theorem memOpening {s Y A : ℤ} {w : ℤ×ℤ} (hh : allowed s Y w A) : A∈openingSet s Y w := by
  rcases hh with h|h|⟨nz,h⟩
  · apply Finset.mem_union_left; apply Finset.mem_union_left
    apply inLane _ _ _ (by decide)
    simpa only [show (2:ℤ)*|8|=16 by decide,show 8*A-(4*s-Y+w.2)=8*A-4*s+Y-w.2 by ring] using h
  · apply Finset.mem_union_left; apply Finset.mem_union_right
    apply inLane _ _ _ (by decide)
    simpa only [show (2:ℤ)*|8|=16 by decide,show 8*A-(4*s-Y-w.2)=8*A-4*s+Y+w.2 by ring] using h
  · apply Finset.mem_union_right
    apply inLane _ _ _ nz
    simpa only [show w.2*A-(s*w.2+Y*w.1) = -((s-A)*w.2+Y*w.1) by ring,abs_neg] using h
end Strip2675

namespace Strip2675
noncomputable def scale (S : ℕ) : ℝ := (S:ℝ)^(1/3:ℝ)
def shape (B S : ℕ) (q u w : ℤ×ℤ) (A : ℤ) : Prop :=
  let s := (S:ℤ)
  let X := q.1
  let Y := q.2
  let i := (s+X+u.1)/2
  let j := (s+u.2)/2
  let a := (s+A+w.1)/2
  let b := (Y+w.2)/2
  win B (scale S) th (h*S) (x*S) q ∧ win B (scale S) (x-1) 0 0 u ∧
  win B (scale S) mu 0 0 w ∧ allowed s Y w A ∧
  1 ≤ A ∧ 2*A ≤ s ∧ A < X ∧ X < Y ∧ s-A < Y ∧ Y < s ∧
  2*i = s+X+u.1 ∧ 2*j = s+u.2 ∧ 2*a = s+A+w.1 ∧ 2*b = Y+w.2 ∧
  X < i ∧ i < s ∧ 0 < j ∧ j < Y ∧ X < a ∧ a < s ∧ 0 < b ∧ b < s-A

theorem scaleCube (S : ℕ) : (scale S)^3=(S:ℝ) := by
  calc
    _ = ((S:ℝ)^(1/3:ℝ))^(3:ℝ) := by change _ = _ ^ ((3:ℕ):ℝ); rw [Real.rpow_natCast]; rfl
    _ = (S:ℝ)^((1/3:ℝ)*3) := (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
    _ = _ := by norm_num

theorem shapeFinite (B : ℕ) : ∃ K N : ℕ, 3 ≤ N ∧ ∀ S : ℕ, N ≤ S →
    ∃ F : Finset ((ℤ×ℤ) × (ℤ×ℤ) × (ℤ×ℤ) × ℤ),
      (∀ q u w A, (q,u,w,A)∈F ↔ shape B S q u w A) ∧ F.card≤K := by
  classical
  obtain ⟨a,ha⟩ := windowCover B th theThree.1
  obtain ⟨b,hb⟩ := windowCover B (x-1) theThree.2.1
  obtain ⟨c,hc⟩ := windowCover B mu theThree.2.2
  refine ⟨a*(b*c)*27,max 3 ((2*B+1)^3),le_max_left ..,?_⟩
  intro S hs
  have H : 2*(B:ℝ) < scale S := by
    have h : (2*B+1)^3 ≤ S := (le_max_right ..).trans hs
    have hr : (2*(B:ℝ)+1)^3 ≤ (S:ℝ) := by exact_mod_cast h
    have hi : 2*(B:ℝ)+1 ≤ scale S := by
      rw [←scaleCube S] at hr
      exact (Odd.pow_le_pow (by decide : Odd 3)).mp hr
    linarith
  obtain ⟨P,pc,pin⟩ := ha (scale S) (h*S) (x*S) H
  obtain ⟨U,uc,uin⟩ := hb (scale S) 0 0 H
  obtain ⟨W,wc,win'⟩ := hc (scale S) 0 0 H
  let triples := P ×ˢ (U ×ˢ W)
  let extend (p : (ℤ×ℤ) × (ℤ×ℤ) × (ℤ×ℤ)) :=
    (openingSet (S:ℤ) p.1.2 p.2.2).image (fun A => (p.1,p.2.1,p.2.2,A))
  let pool := triples.biUnion extend
  refine ⟨pool.filter (fun t => shape B S t.1 t.2.1 t.2.2.1 t.2.2.2),?_,?_⟩
  · intro q u w A
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hz
    apply Finset.mem_biUnion.mpr
    exact ⟨(q,u,w),Finset.mem_product.mpr ⟨pin _ hz.1,Finset.mem_product.mpr
      ⟨uin _ hz.2.1,win' _ hz.2.2.1⟩⟩,Finset.mem_image.mpr ⟨A,memOpening hz.2.2.2.1,rfl⟩⟩
  · have few (p) : (extend p).card≤27 := Finset.card_image_le.trans (openingCard _ _ _)
    calc
      _ ≤ pool.card := Finset.card_filter_le ..
      _ ≤ ∑ p ∈ triples, (extend p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ triples, 27 := Finset.sum_le_sum fun p _ => few p
      _ = (P.card*(U.card*W.card))*27 := by simp [triples]
      _ ≤ _ := by gcongr
end Strip2675

namespace Strip2675
theorem scaleEventually (L : ℝ) : ∃ N : ℕ, 3 ≤ N ∧ ∀ S : ℕ, N≤S →
    1 ≤ scale S ∧ L*scale S ≤ (S:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 L)
  refine ⟨max 3 (k^3),le_max_left ..,?_⟩
  intro S hs
  have sm : k^3≤S := (le_max_right ..).trans hs
  have realK : (k:ℝ)^3≤(S:ℝ) := by exact_mod_cast sm
  rw [←scaleCube S] at realK
  have H := (Odd.pow_le_pow (by decide : Odd 3)).mp realK
  have one := (le_max_left 1 L).trans (hk.le.trans H)
  have rate := (le_max_right 1 L).trans (hk.le.trans H)
  refine ⟨one,?_⟩
  rw [←scaleCube S]
  have hH : 0 ≤ scale S := by linarith
  have sq := mul_le_mul_of_nonneg_right one hH
  nlinarith only [mul_le_mul_of_nonneg_right rate hH,mul_le_mul_of_nonneg_right sq hH]

theorem win_mono {B C : ℕ} {H a y x : ℝ} {p : ℤ × ℤ} (h : B≤C) (hp : 0≤H)
    (w : win B H a y x p) : win C H a y x p :=
  ⟨w.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp), w.2.trans (by exact_mod_cast h)⟩
end Strip2675

namespace Strip2675
namespace RectDeficit
lemma deficit (W S i j : ℝ) :
    let u := 2*i-W
    let v := 2*j-S
    W*S-4*min (i*j) ((W-i)*(S-j)) = |S*u+W*v|-u*v := by
  let u := 2*i-W
  let v := 2*j-S
  change W*S-4*min (i*j) ((W-i)*(S-j)) = |S*u+W*v|-u*v
  have h₁ : 4*(i*j)=W*S+u*v+(S*u+W*v) := by dsimp [u,v]; ring
  have h₂ : 4*((W-i)*(S-j))=W*S+u*v-(S*u+W*v) := by dsimp [u,v]; ring
  rcases le_total 0 (S*u+W*v) with h | h
  · have he : (W-i)*(S-j) ≤ i*j := by nlinarith only [h,h₁,h₂]
    rw [min_eq_right he,abs_of_nonneg h]
    nlinarith only [h₂]
  · have he : i*j ≤ (W-i)*(S-j) := by nlinarith only [h,h₁,h₂]
    rw [min_eq_left he,abs_of_nonpos h]
    nlinarith only [h₁]

lemma sideDeficit (W S i j : ℝ) (hS : 0 < S) (hj₀ : 0 ≤ j) (hjS : j ≤ S) :
    (W/S)*(2*j-S)^2 ≤ W*S-4*min (i*j) ((W-i)*(S-j)) := by
  let m := W*(S-j)/S
  have h₀ : m*j = (W*j/S)*(S-j) := by dsimp [m]; ring
  have h₁ : W-m = W*j/S := by dsimp [m]; field_simp [hS.ne']; ring
  have he : W*S-4*(m*j)=(W/S)*(2*j-S)^2 := by dsimp [m]; field_simp [hS.ne']; ring
  have hmin : min (i*j) ((W-i)*(S-j)) ≤ m*j := by
    by_cases hi : i≤ m
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hi hj₀)
    · have hp := mul_le_mul_of_nonneg_right (sub_le_sub_left (le_of_not_ge hi) W)
          (sub_nonneg.mpr hjS)
      rw [h₁,←h₀] at hp
      exact (min_le_right _ _).trans hp
  rw [←he]
  linarith only [hmin]

lemma absFromSquare {z h A : ℝ} (hh : 0 ≤ h) (hA : 0 ≤ A) (hSq : z^2 ≤ A*h^2) :
    |z| ≤ (1+A)*h := by
  have hOne : A ≤ (1+A)^2 := by nlinarith only [hA,sq_nonneg A]
  have he : ((1+A)*h)^2=(1+A)^2*h^2 := by ring
  apply (sq_le_sq₀ (abs_nonneg z) (mul_nonneg (by linarith) hh)).mp
  rw [sq_abs,he]
  exact hSq.trans (mul_le_mul_of_nonneg_right hOne (sq_nonneg h))

end RectDeficit

theorem terminal (D C : ℝ) (hD : 0≤D) (hC : 0≤C) :
    ∃ B : ℕ, ∀ (S : ℕ) (W R i j α : ℝ), 0<S →
      (S:ℝ) ≤ 8*W → (S:ℝ) ≤ 8*R → W ≤ S → R ≤ S →
      0 ≤ i → i ≤ W → 0 ≤ j → j ≤ R →
      |W-α*R| ≤ C*scale S →
      W*R/4-min (i*j) ((W-i)*(R-j)) ≤ D*(scale S)^2 →
      |2*j-R| ≤ (B:ℝ)*scale S ∧ |(2*i-W)+α*(2*j-R)| * scale S ≤ B := by
  let M := 1+32*D
  let K := 4*D+M^2+C*M
  obtain ⟨B,big⟩ := exists_nat_gt (max M (8*K))
  refine ⟨B,?_⟩
  intro S W R i j α s0 wl rl wu ru i0 iw j0 jr asp loss
  let H := scale S
  let u := 2*i-W
  let v := 2*j-R
  let G := W*R-4*min (i*j) ((W-i)*(R-j))
  have sP : (0:ℝ)<S := by exact_mod_cast s0
  have hH : 0<H := Real.rpow_pos_of_pos sP _
  have hR : 0<R := by linarith
  have hW : 0<W := by linarith
  have hb : G ≤ 4*D*H^2 := by dsimp only [G,H]; linarith
  have m0 : 0≤M := by dsimp [M]; linarith
  have vb : |v| ≤ M*H := by
    apply RectDeficit.absFromSquare hH.le (show 0≤32*D by positivity)
    have d := RectDeficit.sideDeficit W R i j hR j0 jr
    change (W/R)*v^2≤G at d
    have q : 1/8 ≤ W/R := (le_div_iff₀ hR).mpr (by linarith)
    have k := mul_le_mul_of_nonneg_right q (sq_nonneg v)
    linarith
  have ub : |u| ≤ M*H := by
    apply RectDeficit.absFromSquare hH.le (show 0≤32*D by positivity)
    have d := RectDeficit.sideDeficit R W j i hW i0 iw
    rw [mul_comm j i,mul_comm (R-j) (W-i),mul_comm R W] at d
    change (R/W)*u^2≤G at d
    have q : 1/8 ≤ R/W := (le_div_iff₀ hW).mpr (by linarith)
    have k := mul_le_mul_of_nonneg_right q (sq_nonneg u)
    linarith
  have cross : |R*u+W*v| ≤ (4*D+M^2)*H^2 := by
    have id := RectDeficit.deficit W R i j
    change G = |R*u+W*v|-u*v at id
    have prod := mul_le_mul ub vb (abs_nonneg _) (mul_nonneg m0 hH.le)
    rw [←abs_mul] at prod
    nlinarith only [hb,id,prod,le_abs_self (u*v)]
  have near := mul_le_mul asp vb (abs_nonneg _) (mul_nonneg hC hH.le)
  have strip : R*|u+α*v| ≤ K*H^2 := by
    rw [←abs_of_pos hR,←abs_mul, show R*(u+α*v)=(R*u+W*v)-(W-α*R)*v by ring]
    have tri := abs_sub (R*u+W*v) ((W-α*R)*v)
    rw [abs_mul] at tri
    dsimp only [K]
    nlinarith only [cross,near,tri]
  have C1 : M≤B := (le_max_left ..).trans big.le
  have C2 : 8*K≤B := (le_max_right ..).trans big.le
  refine ⟨vb.trans (mul_le_mul_of_nonneg_right C1 hH.le),?_⟩
  change |u+α*v| *H ≤ B
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hH)).mp
  have s3 : H^3=(S:ℝ) := scaleCube S
  have mult := mul_le_mul_of_nonneg_right rl (abs_nonneg (u+α*v))
  rw [←s3] at mult
  nlinarith only [mult,strip,mul_le_mul_of_nonneg_right C2 (sq_nonneg H)]
end Strip2675

namespace Strip2675
theorem geometryConstants : (7/10:ℝ) ≤ h ∧ h ≤ 71/100 ∧ x ≤ 3/5 ∧
    0 ≤ -mu ∧ -mu ≤ 1 ∧ -mu*h=1/2+h/8 := by
  have sq : (Real.sqrt 5209)^2=5209 := Real.sq_sqrt (by norm_num)
  have pos := Real.sqrt_nonneg (5209:ℝ)
  have br : (7/10:ℝ) ≤ h ∧ h ≤ 71/100 := by unfold h; constructor <;> nlinarith only [sq,pos]
  have alg : 2*h^2-75*h+52=0 := by unfold h; linear_combination sq/8
  have xx : 96*x=76-37*h := by unfold x; linear_combination alg
  have hn : h≠0 := by linarith [br.1]
  have muH : -mu*h=1/2+h/8 := by unfold mu; field_simp [hn]
  refine ⟨br.1,br.2,by linarith [br.1],?_,?_,muH⟩
  · have hh : 0<h := by linarith [br.1]
    unfold mu
    rw [neg_neg]
    positivity
  · apply (le_of_mul_le_mul_right _ (show 0<h by linarith [br.1]))
    rw [muH,one_mul]
    linarith [br.1]

theorem terminalSites : ∃ B : ℕ, ∀ (S : ℕ) (A X Y U V G L : ℤ),
    1 ≤ scale S → 10^12*scale S ≤ (S:ℝ) →
    |(Y:ℝ)-h*S| ≤ 100*scale S → |(X:ℝ)-x*S| ≤ 33000*scale S →
    |(A:ℝ)-(1/2-h/8)*S| ≤ 260*scale S →
    0≤A → 0≤X → X≤U → U≤(S:ℤ) → 0≤V → V≤(S:ℤ) →
    A≤G → G≤(S:ℤ) → 0≤L → L≤Y → Y≤(S:ℤ) →
    ((S:ℝ)-X)*S/4-min (((U:ℝ)-X)*V) (((S:ℝ)-U)*((S:ℝ)-V)) ≤ 19503*(scale S)^2 →
    ((S:ℝ)-A)*Y/4-min (((G:ℝ)-A)*L) (((S:ℝ)-G)*((Y:ℝ)-L)) ≤ 19503*(scale S)^2 →
    win B (scale S) (x-1) 0 0 (2*U-(S:ℤ)-X,2*V-(S:ℤ)) ∧
    win B (scale S) mu 0 0 (2*G-(S:ℤ)-A,2*L-Y) := by
  obtain ⟨B,term⟩ := terminal 19503 33000 (by norm_num) (by norm_num)
  refine ⟨B,?_⟩
  intro S A X Y U V G L hH hBig hY hX hA a0 x0 xu us v0 vs ag gs l0 ly ys pure mixed
  obtain ⟨hl,_,xh,al,ah,muh⟩ := geometryConstants
  have sP : 0<(S:ℝ) := by linarith
  have sn : 0<S := by exact_mod_cast sP
  have wyd : (S:ℝ) ≤ 8*((S:ℝ)-X) := by
    have e := (abs_le.mp hX).2
    nlinarith only [hH,hBig,e,mul_le_mul_of_nonneg_right xh sP.le]
  have yrd : (S:ℝ) ≤ 8*(Y:ℝ) := by
    have e := (abs_le.mp hY).1
    nlinarith only [hH,hBig,e,mul_le_mul_of_nonneg_right hl sP.le]
  have wad : (S:ℝ) ≤ 8*((S:ℝ)-A) := by
    have e := (abs_le.mp hA).2
    nlinarith only [hH,hBig,e,mul_nonneg (show 0≤h by linarith) sP.le]
  have asp1 : |((S:ℝ)-X)-(1-x)*S| ≤ 33000*scale S := by
    simpa only [show ((S:ℝ)-X)-(1-x)*S = -((X:ℝ)-x*S) by ring,abs_neg] using hX
  have asp2 : |((S:ℝ)-A)-(-mu)*Y| ≤ 33000*scale S := by
    have rep : ((S:ℝ)-A)-(-mu)*Y= -((A:ℝ)-(1/2-h/8)*S)-(-mu)*((Y:ℝ)-h*S) := by
      linear_combination -(S:ℝ)*muh
    rw [rep]
    have tri := abs_sub (-((A:ℝ)-(1/2-h/8)*S)) ((-mu)*((Y:ℝ)-h*S))
    rw [abs_neg,abs_mul,abs_of_nonneg al] at tri
    have bound := mul_le_mul ah hY (abs_nonneg _) zero_le_one
    linarith
  have p := term S ((S:ℝ)-X) S ((U:ℝ)-X) V (1-x) sn wyd (by linarith) (by linarith [show (0:ℝ)≤X by exact_mod_cast x0]) le_rfl
    (by exact sub_nonneg.mpr (by exact_mod_cast xu)) (sub_le_sub_right (show (U:ℝ)≤S by exact_mod_cast us) _)
    (by exact_mod_cast v0) (by exact_mod_cast vs) asp1 (by simpa only [show (S:ℝ)-X-(U-X)=(S:ℝ)-U by ring] using pure)
  have m := term S ((S:ℝ)-A) Y ((G:ℝ)-A) L (-mu) sn wad yrd (by linarith [show (0:ℝ)≤A by exact_mod_cast a0])
    (by exact_mod_cast ys) (by exact sub_nonneg.mpr (by exact_mod_cast ag)) (sub_le_sub_right (show (G:ℝ)≤S by exact_mod_cast gs) _)
    (by exact_mod_cast l0) (by exact_mod_cast ly) asp2 (by simpa only [show (S:ℝ)-A-(G-A)=(S:ℝ)-G by ring] using mixed)
  unfold win
  push_cast
  simp only [sub_zero]
  refine ⟨⟨p.1,?_⟩,⟨m.1,?_⟩⟩
  · rw [show (2*(U:ℝ)-S-X)-(x-1)*(2*V-S) = (2*(U-X)-(S-X))+(1-x)*(2*V-S) by ring]
    exact p.2
  · rw [show (2*(G:ℝ)-S-A)-mu*(2*L-Y) = (2*(G-A)-(S-A))+(-mu)*(2*L-Y) by ring]
    exact m.2
end Strip2675

namespace Local2675

open MidRigid

theorem coords {S H A X Y B : ℝ} (hH : 1≤H) (hHS : 10^12*H≤S)
    (cube : H^3=S) (near : polCubic anaHeight*S^2-6501*H^2 ≤ B)
    (mid : 1/2≤Y/S) (yy : B/S^2 ≤ polYY (X/S) (Y/S))
    (yn : B/S^2 ≤ polYN (A/S) (X/S) (Y/S))
    (st : B/S^2+(71/64)*(Y/S-anaHeight)^2+(1/3)*(A/S-(1/2-(Y/S)/8))^2 ≤ polCubic anaHeight) :
    |Y-anaHeight*S|≤100*H ∧
    |X-anaF anaHeight*S-(-7/6+anaHeight/24)*(Y-anaHeight*S)| *H ≤ 32505 ∧
    |X-anaF anaHeight*S|≤33000*H ∧ |A-(1/2-anaHeight/8)*S|≤260*H ∧
    polYY (X/S) (Y/S)*S^2-B≤19503*H^2 ∧ polYN (A/S) (X/S) (Y/S)*S^2-B≤19503*H^2 := by
  have sp : 0<S := by linarith
  have sq := sq_pos_of_pos sp
  have hp : 0<H := by linarith
  have sub : polCubic anaHeight-6501*H^2/S^2 ≤ B/S^2 := by
    apply (le_div_iff₀ sq).mpr
    rwa [sub_mul,div_mul_cancel₀ _ sq.ne']
  have sm : 6501*H^2/S^2≤1/1024 := by
    apply (div_le_iff₀ sq).mpr
    have m := mul_self_le_mul_self (show 0≤(10^12:ℝ)*H by positivity) hHS
    nlinarith only [m,sq_nonneg H]
  have near' : (5209*Real.sqrt 5209-375203)/1536-6501*H^2/S^2 ≤ B/S^2 := by rw [←peakDensity]; exact sub
  obtain ⟨dy,dx⟩ := locateGrid sp sm mid near' yy yn st
  have tan := locateTangent sp dy dx
  change (Y-anaHeight*S)^2≤6501*H^2 at dy
  have dy' : |Y-anaHeight*S| ≤ 100*H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]; nlinarith only [dy,sq_nonneg H]
  have tw : |X-anaF anaHeight*S-(-7/6+anaHeight/24)*(Y-anaHeight*S)| *H≤32505 := by
    change |X-(S*anaF anaHeight+(-7/6+anaHeight/24)*(Y-anaHeight*S))| ≤ _ at tan
    rw [mul_comm S (anaF anaHeight), ←sub_sub] at tan
    have le := mul_le_mul_of_nonneg_right tan hp.le
    apply le.trans_eq
    field_simp [sp.ne']
    nlinarith only [cube]
  have tsmall : |X-anaF anaHeight*S-(-7/6+anaHeight/24)*(Y-anaHeight*S)| ≤ 32505 := by
    exact (le_mul_of_one_le_right (abs_nonneg _) hH).trans tw
  have slope : |-7/6+anaHeight/24|≤2 := by rw [abs_le]; constructor <;> linarith [heightBracket.1,heightBracket.2]
  have tx := mul_le_mul slope dy' (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  rw [←abs_mul] at tx
  have axs : (A-(S/2-Y/8))^2 ≤ 19503*H^2 := by
    have e : (1/3)*(A/S-(1/2-(Y/S)/8))^2 ≤ 6501*H^2/S^2 := by
      nlinarith only [st,sub,sq_nonneg (Y/S-anaHeight)]
    have f := (le_div_iff₀ sq).mp e
    field_simp [sp.ne'] at f
    nlinarith only [f]
  have ax' : |A-(S/2-Y/8)|≤150*H := by
    apply le_of_sq_le_sq _ (by positivity); rw [sq_abs]; nlinarith only [axs,sq_nonneg H]
  have hh : Y/S≤3/4 := by
    apply (div_le_iff₀ sp).mpr
    have lo := (abs_le.mp dy').2
    nlinarith only [lo,hHS,hH,mul_le_mul_of_nonneg_right heightBracket.2.le sp.le]
  obtain ⟨c₁,c₂⟩ := splitDeficit mid hh yy yn
  have out {v : ℝ} (h : v-B/S^2 ≤ 3*(polCubic anaHeight-B/S^2)) : v*S^2-B≤19503*H^2 := by
    have e := mul_le_mul_of_nonneg_right h sq.le
    rw [sub_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ sq.ne'] at e
    linarith only [e,near]
  refine ⟨dy',tw,?_,?_,out c₁,out c₂⟩
  · rw [abs_le] at tsmall tx ⊢
    constructor <;> linarith only [tsmall.1,tsmall.2,tx.1,tx.2,hH]
  · rw [abs_le] at dy' ax' ⊢
    constructor <;> linarith only [dy'.1,dy'.2,ax'.1,ax'.2,hH]

end Local2675

namespace Local2675
open MidRigid
theorem localScaled {S A X Y : ℚ} (large : 1000000 ≤ S)
    (hc : |(Y:ℝ)-anaHeight*S|≤(S:ℝ)/10^6 ∧ |(X:ℝ)-anaF anaHeight*S|≤(S:ℝ)/10^6 ∧ |(A:ℝ)-(1/2-anaHeight/8)*S|≤(S:ℝ)/10^6) :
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

structure Region (s A X Y U V G L : ℤ) (H : ℝ) : Prop where
  height : |(Y:ℝ)-anaHeight*s|≤100*H
  tangent : |(X:ℝ)-anaF anaHeight*s-(-7/6+anaHeight/24)*((Y:ℝ)-anaHeight*s)| * H≤32505
  splitX : |(X:ℝ)-anaF anaHeight*s|≤33000*H
  opening : |(A:ℝ)-(1/2-anaHeight/8)*s|≤260*H
  bounds : 0<A ∧ A≤X ∧ X < s ∧ 0<Y ∧ Y≤ s ∧ X≤U ∧ U≤ s ∧ 0≤V ∧ V≤ s ∧ A≤G ∧ G≤ s ∧ 0≤L ∧ L≤Y
  pure : ((s:ℝ)-X)*s/4 - min (((U:ℝ)-X)*V) (((s:ℝ)-U)*(s-V))≤19503*H^2
  mixed : ((s:ℝ)-A)*Y/4 - min (((G:ℝ)-A)*L) (((s:ℝ)-G)*(Y-L))≤19503*H^2

theorem gridRegion {n : ℕ} (a : Fin n) (q s t : Grid.Cell n) (B : ℕ) {H : ℝ}
    (hH : 1≤H) (huge : 10^12*H≤(n:ℝ)+1) (cube : H^3=(n:ℝ)+1)
    (ha : 2*(a.val+1)≤n+1) (near : polCubic anaHeight*((n:ℝ)+1)^2-6501*H^2≤(B:ℝ))
    (price : (B:ℚ)/((n:ℚ)+1)^2 ≤ min
      (polYesYes (Grid.coords (a,a.rev)) (Grid.coords q) (Grid.coords s))
      (polYesNo (Grid.coords (a,a.rev)) (Grid.coords q) (Grid.coords t))) :
    Region ((n:ℤ)+1) ((a.val:ℤ)+1) ((q.1.val:ℤ)+1) ((q.2.val:ℤ)+1)
      ((s.1.val:ℤ)+1) ((s.2.val:ℤ)+1) ((t.1.val:ℤ)+1) ((t.2.val:ℤ)+1) H := by
  let S : ℤ := (n:ℤ)+1
  let A : ℤ := (a.val:ℤ)+1
  let X : ℤ := (q.1.val:ℤ)+1
  let Y : ℤ := (q.2.val:ℤ)+1
  let U : ℤ := (s.1.val:ℤ)+1
  let V : ℤ := (s.2.val:ℤ)+1
  let G : ℤ := (t.1.val:ℤ)+1
  let L : ℤ := (t.2.val:ℤ)+1
  have bigH : 10^12*H≤(S:ℝ) := by simpa only [S,Int.cast_add,Int.cast_natCast,Int.cast_one] using huge
  have cubeH : H^3=(S:ℝ) := by simpa only [S,Int.cast_add,Int.cast_natCast,Int.cast_one] using cube
  have large : 1000000≤n := by exact_mod_cast (show (1000000:ℝ)≤(n:ℝ) by linarith only [huge,hH])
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
  have tr : Grid.coords t=point S G L := by simp [point,Grid.coords,Grid.unitPos,S,G,L]
  have unit (v : Grid.Cell n) : polUnit (Grid.coords v) :=
    ⟨(Grid.unitPosBounds v.1).1,(Grid.unitPosBounds v.1).2,(Grid.unitPosBounds v.2).1,(Grid.unitPosBounds v.2).2⟩
  have ne : polCubic anaHeight*(S:ℝ)^2-6501*H^2≤(B:ℝ) := by simpa only [S,Int.cast_add,Int.cast_natCast,Int.cast_one] using near
  have margin : 48714/100000+1/1000000 ≤ polCubic anaHeight := by
    change _ ≤ polCubic locHeight
    rw [peakDensity]
    have b : (72173402/1000000:ℝ) ≤ Real.sqrt 5209 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [b]
  have bigsq : 6501*10^6*H^2 ≤ (S:ℝ)^2 := by
    have m := mul_self_le_mul_self (show 0≤(10^12:ℝ)*H by positivity) bigH
    nlinarith only [m,sq_nonneg H]
  have thresholdR : (48714:ℝ)*(S:ℝ)^2 ≤ 100000*(B:ℝ) := by
    linarith only [ne,bigsq,mul_le_mul_of_nonneg_right margin (sq_nonneg (S:ℝ))]
  have threshNat : 48714*(n+1)^2 ≤ 100000*B := by
    dsimp [S] at thresholdR
    push_cast at thresholdR
    exact_mod_cast thresholdR
  have ineq : (B:ℚ)/(S:ℚ)^2 ≤ min (polYesYes (rootPt S A) (point S X Y) (point S U V))
      (polYesNo (rootPt S A) (point S X Y) (point S G L)) := by
    rw [←rootE,←qr,←sr,←tr]
    simpa [S] using price
  have us := unit s
  have ut := unit t
  rw [sr] at us
  rw [tr] at ut
  have loc := locCombine fastNumberCertificate n (a.val+1) (q.1.val+1) (q.2.val+1) B ha
    (by have := q.1.isLt; omega) (by have := q.2.isLt; omega) threshNat
    ⟨point S U V,point S G L,us,ut,by simpa only [rootPt,point,S,A,X,Y,Int.cast_add,Int.cast_natCast,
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
  obtain ⟨dy,tangent,dx,da,up,uf⟩ := coords hH bigH cubeH ne (by linarith only [ha',ay]) yy yn st
  have mem := localScaled (S:=(S:ℚ)) (A:=(A:ℚ)) (X:=(X:ℚ)) (Y:=(Y:ℚ)) (by exact_mod_cast ls)
    (by push_cast; exact ⟨by linarith only [dy,bigH,hH],by linarith only [dx,bigH,hH],by linarith only [da,bigH,hH]⟩)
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
  have hv : L≤Y := toInt (rt.trans rq.2)
  have inside : 0<A ∧ A≤X ∧ X<S ∧ 0<Y ∧ Y≤S ∧ X≤U ∧ U≤S ∧ 0≤V ∧ V≤S ∧ A≤G ∧ G≤S ∧ 0≤L ∧ L≤Y := by
    dsimp [A,X,Y,U,V,G,L,S] at *
    have := q.1.isLt; have := q.2.isLt; have := s.1.isLt; have := s.2.isLt; have := t.1.isLt
    omega
  have shape := And.intro rq (And.intro qs (And.intro sq (And.intro qt rt)))
  have price' : (B:ℝ) ≤ ((min (polYesYes (rootPt S A) (point S X Y) (point S U V))
      (polYesNo (rootPt S A) (point S X Y) (point S G L))*(S:ℚ)^2:ℚ):ℝ) := by
    exact_mod_cast ((div_le_iff₀ (sq_pos_of_pos qp)).mp ineq)
  have area := rectCost S A X Y U V G L qp shape.1 shape.2.1 shape.2.2.1 shape.2.2.2.1 shape.2.2.2.2
  change _ ∧ _ ∧ _ ∧ _ at area
  obtain ⟨a₁,a₂,a₃,a₄⟩ := area
  change (B:ℝ) ≤ ((min (min _ _) (min _ _)*(S:ℚ)^2:ℚ):ℝ) at price'
  simp only [min_mul_of_nonneg _ _ (sq_nonneg (S:ℚ))] at price'
  have r₁ := congrArg (fun z : ℚ => (z:ℝ)) a₁
  have r₂ := congrArg (fun z : ℚ => (z:ℝ)) a₂
  have r₃ := congrArg (fun z : ℚ => (z:ℝ)) a₃
  have r₄ := congrArg (fun z : ℚ => (z:ℝ)) a₄
  change (B:ℝ) ≤ ((min (min _ _) (min _ _):ℚ):ℝ) at price'
  simp only [Rat.cast_min] at price'
  obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := le_min_iff.mp price' |>.imp le_min_iff.mp le_min_iff.mp
  change (B:ℝ) ≤ ((polTriple _ _ _ * (S:ℚ)^2 :ℚ):ℝ) at g₁
  change (B:ℝ) ≤ (((polPair _ _ + polRect _)* (S:ℚ)^2 :ℚ):ℝ) at g₂
  change (B:ℝ) ≤ (((polPair _ _ + polRect _)* (S:ℚ)^2 :ℚ):ℝ) at g₃
  change (B:ℝ) ≤ (((polRect _ + polPair _ _)* (S:ℚ)^2 :ℚ):ℝ) at g₄
  unfold rootPt point at g₁ g₂ g₃ g₄
  rw [r₁] at g₁; rw [r₂] at g₂; rw [r₃] at g₃; rw [r₄] at g₄
  push_cast at g₁ g₂ g₃ g₄
  refine ⟨dy,tangent,dx,da,inside,?_,?_⟩
  · refine sub_le_iff_le_add.mpr ?_
    rw [←sub_le_iff_le_add', le_min_iff]
    unfold pArea at up
    constructor <;> linarith only [up,g₁,g₂]
  · refine sub_le_iff_le_add.mpr ?_
    rw [←sub_le_iff_le_add', le_min_iff]
    unfold fArea at uf
    constructor <;> linarith only [uf,g₃,g₄]

end Local2675

namespace Strip2675
theorem regionWindows : ∃ B : ℕ, ∀ (S : ℕ) (A X Y U V G L : ℤ),
    1 ≤ scale S → 10^12*scale S ≤ (S:ℝ) →
    PEqualNP.Outside.L_lib_2675.Local2675.Region S A X Y U V G L (scale S) →
    win B (scale S) th (h*S) (x*S) (X,Y) ∧
      win B (scale S) (x-1) 0 0 (2*U-(S:ℤ)-X,2*V-(S:ℤ)) ∧
      win B (scale S) mu 0 0 (2*G-(S:ℤ)-A,2*L-Y) := by
  obtain ⟨C,t⟩ := terminalSites
  refine ⟨max 32505 C,?_⟩
  intro S A X Y U V G L hH hBig reg
  obtain ⟨dy,qw,dx,da,bounds,pure,mixed⟩ := reg
  obtain ⟨a0,ax,_,_,ys,xu,us,v0,vs,ag,gs,l0,ly⟩ := bounds
  simp only [Int.cast_natCast] at *
  have term := t S A X Y U V G L hH hBig dy dx da a0.le (by omega) xu us v0 vs ag gs l0 ly ys pure mixed
  have HH : 0 ≤ scale S := by linarith
  have me : (32505:ℝ) ≤ (max 32505 C:ℕ) := by exact_mod_cast (le_max_left 32505 C)
  refine ⟨⟨?_,qw.trans me⟩,win_mono (le_max_right ..) HH term.1,win_mono (le_max_right ..) HH term.2⟩
  exact dy.trans (mul_le_mul_of_nonneg_right (by linarith : (100:ℝ) ≤ (max 32505 C:ℕ)) HH)
end Strip2675

namespace Price2675
structure Layout (S : ℕ) where
  A : ℤ
  X : ℤ
  Y : ℤ
  U : ℤ
  V : ℤ
  M : ℤ
  L : ℤ
  order : 1 ≤ A ∧ 2*A ≤ S ∧ A < X ∧ X < Y ∧ (S:ℤ)-A < Y ∧ Y < S ∧
    X < U ∧ U < S ∧ 0 < V ∧ V < Y ∧ X < M ∧ M < S ∧ 0 < L ∧ L < (S:ℤ)-A

def area {S : ℕ} (p : Layout S) (qbit zbit : Bool) : ℤ :=
  if qbit then p.X*p.Y + (if zbit then (p.U-p.X)*p.V else (S-p.U)*(S-p.V)) else
    p.A*(S-p.A)+(S-p.X)*(S-p.Y) + (if zbit then (p.M-p.A)*p.L else (S-p.M)*(p.Y-p.L))

def cost {S : ℕ} (p : Layout S) (r : ℕ) : ℤ :=
  let cells := ((S:ℤ)-1)^2
  let old := p.A*(S-p.A)+(S-p.X)*(S-p.Y)
  3+max (max (r*(cells-p.X*p.Y-(p.U-p.X)*p.V)+1) (r*(cells-p.X*p.Y-(S-p.U)*(S-p.V))))
    (r*(cells-old-min ((p.M-p.A)*p.L) ((S-p.M)*(p.Y-p.L))))

theorem leaf_le_cost {S : ℕ} (p : Layout S) (r : ℕ) (q z : Bool) :
    3+(r:ℤ)*(((S:ℤ)-1)^2-area p q z)+(if q && z then 1 else 0) ≤ cost p r := by
  unfold cost area
  have h1 := min_le_left ((p.M-p.A)*p.L) (((S:ℤ)-p.M)*(p.Y-p.L))
  have h2 := min_le_right ((p.M-p.A)*p.L) (((S:ℤ)-p.M)*(p.Y-p.L))
  have pos := Int.natCast_nonneg r
  cases q <;> cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.and_false,Bool.true_and,Bool.false_and,add_zero]
  all_goals try rw [add_assoc]
  all_goals apply add_le_add_right
  · apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ pos
    omega
  · apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ pos
    omega
  · apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    apply mul_le_mul_of_nonneg_left _ pos
    omega
  · apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ pos
    omega
def gRoot {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) := anaPoint hn p.A ((n:ℤ)+1-p.A)
def gQuery {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) := anaPoint hn p.X p.Y
def gPure {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) := anaPoint hn p.U p.V
def gMix {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) := anaPoint hn p.M p.L

def policy {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) : List Bool → AnaGrid n
  | [] => gRoot hn p
  | [true] => gQuery hn p
  | [false] => anaDual (gQuery hn p)
  | true :: q :: _ => if q then gPure hn p else gMix hn p
  | false :: q :: _ => anaDual (if !q then gPure hn p else gMix hn p)
theorem positive {n : ℕ} (hn : 0 < n) (p : Layout (n+1))
    (yes no : Finset (AnaGrid n)) (qbit zbit : Bool)
    (hr : gRoot hn p ∈ yes)
    (hq : gQuery hn p ∈ (if qbit then yes else no))
    (hz : (if qbit then gPure hn p else gMix hn p) ∈ (if zbit then yes else no)) :
    ((anaFree yes no).card:ℤ) ≤ (n:ℤ)^2-area p qbit zbit := by
  have hh := p.order
  push_cast at hh
  let r := gRoot hn p
  let q := gQuery hn p
  let u := gPure hn p
  let m := gMix hn p
  have a (v : ℤ) (lo : 0 < v) (hi : v < (n:ℤ)+1) := anaAxisVal hn lo hi
  have r1 : ((r.1.val:ℤ)+1)=p.A := a p.A (by omega) (by omega)
  have r2 : ((r.2.val:ℤ)+1)=(n:ℤ)+1-p.A := a _ (by omega) (by omega)
  have q1 : ((q.1.val:ℤ)+1)=p.X := a _ (by omega) (by omega)
  have q2 : ((q.2.val:ℤ)+1)=p.Y := a _ (by omega) (by omega)
  have u1 : ((u.1.val:ℤ)+1)=p.U := a _ (by omega) (by omega)
  have u2 : ((u.2.val:ℤ)+1)=p.V := a _ (by omega) (by omega)
  have m1 : ((m.1.val:ℤ)+1)=p.M := a _ (by omega) (by omega)
  have m2 : ((m.2.val:ℤ)+1)=p.L := a _ (by omega) (by omega)
  have av0 : (((r.1.val+1):ℕ):ℤ)=(p.A:ℤ) := by
    exact_mod_cast (show (((r.1.val+1):ℕ):ℤ)=(p.A:ℤ) by omega)
  have av1 : (((r.2.val+1):ℕ):ℤ)=((n:ℤ)+1-p.A:ℤ) := by
    exact_mod_cast (show (((r.2.val+1):ℕ):ℤ)=((n:ℤ)+1-p.A:ℤ) by omega)
  have av2 : (((n-q.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.X:ℤ)) := by
    exact_mod_cast (show (((n-q.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.X:ℤ)) by omega)
  have av3 : (((n-q.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.Y:ℤ)) := by
    exact_mod_cast (show (((n-q.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.Y:ℤ)) by omega)
  have av4 : (((n-m.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.M:ℤ)) := by
    exact_mod_cast (show (((n-m.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.M:ℤ)) by omega)
  have av5 : (((q.2.val-m.2.val):ℕ):ℤ)=((p.Y:ℤ)-(p.L:ℤ)) := by
    exact_mod_cast (show (((q.2.val-m.2.val):ℕ):ℤ)=((p.Y:ℤ)-(p.L:ℤ)) by omega)
  have av6 : (((m.1.val-r.1.val):ℕ):ℤ)=((p.M:ℤ)-(p.A:ℤ)) := by
    exact_mod_cast (show (((m.1.val-r.1.val):ℕ):ℤ)=((p.M:ℤ)-(p.A:ℤ)) by omega)
  have av7 : (((m.2.val+1):ℕ):ℤ)=(p.L:ℤ) := by
    exact_mod_cast (show (((m.2.val+1):ℕ):ℤ)=(p.L:ℤ) by omega)
  have av8 : (((q.1.val+1):ℕ):ℤ)=(p.X:ℤ) := by
    exact_mod_cast (show (((q.1.val+1):ℕ):ℤ)=(p.X:ℤ) by omega)
  have av9 : (((q.2.val+1):ℕ):ℤ)=(p.Y:ℤ) := by
    exact_mod_cast (show (((q.2.val+1):ℕ):ℤ)=(p.Y:ℤ) by omega)
  have av10 : (((n-u.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.U:ℤ)) := by
    exact_mod_cast (show (((n-u.1.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.U:ℤ)) by omega)
  have av11 : (((n-u.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.V:ℤ)) := by
    exact_mod_cast (show (((n-u.2.val):ℕ):ℤ)=(((n:ℤ)+1)-(p.V:ℤ)) by omega)
  have av12 : (((u.1.val-q.1.val):ℕ):ℤ)=((p.U:ℤ)-(p.X:ℤ)) := by
    exact_mod_cast (show (((u.1.val-q.1.val):ℕ):ℤ)=((p.U:ℤ)-(p.X:ℤ)) by omega)
  have av13 : (((u.2.val+1):ℕ):ℤ)=(p.V:ℤ) := by
    exact_mod_cast (show (((u.2.val+1):ℕ):ℤ)=(p.V:ℤ) by omega)
  cases qbit <;> cases zbit
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNno yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(n-m.1.val)*(q.2.val-m.2.val):ℕ):ℤ)) ≤ (n:ℤ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av4,av5,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,area,Nat.cast_add,Nat.cast_one] at ⊢
    omega
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYNyes yes no (r:=r) (q:=q) (z:=m) hr hq hz (by omega) (by omega)
    have hR : ((((anaFree yes no).card+(r.1.val+1)*(r.2.val+1)+(n-q.1.val)*(n-q.2.val)+(m.1.val-r.1.val)*(m.2.val+1):ℕ):ℤ)) ≤ (n:ℤ)^2 := by exact_mod_cast h
    simp only [av0,av1,av2,av3,av6,av7,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,area,Nat.cast_add,Nat.cast_one] at ⊢
    omega
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYno yes no (q:=q) (z:=u) hq hz (by omega)
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(n-u.1.val)*(n-u.2.val):ℕ):ℤ)) ≤ (n:ℤ)^2 := by exact_mod_cast h
    simp only [av8,av9,av10,av11,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,area,Nat.cast_add,Nat.cast_one] at ⊢
    omega
  · simp only [Bool.false_eq_true,ite_false,ite_true] at hq hz
    have h := anaYYyes yes no (q:=q) (z:=u) hq hz
    have hR : ((((anaFree yes no).card+(q.1.val+1)*(q.2.val+1)+(u.1.val-q.1.val)*(u.2.val+1):ℕ):ℤ)) ≤ (n:ℤ)^2 := by exact_mod_cast h
    simp only [av8,av9,av12,av13,Nat.cast_add,Nat.cast_mul] at hR
    simp only [Bool.false_eq_true,ite_false,ite_true,area,Nat.cast_add,Nat.cast_one] at ⊢
    omega

theorem siteFacts {n : ℕ} (hn : 0 < n) (p : Layout (n+1)) :
    anaDual (gRoot hn p)=gRoot hn p ∧ gRoot hn p≠gQuery hn p ∧
    gRoot hn p≠gPure hn p ∧ gQuery hn p≠gPure hn p ∧
    gRoot hn p≠gMix hn p ∧ gQuery hn p≠gMix hn p := by
  let r := gRoot hn p
  let q := gQuery hn p
  let u := gPure hn p
  let m := gMix hn p
  have hh := p.order
  push_cast at hh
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

theorem policyFacts {n : ℕ} (hn : 2 ≤ n) (p : Layout (n+1)) :
    ∃ site : List Bool → AnaGrid n, ∀ y : Fin 3 → Bool,
      (List.ofFn (Leaf.query site y)).Nodup ∧
      (((Leaf.upper (Leaf.noSites site y) \ Leaf.lower (Leaf.yesSites site y)).card:ℕ):ℤ)
        ≤ (n:ℤ)^2-area p (decide (y 0=y 1)) (decide (y 0=y 2)) := by
  have pos : 0 < n := by omega
  let site := policy pos p
  refine ⟨site,?_⟩
  intro y
  let yes := Leaf.yesSites site y
  let no := Leaf.noSites site y
  let r := gRoot pos p
  let q := gQuery pos p
  let u := gPure pos p
  let m := gMix pos p
  obtain ⟨dr,rq,ru,qu,rm,qm⟩ := siteFacts pos p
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
  have first : Leaf.query site y 0=r := by simp [Leaf.query,bits,site,policy,r]
  have second : Leaf.query site y 1=(if y 0 then q else anaDual q) := by
    cases h : y 0 <;> simp [Leaf.query,bits,site,policy,q,h]
  have third : Leaf.query site y 2=(if y 0 then (if y 1 then u else m)
      else anaDual (if !y 1 then u else m)) := by
    cases h : y 0 <;> cases k : y 1 <;> simp [Leaf.query,bits,site,policy,u,m,h,k]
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
  change ((anaFree yes no).card:ℤ) ≤ _
  have lift {s : Finset (AnaGrid n)} {z : AnaGrid n} (h : anaDual z ∈ s) : z ∈ s.image anaDual := by
    simpa only [anaDualSq] using Finset.mem_image_of_mem anaDual h
  cases a : y 0 with
  | true =>
    simp only [a,ite_true] at a0 a1 a2
    have g := positive pos p yes no (y 1) (y 2) a0 a1 a2
    cases e : y 1 <;> cases f : y 2 <;> simpa [a,e,f] using g
  | false =>
    simp only [a,Bool.false_eq_true,ite_false] at a0 a1 a2
    rw [← anaDualCard yes no]
    have adapt (v : Bool) : decide (false=v) = !v := by cases v <;> rfl
    rw [adapt,adapt]
    apply positive pos p (no.image anaDual) (yes.image anaDual) (!(y 1)) (!(y 2))
    · change r ∈ no.image anaDual
      rw [← dr]; exact Finset.mem_image_of_mem _ a0
    · cases b : y 1 <;> simp [b] at a1 <;> exact lift a1
    · cases b : y 1 <;> cases c : y 2 <;> simp [b,c] at a2 <;> exact lift a2

theorem mixedAt {X : Type*} [DecidableEq X] (site : List Bool → X) (y : Fin 3 → Bool)
    (i : Fin 3) (hne : y 0≠y i) : Leaf.mixed site y := by
  have yes {j : Fin 3} (h : y j = true) : (Leaf.yesSites site y).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)⟩
  have no {j : Fin 3} (h : y j = false) : (Leaf.noSites site y).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)⟩
  cases a : y 0 <;> cases b : y i
  · exact (hne (a.trans b.symm)).elim
  · exact ⟨yes b,no a⟩
  · exact ⟨yes a,no b⟩
  · exact (hne (a.trans b.symm)).elim

theorem budget_le_cost {S t z : ℕ} (hS : 3≤S) (ht : 2≤t) (p : Layout S) :
    (Mesh.budget S t z:ℤ) ≤ cost p (2*t+z-3) := by
  classical
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, S=b+2 := ⟨S-2,by omega⟩
  let r := 2*t+z-3
  obtain ⟨site,hs⟩ := policyFacts (by omega : 2≤b+1) p
  have prices (y : Fin 3 → Bool) :
      ((3+r*(Leaf.uncertain site y).card+(if Leaf.mixed site y then 0 else 1):ℕ):ℤ) ≤ cost p r := by
    let q := decide (y 0=y 1)
    let v := decide (y 0=y 2)
    have uq := (hs y).2
    change ((Leaf.uncertain site y).card:ℤ) ≤ ((b+1:ℕ):ℤ)^2 - area p q v at uq
    have sz : (((b+2:ℕ):ℤ)-1)^2=((b+1:ℕ):ℤ)^2 := by push_cast;ring
    have lc := leaf_le_cost p r q v
    rw [sz] at lc
    have mm : ((if Leaf.mixed site y then 0 else 1 : ℕ):ℤ) ≤ (if q && v then (1:ℤ) else 0) := by
      by_cases hq : y 0=y 1
      · by_cases hv : y 0=y 2
        · have eq1 : q=true := decide_eq_true hq
          have eq2 : v=true := decide_eq_true hv
          rw [eq1,eq2]
          split <;> norm_num
        · simp [v,hv,mixedAt site y 2 hv]
      · simp [q,hq,mixedAt site y 1 hq]
    have mr := mul_le_mul_of_nonneg_left uq (Int.natCast_nonneg r)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact (add_le_add (add_le_add_right mr 3) mm).trans lc
  have nn : 0≤cost p r := (Int.natCast_nonneg _).trans (prices fun _ => false)
  have be : Mesh.budget (b+2) t z ≤ (cost p r).toNat := by
    apply (Mesh.budgetSpec (by omega : 0<b) ht _).mp
    apply (Mesh.mesh_recover ..).mpr
    apply Leaf.recoverByLeaf (Mesh.small b) (Mesh.large b) Mesh.smallest Mesh.largest
      Mesh.bAt Mesh.fAt Mesh.sepAt t z _ ht site (fun y => (hs y).1)
    intro y _
    change 3+r*(Leaf.uncertain site y).card+_ ≤ _
    have := prices y
    omega
  change (Mesh.budget (b+2) t z:ℤ) ≤ cost p r
  exact (Int.ofNat_le.mpr be).trans_eq (Int.toNat_of_nonneg nn)
end Price2675

namespace Price2675

def layoutMatch {b : ℕ} (site : List Bool → Grid.Cell (b+1)) (v : Grid.Cell (b+1)) (p : Layout (b+2)) : Prop :=
  ((site []).1.val:ℤ)+1=p.A ∧ ((site [true]).1.val:ℤ)+1=p.X ∧ ((site [true]).2.val:ℤ)+1=p.Y ∧
  ((site [true,true]).1.val:ℤ)+1=p.U ∧ ((site [true,true]).2.val:ℤ)+1=p.V ∧
  (v.1.val:ℤ)+1=p.M ∧ (v.2.val:ℤ)+1=p.L

theorem grid_areas {b : ℕ} {site : List Bool → Grid.Cell (b+1)} {v : Grid.Cell (b+1)}
    {p : Layout (b+2)} (hm : layoutMatch site v p) :
    let r := Grid.coords ((site []).1,(site []).1.rev)
    let q := Grid.coords (site [true])
    let u := Grid.coords (site [true,true])
    let w := Grid.coords v
    let S := (b:ℚ)+2
    polTriple r q u * S^2 = (area p true true:ℚ) ∧
    (polPair r q+polRect (polRef u))*S^2 = (area p true false:ℚ) ∧
    (polPair r w+polRect (polRef q))*S^2 = (area p false true:ℚ) ∧
    (polRect r+polPair (polRef q) (polRef w))*S^2 = (area p false false:ℚ) := by
  obtain ⟨ar,x,y,i,j,a,h⟩ := hm
  let S := (b:ℚ)+2
  have pos : 0<S := by dsimp [S]; positivity
  have sp : S≠0 := ne_of_gt pos
  let Z := ((b+2:ℕ):ℤ)
  have cS : (Z:ℚ)=S := by simp [Z,S]
  have ord := p.order
  have ax : (p.A:ℚ) ≤ p.X := by exact_mod_cast (show p.A≤p.X by omega)
  have ry : S-(p.A:ℚ) ≤ p.Y := by rw [←cS]; exact_mod_cast (show Z-p.A≤p.Y by dsimp [Z];omega)
  have xu : (p.X:ℚ) ≤ p.U := by exact_mod_cast (show p.X≤p.U by omega)
  have vy : (p.V:ℚ) ≤ p.Y := by exact_mod_cast (show p.V≤p.Y by omega)
  have xm : (p.X:ℚ) ≤ p.M := by exact_mod_cast (show p.X≤p.M by omega)
  have lr : (p.L:ℚ) ≤ S-p.A := by rw [←cS]; exact_mod_cast (show p.L≤Z-p.A by dsimp [Z];omega)
  have up : 1-(p.A:ℚ)/S = (S-p.A)/S := by field_simp
  have rc := MidRigid.rectCost S p.A p.X p.Y p.U p.V p.M p.L pos
    ⟨div_le_div_of_nonneg_right ax pos.le,by rw [up]; exact div_le_div_of_nonneg_right ry pos.le⟩
    (div_le_div_of_nonneg_right xu pos.le) (div_le_div_of_nonneg_right vy pos.le)
    (div_le_div_of_nonneg_right xm pos.le) (by rw [up]; exact div_le_div_of_nonneg_right lr pos.le)
  have uval (k : Fin (b+1)) (m : ℤ) (val : (k.val:ℤ)+1=m) :
      Grid.unitPos k = (m:ℚ)/S := by rw [←val]; simp [Grid.unitPos,S]; ring_nf
  simp only [Grid.coords,Grid.unitRev,uval _ _ ar,uval _ _ x,uval _ _ y,uval _ _ i,uval _ _ j,uval _ _ a,uval _ _ h]
  simpa only [area,ite_true,ite_false,Bool.false_eq_true,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_ofNat,S] using rc

theorem pure_le {b r cap : ℕ} (site : List Bool → Grid.Cell (b+1)) (hp : Grid.queryPrice b r cap site)
    (light : (site []).1.val+(site []).2.val+2≤(b+1)+1) (v : Grid.Cell (b+1))
    (p : Layout (b+2)) (hm : layoutMatch site v p) :
    3+(r:ℤ)*(((b:ℤ)+1)^2-area p true true)+1≤(cap:ℤ) := by
  classical
  have hA := (grid_areas hm).1
  obtain ⟨ar,x,y1,i,j,_,_⟩ := hm
  let n := b+1
  let root := site []
  let q := site [true]
  let u := site [true,true]
  let cp : Grid.Cell n := (root.1,root.1.rev)
  let y : Fin 3 → Bool := fun _ => true
  have yi : Grid.three true true true=y := by funext j; fin_cases j <;> rfl
  have emptyNo : Leaf.noSites site y=∅ := by simp [Leaf.noSites,y]
  have univ : Leaf.upper (Leaf.noSites site y)=Finset.univ := by rw [emptyNo]; ext; simp [Leaf.upper]
  have good : Leaf.compatible site y := by unfold Leaf.compatible; rw [univ]; exact Finset.subset_univ _
  have pCost := hp.2 y good
  have ord := p.order
  push_cast at ord
  have avoid : ∀ k, Leaf.query site y k≠Mesh.large b := by
    intro k h
    have xh := congrArg (fun u : Grid.Cell (b+1) => u.1.val) h
    have yh := congrArg (fun u : Grid.Cell (b+1) => u.2.val) h
    fin_cases k
    · change (site []).1.val=b at xh; omega
    · change (site [true]).1.val=b at xh; omega
    · change (site [true,true]).2.val=b at yh; omega
  rw [Leaf.pureTip_true (Mesh.small b) (Mesh.large b) site avoid] at pCost
  let D := Leaf.lower (Leaf.yesSites site y)
  let K := Grid.down cp ∪ Grid.down q ∪ Grid.down u
  have eqD : D=Grid.down root ∪ Grid.down q ∪ Grid.down u := by
    have f := (Grid.prefixSets site true true true).1
    rw [yi] at f
    simpa [D,root,q,u,Grid.forcedDn,Grid.addDown] using f
  have ord : root≤cp := by
    refine ⟨le_rfl,?_⟩
    change (site []).2.val≤(b+1)-((site []).1.val+1)
    omega
  have dk : D⊆K := by
    rw [eqD]
    apply Finset.union_subset_union_left
    apply Finset.union_subset_union_left
    intro u mem
    exact Grid.memDown.mpr ((Grid.memDown.mp mem).trans ord)
  have ck : (K.card:ℤ)=area p true true := by
    have card := Grid.tripleD cp q u
    change (K.card:ℚ)=Grid.square n*polTriple (Grid.coords cp) (Grid.coords q) (Grid.coords u) at card
    have sz : Grid.square n=((b:ℚ)+2)^2 := by simp [Grid.square,n]; ring
    rw [sz,mul_comm] at card
    exact_mod_cast card.trans hA
  have nn : ((Finset.univ : Finset (Grid.Cell n)).card)=n^2 := by simp [Grid.Cell,pow_two]
  have free : (Leaf.uncertain site y).card+D.card=n^2 := by
    unfold Leaf.uncertain
    rw [univ]
    change ((Finset.univ : Finset (Grid.Cell n)) \ D).card+D.card=_
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D),nn]
  have dc : (D.card:ℤ)≤area p true true := by rw [←ck]; exact_mod_cast Finset.card_le_card dk
  have cc : (3:ℤ)+r*((Leaf.uncertain site y).card:ℤ)+1≤cap := by exact_mod_cast pCost
  have fc : ((Leaf.uncertain site y).card:ℤ)+(D.card:ℤ)=((b:ℤ)+1)^2 := by exact_mod_cast free
  have mu := mul_le_mul_of_nonneg_left (show ((b:ℤ)+1)^2-area p true true≤(Leaf.uncertain site y).card by omega) (Int.natCast_nonneg r)
  omega

theorem cost_le_budget {b t z : ℕ} (ht : 2≤t) (site : List Bool → Grid.Cell (b+1))
    (hp : Grid.queryPrice b (2*t+z-3) (Mesh.budget (b+2) t z) site)
    (light : (site []).1.val+(site []).2.val+2≤(b+1)+1) (v : Grid.Cell (b+1))
    (p : Layout (b+2)) (hm : layoutMatch site v p)
    (sc : ((Pell2608.targetCount (b+1) (2*t+z-3) (Mesh.budget (b+2) t z):ℕ):ℚ)/(((b+1:ℕ):ℚ)+1)^2 ≤ min
      (polYesYes (Grid.coords ((site []).1,(site []).1.rev)) (Grid.coords (site [true])) (Grid.coords (site [true,true])))
      (polYesNo (Grid.coords ((site []).1,(site []).1.rev)) (Grid.coords (site [true])) (Grid.coords v))) :
    cost p (2*t+z-3)≤(Mesh.budget (b+2) t z:ℤ) := by
  let r := 2*t+z-3
  let cap := Mesh.budget (b+2) t z
  let B := Pell2608.targetCount (b+1) r cap
  let k := ((b:ℚ)+2)^2
  have kp : 0<k := by dsimp [k]; positivity
  have s2 : (((b+1:ℕ):ℚ)+1)^2=k := by dsimp [k]; push_cast;ring
  change (B:ℚ)/_ ≤ _ at sc
  rw [s2] at sc
  have sc1 := sc.trans (min_le_left _ _)
  have sc2 := sc.trans (min_le_right _ _)
  unfold polYesYes at sc1
  unfold polYesNo at sc2
  have ⟨e1,e2,e3,e4⟩ := grid_areas hm
  have factor (f : ℚ) (V : ℤ) (h : (B:ℚ)/k≤f) (eq : f*k=(V:ℚ)) :
      3+(r:ℤ)*(((b:ℤ)+1)^2-V) ≤ (cap:ℤ) := by
    have l := ((div_le_iff₀ kp).mp h).trans_eq eq
    have lv : (B:ℤ)≤V := by exact_mod_cast l
    have lvR : (B:ℝ)≤V := by exact_mod_cast lv
    have hcap := Nat.le_ceil (((b+1:ℕ):ℝ)^2-((cap:ℝ)-3)/r)
    change _≤(B:ℝ) at hcap
    have hr : (0:ℝ)<r := by exact_mod_cast (show 0<r by dsimp [r];omega)
    have dif : ((b:ℝ)+1)^2-(V:ℝ) ≤ ((cap:ℝ)-3)/r := by
      push_cast at hcap; linarith
    have l := (le_div_iff₀ hr).mp dif
    have result : (3:ℝ)+r*(((b:ℝ)+1)^2-(V:ℝ)) ≤ cap := by linarith only [l]
    exact_mod_cast result
  have f2 := factor _ _ (sc1.trans (min_le_right _ _)) e2
  have f3 := factor _ _ (sc2.trans (min_le_left _ _)) e3
  have f4 := factor _ _ (sc2.trans (min_le_right _ _)) e4
  have f1 := pure_le site hp light v p hm
  change 3+(r:ℤ)*(((b:ℤ)+1)^2-area p true true)+1≤(cap:ℤ) at f1
  change cost p r≤(cap:ℤ)
  unfold cost
  have sz : (((b+2:ℕ):ℤ)-1)^2=((b:ℤ)+1)^2 := by push_cast;ring
  rw [sz]
  simp only [area,Bool.false_eq_true,ite_false,ite_true] at f1 f2 f3 f4
  rw [←le_sub_iff_add_le'] 
  apply max_le
  · apply max_le <;> linarith only [f1,f2]
  · rcases le_total ((p.M-p.A)*p.L) ((((b+2:ℕ):ℤ)-p.M)*(p.Y-p.L)) with h|h
    · rw [min_eq_left h]; linarith only [f3]
    · rw [min_eq_right h]; linarith only [f4]
end Price2675

namespace Price2675
open Strip2675

def postedPrice (S r : ℕ) (q u w : ℤ×ℤ) (A : ℤ) : ℤ :=
  let s := (S:ℤ)
  let X := q.1
  let Y := q.2
  let i := (s+X+u.1)/2
  let j := (s+u.2)/2
  let a := (s+A+w.1)/2
  let b := (Y+w.2)/2
  let old := A*(s-A)+(s-X)*(s-Y)
  let cells := (s-1)^2
  3+max (max (r*(cells-X*Y-(i-X)*j)+1) (r*(cells-X*Y-(s-i)*(s-j))))
    (r*(cells-old-min ((a-A)*b) ((s-a)*(Y-b))))

theorem shapeUpper {S B t z : ℕ} (hs : 3≤S) (ht : 2≤t)
    {q u w : ℤ×ℤ} {A : ℤ} (hf : shape B S q u w A) :
    (Mesh.budget S t z:ℤ)≤postedPrice S (2*t+z-3) q u w A := by
  obtain ⟨_,_,_,_,a₁,a₂,a₃,a₄,a₅,a₆,_,_,_,_,rest⟩ := hf
  let p : Layout S := ⟨A,q.1,q.2,((S:ℤ)+q.1+u.1)/2,((S:ℤ)+u.2)/2,
    ((S:ℤ)+A+w.1)/2,(q.2+w.2)/2,⟨a₁,a₂,a₃,a₄,a₅,a₆,rest⟩⟩
  exact budget_le_cost hs ht p

theorem reopenShape {S B r : ℕ} (p : Layout S)
    (hS : 100≤(S:ℤ)) (hH : 1 ≤ scale S) (hsmall : 200*((B:ℝ)*scale S)≤S)
    (qw : win B (scale S) th (h*S) (x*S) (p.X,p.Y))
    (uw : win B (scale S) (x-1) 0 0 (2*p.U-S-p.X,2*p.V-S))
    (ww : win B (scale S) mu 0 0 (2*p.M-S-p.A,2*p.L-p.Y)) :
    ∃ A : ℤ, shape B S (p.X,p.Y) (2*p.U-S-p.X,2*p.V-S) (2*p.M-S-p.A,2*p.L-p.Y) A ∧
      postedPrice S r (p.X,p.Y) (2*p.U-S-p.X,2*p.V-S) (2*p.M-S-p.A,2*p.L-p.Y) A≤cost p r := by
  let q : ℤ×ℤ := (p.X,p.Y)
  let u : ℤ×ℤ := (2*p.U-S-p.X,2*p.V-S)
  let w : ℤ×ℤ := (2*p.M-S-p.A,2*p.L-p.Y)
  have hi : 2*p.U=(S:ℤ)+p.X+u.1 := by dsimp [u];ring
  have hj : 2*p.V=(S:ℤ)+u.2 := by dsimp [u];ring
  have ha : 2*p.M=(S:ℤ)+p.A+w.1 := by dsimp [w];ring
  have hb : 2*p.L=p.Y+w.2 := by dsimp [w];ring
  obtain ⟨he,xe,te,me⟩ := Opening2675.constants h x rfl rfl
  have qw' : |(q.2:ℝ)-h*(S:ℤ)| ≤ (B:ℝ)*scale S ∧
      |(q.1:ℝ)-x*(S:ℤ)-th*((q.2:ℝ)-h*(S:ℤ))| *scale S ≤ B := by
    simpa only [q,Strip2675.win,Int.cast_natCast] using qw
  obtain ⟨hx,hy,hu₁,hu₂,hw₁,hw₂⟩ := Opening2675.coarse (s:=(S:ℤ)) (q:=q) (u:=u) (w:=w)
    (Int.natCast_nonneg _) (Nat.cast_nonneg _) hH (by simpa only [Int.cast_natCast] using hsmall)
    he xe te me qw' uw ww
  obtain ⟨A,a,xa,ch,ord,cheap⟩ := Opening2675.reopen (Int.natCast_nonneg r) hS hx hy hu₁ hu₂ hw₁ hw₂ hi hj ha hb
  have iu : ((S:ℤ)+q.1+u.1)/2=p.U := by change ((S:ℤ)+p.X+u.1)/2=p.U;omega
  have ju : ((S:ℤ)+u.2)/2=p.V := by omega
  have aw : ((S:ℤ)+A+w.1)/2=a := by omega
  have bw : (q.2+w.2)/2=p.L := by change (p.Y+w.2)/2=p.L;omega
  change ∃ A, shape B S q u w A ∧ postedPrice S r q u w A≤cost p r
  refine ⟨A,?_,?_⟩
  · unfold shape
    dsimp only
    rw [iu,ju,aw,bw]
    exact ⟨qw,uw,ww,ch,ord.1,ord.2.1,ord.2.2.1,ord.2.2.2.1,ord.2.2.2.2.1,
      ord.2.2.2.2.2.1,hi,hj,xa,hb,ord.2.2.2.2.2.2⟩
  · unfold postedPrice cost
    dsimp only
    rw [iu,ju,aw,bw]
    have eq (k a b : ℤ) : k-(a+b)=k-a-b := by omega
    have obtained := cheap (p.X*p.Y+(p.U-p.X)*p.V) (p.X*p.Y+((S:ℤ)-p.U)*(S-p.V)) (((S:ℤ)-1)^2)
    simpa only [q,eq] using obtained

theorem priceEquiv {B S t z cap : ℕ} (hS : 100≤(S:ℤ)) (ht : 2≤t) (hH : 1 ≤ scale S)
    (hsmall : 200*((B:ℝ)*scale S)≤S)
    (opts : ∃ p : Layout S,
      win B (scale S) th (h*S) (x*S) (p.X,p.Y) ∧
      win B (scale S) (x-1) 0 0 (2*p.U-S-p.X,2*p.V-S) ∧
      win B (scale S) mu 0 0 (2*p.M-S-p.A,2*p.L-p.Y) ∧
      cost p (2*t+z-3)≤(Mesh.budget S t z:ℤ))
    (F : Finset ((ℤ×ℤ) × (ℤ×ℤ) × (ℤ×ℤ) × ℤ))
    (mem : ∀ q u w A, (q,u,w,A)∈F ↔ shape B S q u w A) :
    Mesh.budget S t z≤cap ↔ ∃ q u w A, (q,u,w,A)∈F ∧ postedPrice S (2*t+z-3) q u w A≤(cap:ℤ) := by
  constructor
  · intro hq
    obtain ⟨p,qw,uw,ww,cheap⟩ := opts
    obtain ⟨A,good,le⟩ := reopenShape (r:=2*t+z-3) p hS hH hsmall qw uw ww
    exact ⟨_,_,_,A,(mem _ _ _ _).mpr good,le.trans (cheap.trans (Int.ofNat_le.mpr hq))⟩
  · rintro ⟨q,u,w,A,inF,le⟩
    exact Int.ofNat_le.mp ((shapeUpper (by omega) ht ((mem q u w A).mp inF)).trans le)

end Price2675

namespace Price2675
open Strip2675

theorem rawOrderBounds {s A X Y U V M L : ℤ} {u w : ℤ×ℤ} (hs : 100 ≤ s)
    (hA : 40*s ≤ 100*A ∧ 100*A ≤ 43*s)
    (hX : 48*s ≤ 100*X ∧ 100*X ≤ 55*s) (hY : 68*s ≤ 100*Y ∧ 100*Y ≤ 73*s)
    (hu₁ : 25*|u.1| ≤ s) (hu₂ : 25*|u.2| ≤ s) (hw₁ : 25*|w.1| ≤ s) (hw₂ : 25*|w.2| ≤ s)
    (hi : 2*U=s+X+u.1) (hj : 2*V=s+u.2) (ha : 2*M=s+A+w.1) (hb : 2*L=Y+w.2) :
    1 ≤ A ∧ 2*A ≤ s ∧ A<X ∧ X<Y ∧ s-A<Y ∧ Y<s ∧ X<U ∧ U<s ∧ 0<V ∧ V<Y ∧ X<M ∧ M<s ∧ 0<L ∧ L<s-A := by
  have lu := neg_abs_le u.1
  have lv := neg_abs_le u.2
  have lm := neg_abs_le w.1
  have ll := neg_abs_le w.2
  have gu := le_abs_self u.1
  have gv := le_abs_self u.2
  have gm := le_abs_self w.1
  have gl := le_abs_self w.2
  repeat' apply And.intro
  all_goals omega

theorem rawOrder {S B : ℕ} {A X Y U V M L : ℤ}
    (hH : 1 ≤ scale S) (hBig : 10^12*scale S ≤ (S:ℝ)) (hsmall : 200*((B:ℝ)*scale S) ≤ S)
    (aNear : |(A:ℝ)-(1/2-h/8)*S| ≤ 260*scale S)
    (qw : win B (scale S) th (h*S) (x*S) (X,Y))
    (uw : win B (scale S) (x-1) 0 0 (2*U-S-X,2*V-S))
    (ww : win B (scale S) mu 0 0 (2*M-S-A,2*L-Y)) :
    1 ≤ A ∧ 2*A ≤ S ∧ A<X ∧ X<Y ∧ (S:ℤ)-A<Y ∧ Y<S ∧
      X<U ∧ U<S ∧ 0<V ∧ V<Y ∧ X<M ∧ M<S ∧ 0<L ∧ L<(S:ℤ)-A := by
  let q : ℤ×ℤ := (X,Y)
  let u : ℤ×ℤ := (2*U-S-X,2*V-S)
  let w : ℤ×ℤ := (2*M-S-A,2*L-Y)
  have hsR : (100:ℝ) ≤ S := by linarith only [hH,hBig]
  have hs : (100:ℤ) ≤ S := by exact_mod_cast hsR
  obtain ⟨he,xe,te,me⟩ := Opening2675.constants h x rfl rfl
  have qw' : |(q.2:ℝ)-h*(S:ℤ)| ≤ (B:ℝ)*scale S ∧
      |(q.1:ℝ)-x*(S:ℤ)-th*((q.2:ℝ)-h*(S:ℤ))| *scale S ≤ B := by
    simpa only [q,Strip2675.win,Int.cast_natCast] using qw
  obtain ⟨hx,hy,hu₁,hu₂,hw₁,hw₂⟩ := Opening2675.coarse (s:=(S:ℤ)) (q:=q) (u:=u) (w:=w)
    (Int.natCast_nonneg _) (Nat.cast_nonneg _) hH (by simpa only [Int.cast_natCast] using hsmall)
    he xe te me qw' uw ww
  have hAlo : (40:ℝ)*S ≤ 100*(A:ℝ) := by
    nlinarith only [(abs_le.mp aNear).1,hBig,mul_le_mul_of_nonneg_right he.2 (Nat.cast_nonneg S (α:=ℝ))]
  have hAhi : (100:ℝ)*A ≤ 43*(S:ℝ) := by
    nlinarith only [(abs_le.mp aNear).2,hBig,mul_le_mul_of_nonneg_right he.1 (Nat.cast_nonneg S (α:=ℝ))]
  exact rawOrderBounds hs ⟨by exact_mod_cast hAlo,by exact_mod_cast hAhi⟩ hx hy hu₁ hu₂ hw₁ hw₂
    (by dsimp [u,q];ring) (by dsimp [u];ring) (by dsimp [w];ring) (by dsimp [w,q];ring)

end Price2675

namespace Price2675
open Strip2675

theorem scales (B : ℕ) : ∃ N : ℕ, 100≤N ∧ ∀ S : ℕ, N≤S →
    10^18≤S ∧ 1 ≤ scale S ∧ 10^12*scale S≤(S:ℝ) ∧ 200*((B:ℝ)*scale S)≤S := by
  let M := 10^12+200*B+1
  refine ⟨max (10^18) (M^3),by omega,?_⟩
  intro S large
  have l : M^3≤S := (le_max_right ..).trans large
  have cast : (M:ℝ)^3≤(S:ℝ) := by exact_mod_cast l
  rw [←scaleCube S] at cast
  have m : (M:ℝ) ≤ scale S := (Odd.pow_le_pow (by decide : Odd 3)).mp cast
  have size : (10:ℝ)^12+200*(B:ℝ)+1 ≤ scale S := by exact_mod_cast m
  have bn := Nat.cast_nonneg B (α:=ℝ)
  have hp : 1 ≤ scale S := by linarith only [size,bn]
  have k : (10:ℝ)^12 ≤ scale S := by linarith only [size,bn]
  have b : 200*(B:ℝ) ≤ scale S := by linarith only [size]
  have sq : (scale S)^2 ≤ (scale S)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (scale S)) (sub_nonneg.mpr hp)]
  refine ⟨(le_max_left ..).trans large,hp,?_,?_⟩
  · rw [←scaleCube S]
    nlinarith only [mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ scale S),sq]
  · rw [←scaleCube S]
    nlinarith only [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ scale S),sq]

theorem optWitnesses
    (nearPrice : ∀ {b t z : ℕ}, 1000000000000000000≤b+2 → 2≤t →
      polCubic anaHeight*((b:ℝ)+2)^2-6501*((b:ℝ)+2)^(2/3:ℝ) ≤
        (Pell2608.targetCount (b+1) (2*t+z-3) (Mesh.budget (b+2) t z):ℝ)) :
    ∃ B N : ℕ, 100≤N ∧ ∀ S : ℕ, N≤S → 1 ≤ scale S ∧ 200*((B:ℝ)*scale S)≤S ∧
      ∀ t z : ℕ, 2≤t → ∃ p : Layout S,
        win B (scale S) th (h*S) (x*S) (p.X,p.Y) ∧
        win B (scale S) (x-1) 0 0 (2*p.U-S-p.X,2*p.V-S) ∧
        win B (scale S) mu 0 0 (2*p.M-S-p.A,2*p.L-p.Y) ∧
        cost p (2*t+z-3)≤(Mesh.budget S t z:ℤ) := by
  obtain ⟨B,wins⟩ := regionWindows
  obtain ⟨N,n100,lim⟩ := scales B
  refine ⟨B,N,n100,?_⟩
  intro S hN
  obtain ⟨lb,hH,hBig,small⟩ := lim S hN
  refine ⟨hH,small,?_⟩
  intro t z ht
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, S=b+2 := ⟨S-2,by omega⟩
  let S := b+2
  let r := 2*t+z-3
  let score := Pell2608.targetCount (b+1) r (Mesh.budget S t z)
  have hb : 0<b := by omega
  have rp : 0<r := by dsimp [r];omega
  obtain ⟨site,prices,sorted,light⟩ := Grid.orientedBudget (z:=z) hb ht
  obtain ⟨v,half,sc⟩ := Grid.subtreeAreas (B:=score) site light sorted (Pell2608.targetLe rp prices)
  let A := ((site []).1.val:ℤ)+1
  let X := ((site [true]).1.val:ℤ)+1
  let Y := ((site [true]).2.val:ℤ)+1
  let U := ((site [true,true]).1.val:ℤ)+1
  let V := ((site [true,true]).2.val:ℤ)+1
  let M := (v.1.val:ℤ)+1
  let L := (v.2.val:ℤ)+1
  let H := scale S
  have scast : ((b+1:ℕ):ℝ)+1=(S:ℝ) := by dsimp [S]; push_cast;ring
  have scastZ : ((b+1:ℕ):ℤ)+1=(S:ℤ) := by dsimp [S]; push_cast;ring
  have rb : ((b:ℝ)+2)^(2/3:ℝ)=H^2 := by
    dsimp only [H,scale,S]
    push_cast
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  have hNear := nearPrice (b:=b) (z:=z) lb ht
  rw [rb] at hNear
  have near : polCubic anaHeight*(((b+1:ℕ):ℝ)+1)^2-6501*H^2 ≤ (score:ℝ) := by
    simpa only [score,r,S,Nat.cast_add,Nat.cast_one,show (b:ℝ)+1+1=(b:ℝ)+2 by ring] using hNear
  have reg := Local2675.gridRegion (site []).1 (site [true]) (site [true,true]) v score
    hH (by rw [scast];exact hBig) (by rw [scast];exact scaleCube S) half near sc
  rw [scastZ] at reg
  change Local2675.Region (S:ℤ) A X Y U V M L H at reg
  obtain ⟨qw,uw',ww'⟩ := wins S A X Y U V M L hH hBig reg
  have da := reg.opening
  simp only [Int.cast_natCast] at da
  have old := rawOrder hH hBig small da qw uw' ww'
  let p : Layout S := ⟨A,X,Y,U,V,M,L,old⟩
  refine ⟨p,qw,uw',ww',?_⟩
  exact cost_le_budget ht site prices light v p ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ sc

end Price2675

end PEqualNP.Outside.L_lib_2675

open PEqualNP.Outside.L_lib_2675

theorem PEqualNP.Outside.L_lib_2675 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
 (∃ B K N : Nat, 3 ≤ N ∧ ∀ S : Nat, N ≤ S →
   let s : ℤ := S
   let h : ℝ := (75-Real.sqrt 5209)/4
   let x : ℝ := 4/3-7*h/6+h^2/48
   let θ : ℝ := -7/6+h/24
   let H : ℝ := (S : ℝ)^(1/3 : ℝ)
   let window := fun (a y₀ x₀ : ℝ) (p : ℤ × ℤ) =>
     |(p.2 : ℝ)-y₀| ≤ (B : ℝ)*H ∧ |(p.1 : ℝ)-x₀-a*((p.2 : ℝ)-y₀)| * H ≤ B
   let shape := fun (q u w : ℤ × ℤ) (A : ℤ) =>
     let X := q.1
     let Y := q.2
     let i := (s+X+u.1)/2
     let j := (s+u.2)/2
     let a := (s+A+w.1)/2
     let b := (Y+w.2)/2
     window θ (h*S) (x*S) q ∧ window (x-1) 0 0 u ∧
       window (-(1/(2*h)+1/8)) 0 0 w ∧
       (|8*A-4*s+Y-w.2| ≤ 16 ∨ |8*A-4*s+Y+w.2| ≤ 16 ∨
         (w.2 ≠ 0 ∧ |(s-A)*w.2+Y*w.1| ≤ 2*|w.2|)) ∧
       1 ≤ A ∧ 2*A ≤ s ∧ A < X ∧ X < Y ∧ s-A < Y ∧ Y < s ∧
       2*i = s+X+u.1 ∧ 2*j = s+u.2 ∧ 2*a = s+A+w.1 ∧ 2*b = Y+w.2 ∧
       X < i ∧ i < s ∧ 0 < j ∧ j < Y ∧ X < a ∧ a < s ∧ 0 < b ∧ b < s-A
   ∃ F : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × ℤ),
     (∀ q u w A, (q,u,w,A) ∈ F ↔ shape q u w A) ∧ F.card ≤ K ∧
     ∀ t z cap : Nat, 2 ≤ t →
       let r : ℤ := (2*t+z-3 : Nat)
       Q S t z ≤ cap ↔ ∃ q u w A, (q,u,w,A) ∈ F ∧
         let X := q.1
         let Y := q.2
         let i := (s+X+u.1)/2
         let j := (s+u.2)/2
         let a := (s+A+w.1)/2
         let b := (Y+w.2)/2
         let old := A*(s-A)+(s-X)*(s-Y)
         let cells := (s-1)^2
         3+max (max (r*(cells-X*Y-(i-X)*j)+1) (r*(cells-X*Y-(s-i)*(s-j))))
           (r*(cells-old-min ((a-A)*b) ((s-a)*(Y-b)))) ≤ (cap : ℤ))) := by
  classical
  refine ⟨Mesh.budget,fun _ hb => Mesh.physicalBudget hb,?_⟩
  obtain ⟨B,N,n100,opts⟩ := Price2675.optWitnesses @Price2675.benchmark
  obtain ⟨K,Nf,_,family⟩ := Strip2675.shapeFinite B
  refine ⟨B,K,max N Nf,by omega,?_⟩
  intro S large
  obtain ⟨F,mem,card⟩ := family S (by omega)
  obtain ⟨hH,hsmall,good⟩ := opts S (by omega)
  refine ⟨F,mem,card,?_⟩
  intro t z cap ht
  exact Price2675.priceEquiv (by exact_mod_cast (show 100≤S by omega)) ht hH hsmall (good t z ht) F mem
