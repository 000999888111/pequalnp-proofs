import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2931

def WallOK (kind : Fin 4) (d : ℤ) : Prop :=
  if kind=0 then d.natAbs≤1 else if kind=1 then d.natAbs=1 else if kind=2 then d=1 else d=0

def Links {N q : ℕ} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (x y : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x))

structure Network (n d r N q : ℕ) where
  source : Fin N
  port : (Fin n × Fin d) → Fin N
  tail : Fin q → Fin N
  head : Fin q → Fin N
  kind : Fin q → Fin 4
  group : Fin N → Fin (r+1)
  inj : Function.Injective port
  offSource : ∀ i, port i ≠ source
  sourceGroup : group source=0
  portGroup : ∀ i, group (port i)=0
  components : ∀ x y, Relation.ReflTransGen (Links tail head kind) x y ↔ group x=group y

namespace Network

variable {n d r N q : ℕ}

def diff (G : Network n d r N q) (h : Fin N → ℤ) (e : Fin q) : ℤ :=
  h (G.head e)-h (G.tail e)

def cost (G : Network n d r N q) (toll : Fin q → ℤ → ℕ) (h : Fin N → ℤ) : ℕ :=
  ∑ e : Fin q, toll e (G.diff h e)

structure Fit (G : Network n d r N q) (S : Finset (Fin n × Fin d)) (h : Fin N → ℤ) : Prop where
  anchor : h G.source=0
  ports : ∀ i, h (G.port i)=(if i∈S then 2 else 0)
  range : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (G.kind e) (G.diff h e)

end Network

end PEqualNP.Outside.L_lib_2931

namespace PEqualNP.Outside.L_lib_2931

def riseStep (u v : Fin 3) : ℤ := if (u.val+1) % 3=v.val then 1 else -1

def Winding (f : ℕ→Fin 3) (z : ℤ) : Prop :=
  f 0=0 ∧ f 12=0 ∧ (∀ t<12, f t≠f (t+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (f t) (f (t+1)))=6*z

private def word (k : Fin 5) (t : ℕ) : Fin 3 :=
  Fin.ofNat 3 (if t≤3*k.val then t else 6*k.val+36-t)

private theorem word_ok : ∀ k : Fin 5,
    word k 0=0 ∧ word k 12=0 ∧
    (∀ t : Fin 12, word k t.val≠word k (t.val+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (word k t) (word k (t+1)))=6*((k.val:ℤ)-2) := by
  decide +kernel

theorem winding_iff (z : ℤ) : (∃ f, Winding f z) ↔ -(2:ℤ)≤z ∧ z≤2 := by
  constructor
  · rintro ⟨f,_,_,_,sum⟩
    have unit (t : ℕ) : -(1:ℤ)≤riseStep (f t) (f (t+1)) ∧ riseStep (f t) (f (t+1))≤1 := by
      unfold riseStep
      split <;> norm_num
    have lo := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).1)
    have hi := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).2)
    rw [sum] at lo hi
    norm_num at lo hi
    omega
  · intro ⟨lo,hi⟩
    let k : Fin 5 := ⟨(z+2).toNat,by omega⟩
    have value : (k.val:ℤ)-2=z := by dsimp [k]; omega
    obtain ⟨s,t,proper,total⟩ := word_ok k
    exact ⟨word k,s,t,fun u hu => proper ⟨u,hu⟩,value ▸ total⟩

namespace Network

variable {n d r N q : ℕ}

def Draw (G : Network n d r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n × Fin d)) (B : ℕ) : Prop :=
  ∃ (h : Fin N→ℤ) (f : Fin N→ℕ→Fin 3) (mid : Fin q→Fin 3),
    h G.source=0 ∧ (∀ i, h (G.port i)=(if i∈S then 2 else 0)) ∧
    (∀ v, Winding (f v) (h v)) ∧
    (∀ e, mid e≠f (G.tail e) 12 ∧ mid e≠f (G.head e) 12 ∧
      WallOK (G.kind e) (G.diff h e)) ∧ G.cost toll h≤B

theorem draw_iff (G : Network n d r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n × Fin d)) (B : ℕ) :
    G.Draw toll S B ↔ ∃ h, G.Fit S h ∧ G.cost toll h≤B := by
  constructor
  · rintro ⟨h,f,_mid,anchor,ports,rise,walls,cost⟩
    exact ⟨h,⟨anchor,ports,fun v => (winding_iff _).mp ⟨f v,rise v⟩,
      fun e => (walls e).2.2⟩,cost⟩
  · rintro ⟨h,fit,cost⟩
    have glyphs (v : Fin N) := (winding_iff _).mpr (fit.range v)
    choose f wf using glyphs
    refine ⟨h,f,fun _ => 1,fit.anchor,fit.ports,wf,?_,cost⟩
    intro e
    refine ⟨?_,?_,fit.walls e⟩
    · rw [(wf (G.tail e)).2.1]
      change (1 : Fin 3)≠0
      decide
    · rw [(wf (G.head e)).2.1]
      change (1 : Fin 3)≠0
      decide

end Network
end PEqualNP.Outside.L_lib_2931

namespace PEqualNP.Outside.L_lib_2931

theorem wall_range {kind : Fin 4} {d : ℤ} (ok : WallOK kind d) : (-1:ℤ)≤d ∧ d≤1 := by
  unfold WallOK at ok
  split_ifs at ok <;> omega

theorem wall_parity {kind : Fin 4} {d e : ℤ} (nonzero : kind≠0)
    (left : WallOK kind d) (right : WallOK kind e) : (d-e) % 2=0 := by
  by_cases one : kind=1
  · simp only [WallOK,ite_eq_right nonzero,ite_eq_left one] at left right
    omega
  · by_cases two : kind=2
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_left two] at left right
      omega
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_right two] at left right
      omega

namespace Network

variable {n d r N q : ℕ} (G : Network n d r N q)

def SameParity (h k : Fin N → ℤ) : Prop := ∀ x, (h x-k x) % 2=0

private theorem parity_eq_of_link {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (link : Links G.tail G.head G.kind x y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  obtain ⟨e,positive,endpoints⟩ := link
  have even := wall_parity positive (hf.walls e) (kf.walls e)
  dsimp [diff] at even
  rcases endpoints with ⟨first,second⟩ | ⟨first,second⟩ <;>
    rw [first,second] at even <;> omega

theorem parity_eq_of_group {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (same : G.group x=G.group y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  have path := (G.components x y).mpr same
  clear same
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (G.parity_eq_of_link hf kf edge)

noncomputable def representative (j : Fin r) : Fin N := by
  classical
  exact if p : ∃ x, G.group x=j.succ then Classical.choose p else G.source

theorem representative_group (j : Fin r) (live : ∃ x, G.group x=j.succ) :
    G.group (G.representative j)=j.succ := by
  unfold representative
  rw [dite_eq_left live]
  exact Classical.choose_spec live

noncomputable def mode (h : Fin N→ℤ) (j : Fin r) : Bool :=
  decide (h (G.representative j) % 2=1)

theorem sameParity_of_mode {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (equal : G.mode h=G.mode k) : SameParity h k := by
  intro x
  have groupProof (g : Fin (r+1)) (atGroup : G.group x=g) : (h x-k x) % 2=0 := by
    revert atGroup
    refine Fin.cases ?_ (fun j => ?_) g
    · intro atZero
      have h := G.parity_eq_of_group hf kf (atZero.trans G.sourceGroup.symm)
      simpa only [hf.anchor,kf.anchor,sub_self,Int.zero_emod] using h
    · intro atGroup
      have eq := G.parity_eq_of_group hf kf
        (atGroup.trans (G.representative_group j ⟨x,atGroup⟩).symm)
      rw [eq]
      let y := G.representative j
      have bits := congrFun equal j
      change decide (h y % 2=1)=decide (k y % 2=1) at bits
      change (h y-k y) % 2=0
      by_cases hit : h y % 2=1
      · have hit' : k y % 2=1 := of_decide_eq_true (bits.symm.trans (decide_eq_true hit))
        omega
      · have hit' : k y % 2≠1 := fun p => hit (of_decide_eq_true (bits.trans (decide_eq_true p)))
        omega
  exact groupProof (G.group x) rfl

private theorem wall_order {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (h (G.tail e)≤k (G.tail e) ∧ h (G.head e)≤k (G.head e)) ∨
      (k (G.tail e)≤h (G.tail e) ∧ k (G.head e)≤h (G.head e)) := by
  have prev := even (G.tail e)
  have next := even (G.head e)
  have left := wall_range (hf.walls e)
  have right := wall_range (kf.walls e)
  dsimp [diff] at left right
  omega

def meetHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := min (h x) (k x)
def joinHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := max (h x) (k x)

private theorem wall_reorder {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (G.diff (meetHeight h k) e=G.diff h e ∧ G.diff (joinHeight h k) e=G.diff k e) ∨
      (G.diff (meetHeight h k) e=G.diff k e ∧ G.diff (joinHeight h k) e=G.diff h e) := by
  rcases G.wall_order hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by simp only [diff,meetHeight,joinHeight,min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b, and_self])
  · exact Or.inr (by simp only [diff,meetHeight,joinHeight,min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b, and_self])

theorem meet_join_fit {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) :
    G.Fit (S∩T) (meetHeight h k) ∧ G.Fit (S∪T) (joinHeight h k) := by
  constructor
  · refine ⟨by simp [meetHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [meetHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨le_min (hf.range x).1 (kf.range x).1,(min_le_left ..).trans (hf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨equation,_⟩ | ⟨equation,_⟩
      · rw [equation]; exact hf.walls e
      · rw [equation]; exact kf.walls e
  · refine ⟨by simp [joinHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [joinHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨(hf.range x).1.trans (le_max_left ..),max_le (hf.range x).2 (kf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨_,equation⟩ | ⟨_,equation⟩
      · rw [equation]; exact kf.walls e
      · rw [equation]; exact hf.walls e

theorem meet_join_cost {S T : Finset (Fin n × Fin d)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (toll : Fin q→ℤ→ℕ) :
    G.cost toll (meetHeight h k) + G.cost toll (joinHeight h k) = G.cost toll h + G.cost toll k := by
  unfold cost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases G.wall_reorder hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

end Network
end PEqualNP.Outside.L_lib_2931


namespace PEqualNP.Outside.L_lib_2931
abbrev Word (n d : Nat) := Fin n → Fin d
abbrev Port (n d : Nat) := Fin n × Fin d
def consistent {n d : Nat} (w : Word n d) (S : Finset (Port n d)) := ∀ v ∈ S, w v.1=v.2
def target {n d : Nat} (A : Finset (Word n d)) (S : Finset (Port n d)) := ∃ w ∈ A, consistent w S
def clean {n d : Nat} (B : Finset (Word n d)) := ∀ i,
  (∀ u ∈ B, ∀ v ∈ B, u i=v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i=v i → u=v)
def cover {n d r : Nat} (A : Finset (Word n d)) := ∃ bank : Fin (2^r) → Finset (Word n d),
  (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧ ∀ j, clean (bank j)

theorem cleanCard {n d : Nat} (hd : 2≤d) (B : Finset (Word n d)) (h : clean B) : B.card≤d := by
  classical
  by_cases const : ∀ i, ∀ u ∈ B, ∀ v ∈ B, u i=v i
  · have one : B.card≤1 := Finset.card_le_one.mpr (fun u hu v hv => funext (fun i => const i u hu v hv))
    omega
  · push_neg at const
    obtain ⟨i,u,hu,v,hv,ne⟩ := const
    have inj := (h i).resolve_left (fun a => ne (a u hu v hv))
    have bound := Fintype.card_le_of_injective (fun w : B => w.val i)
      (fun w z eq => Subtype.ext (inj w.val w.property z.val z.property eq))
    simpa using bound

theorem allCover (n d r : Nat) (hd : 2≤d) :
    cover (r:=r) (Finset.univ : Finset (Word n d)) ↔ d^(n-1) ≤ 2^r := by
  classical
  cases n with
  | zero =>
    constructor
    · intro _;simp;exact Nat.one_le_pow _ _ (by decide)
    · intro _
      refine ⟨fun _ => Finset.univ,fun w => ⟨fun _ => ⟨0,Finset.mem_univ _⟩,fun _ => Finset.mem_univ _⟩,?_⟩
      intro j i
      exact Fin.elim0 i
  | succ n =>
    simp only [Nat.add_sub_cancel]
    constructor
    · rintro ⟨bank,covered,h⟩
      have union : (Finset.univ.biUnion bank)=(Finset.univ : Finset (Word (n+1) d)) := by
        ext w
        simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
        exact (covered w).mp (Finset.mem_univ w)
      have a := Finset.card_biUnion_le (s:=Finset.univ) (t:=bank)
      rw [union] at a
      have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cleanCard hd _ (h j))
      have c := le_trans a b
      simp [Word,pow_succ] at c
      exact Nat.le_of_mul_le_mul_right c (by omega)
    · intro enough
      let E := (Fintype.equivFin (Word n d)).trans (finCongr (by simp [Word] : Fintype.card (Word n d)=d^n))
      let idx (w : Word (n+1) d) := Fin.castLE enough (E (fun i => w i.succ))
      let bank (j : Fin (2^r)) := Finset.univ.filter (fun w => idx w=j)
      refine ⟨bank,?_,?_⟩
      · intro w
        simp [bank]
      · intro j i
        have tails {u v : Word (n+1) d} (hu : u ∈ bank j) (hv : v ∈ bank j) :
            (fun t : Fin n => u t.succ)=(fun t => v t.succ) := by
          have id := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          exact E.injective (Fin.ext (congrArg (fun j : Fin (2^r) => j.val) id))
        refine Fin.cases (Or.inr ?_) (fun a => Or.inl ?_) i
        · intro u hu v hv h0
          exact funext (Fin.cases h0 (congrFun (tails hu hv)))
        · intro u hu v hv
          exact congrFun (tails hu hv) a

def graph {n d : Nat} (w : Word n d) : Finset (Port n d) :=
  Finset.univ.image (fun i => (i,w i))
theorem own {n d : Nat} (w : Word n d) (i : Fin n) : (i,w i) ∈ graph w := by simp [graph]
theorem agrees {n d : Nat} (w v : Word n d) : consistent v (graph w) ↔ v=w := by
  constructor
  · exact fun h => funext (fun i => h _ (own w i))
  · rintro rfl p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rfl
theorem fullTarget {n d : Nat} (A : Finset (Word n d)) (w : Word n d) :
    target A (graph w) ↔ w ∈ A := by
  constructor
  · rintro ⟨v,hv,h⟩
    rwa [←(agrees w v).mp h]
  · exact fun hw => ⟨w,hw,(agrees w w).mpr rfl⟩

theorem obstruction {n d : Nat} (A : Finset (Word n d)) (S : Finset (Port n d))
    {i : Fin n} {a b : Fin d} (ha : (i,a) ∈ S) (hb : (i,b) ∈ S) (ne : a≠b) :
    ¬target A S := by
  rintro ⟨w,_,hw⟩
  exact ne ((hw _ ha).symm.trans (hw _ hb))

theorem differentGraphs {n d : Nat} (A : Finset (Word n d)) {u v : Word n d} (diff : u≠v) :
    ¬target A (graph u ∪ graph v) := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  exact obstruction _ _ (Finset.mem_union_left _ (own u i)) (Finset.mem_union_right _ (own v i)) hi

namespace Network
theorem meet_mode {n d r N q : Nat} (G : Network n d r N q) {h k : Fin N → Int}
    (equal : G.mode h=G.mode k) : G.mode (meetHeight h k)=G.mode h := by
  funext j
  change decide (min (h _) (k _) % 2=1)=_
  rcases le_total (h (G.representative j)) (k (G.representative j)) with le|le
  · rw [min_eq_left le];rfl
  · rw [min_eq_right le];exact congrFun equal.symm j

theorem lower {n d r N q : Nat} (G : Network n d r N q) (toll : Fin q → Int → Nat)
    (A : Finset (Word n d)) (spec : ∀ S, (∃ h, G.Fit S h ∧ G.cost toll h≤1) ↔ target A S) :
    cover (r:=r) A := by
  classical
  let label := (Fintype.equivFin (Fin r → Bool)).trans
    (finCongr (show Fintype.card (Fin r → Bool)=2^r by simp))
  let member (j : Fin (2^r)) (w : Word n d) := ∃ h, G.Fit (graph w) h ∧ G.cost toll h≤1 ∧ label (G.mode h)=j
  let bank (j : Fin (2^r)) := Finset.univ.filter (member j)
  have inBank (j) (w) : w ∈ bank j ↔ member j w := by simp [bank]
  refine ⟨bank,?_,?_⟩
  · intro w
    rw [←fullTarget A w,←spec]
    constructor
    · rintro ⟨h,hf,hc⟩
      exact ⟨_,(inBank _ _).mpr ⟨h,hf,hc,rfl⟩⟩
    · rintro ⟨j,hj⟩
      obtain ⟨h,hf,hc,_⟩ := (inBank j w).mp hj
      exact ⟨h,hf,hc⟩
  · intro j i
    by_cases inject : ∀ u ∈ bank j, ∀ v ∈ bank j, u i=v i → u=v
    · exact Or.inr inject
    push_neg at inject
    obtain ⟨u,hu,v,hv,share,diff⟩ := inject
    obtain ⟨h,hf,hc,hm⟩ := (inBank j u).mp hu
    obtain ⟨k,kf,kc,km⟩ := (inBank j v).mp hv
    have same := label.injective (hm.trans km.symm)
    have even := G.sameParity_of_mode hf kf same
    obtain ⟨meet,join⟩ := G.meet_join_fit hf kf even
    have cons := G.meet_join_cost hf kf even toll
    have expensive : 1<G.cost toll (joinHeight h k) := by
      by_contra! low
      exact differentGraphs A diff ((spec _).mp ⟨_,join,low⟩)
    have free : G.cost toll (meetHeight h k)=0 := by omega
    have fixed (t : Word n d) (ht : t ∈ bank j) : u i=t i := by
      by_contra different
      obtain ⟨z,zf,zc,zm⟩ := (inBank j t).mp ht
      have parity := G.sameParity_of_mode meet zf ((G.meet_mode same).trans (label.injective (hm.trans zm.symm)))
      obtain ⟨_,both⟩ := G.meet_join_fit meet zf parity
      have bill := G.meet_join_cost meet zf parity toll
      have cheap : G.cost toll (joinHeight (meetHeight h k) z)≤1 := by omega
      have imp := (spec _).mp ⟨_,both,cheap⟩
      have hit : (i,u i) ∈ graph u ∩ graph v := Finset.mem_inter.mpr ⟨own u i,by rw [share];exact own v i⟩
      exact obstruction A _ (Finset.mem_union_left _ hit) (Finset.mem_union_right _ (own t i)) different imp
    exact Or.inl (fun a ha b hb => (fixed a ha).symm.trans (fixed b hb))
end Network

namespace Program
def fits {n d : Nat} (v : Port n d) (w : Word n d) := w v.1=v.2
def passes {n d : Nat} (ban : Port n d → Prop) (send : Port n d → Fin d → Prop)
    (S : Finset (Port n d)) : Prop :=
  ∃ flag : Fin d, ∀ v ∈ S, ¬ban v ∧ ∀ k, send v k → k=flag

theorem compileBank {n d : Nat} (hd : 2≤d) (B : Finset (Word n d)) (non : B.Nonempty)
    (cl : clean B) : ∃ ban send, ∀ S, passes ban send S ↔ target B S := by
  classical
  let code (w : B) : Fin d := Fin.castLE (by simpa using cleanCard hd B cl) (Fintype.equivFin B w)
  have inject : Function.Injective code := by
    intro a b eq
    exact (Fintype.equivFin B).injective (Fin.ext (congrArg (fun k : Fin d => k.val) eq))
  obtain ⟨w0,hw0⟩ := non
  let decode (f : Fin d) : B := if found : ∃ w, code w=f then Classical.choose found else ⟨w0,hw0⟩
  have inv (w : B) : decode (code w)=w := by
    have h : ∃ t, code t=code w := ⟨w,rfl⟩
    dsimp [decode]
    rw [dif_pos h]
    exact inject (Classical.choose_spec h)
  let ban (v : Port n d) := ¬∃ w : B, fits v w.val
  let send (v : Port n d) (f : Fin d) :=
    (∃ w : B, ¬fits v w.val) ∧ ∃ w : B, fits v w.val ∧ code w=f
  have unique (v : Port n d) (var : ∃ w : B, ¬fits v w.val) (u t : B)
      (hu : fits v u.val) (ht : fits v t.val) : u=t := by
    obtain ⟨bad,miss⟩ := var
    rcases cl v.1 with con|inj
    · exact False.elim (miss ((con bad.val bad.property u.val u.property).trans hu))
    · exact Subtype.ext (inj u.val u.property t.val t.property (hu.trans ht.symm))
  refine ⟨ban,send,?_⟩
  intro S
  constructor
  · rintro ⟨f,run⟩
    refine ⟨(decode f).val,(decode f).property,?_⟩
    intro v hv
    obtain ⟨ok,force⟩ := run v hv
    by_cases all : ∀ w : B, fits v w.val
    · exact all (decode f)
    · push_neg at all
      obtain ⟨w,matchW⟩ := Classical.not_not.mp ok
      have assigned := force (code w) ⟨all,w,matchW,rfl⟩
      rw [←assigned,inv]
      exact matchW
  · rintro ⟨w,hw,h⟩
    let t : B := ⟨w,hw⟩
    refine ⟨code t,?_⟩
    intro v hv
    have ht : fits v t.val := h v hv
    refine ⟨fun no => no ⟨t,ht⟩,?_⟩
    rintro k ⟨var,u,hu,eq⟩
    exact eq.symm.trans (congrArg code (unique v var u t hu ht))

theorem compile {n d r : Nat} (hd : 2≤d) (A : Finset (Word n d)) (hc : cover (r:=r) A) :
    ∃ (enable : Bool) (ban : Fin (2^r) → Port n d → Prop)
      (send : Fin (2^r) → Port n d → Fin d → Prop),
      ∀ S, target A S ↔ enable=true ∧ ∃ j, passes (ban j) (send j) S := by
  classical
  by_cases non : A.Nonempty
  · obtain ⟨w0,hw0⟩ := non
    obtain ⟨bank,union,cl⟩ := hc
    let B (j) := if (bank j).Nonempty then bank j else {w0}
    have bn (j) : (B j).Nonempty := by unfold B;split <;> simp_all
    have bc (j) : clean (B j) := by
      unfold B
      split
      · exact cl j
      · intro i;left;simp
    choose ban send ok using fun j => compileBank hd (B j) (bn j) (bc j)
    refine ⟨true,ban,send,?_⟩
    intro S
    simp only [true_and]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨j,mem⟩ := (union w).mp hw
      exact ⟨j,(ok j S).mpr ⟨w,by simp [B,show (bank j).Nonempty from ⟨w,mem⟩,mem],h⟩⟩
    · rintro ⟨j,p⟩
      obtain ⟨w,mem,h⟩ := (ok j S).mp p
      refine ⟨w,?_,h⟩
      unfold B at mem
      split at mem
      · exact (union w).mpr ⟨j,mem⟩
      · simpa only [Finset.mem_singleton.mp mem] using hw0
  · refine ⟨false,fun _ _ => True,fun _ _ _ => False,?_⟩
    intro S
    simp only [Bool.false_eq_true,false_and,iff_false]
    exact fun ⟨w,hw,_⟩ => non ⟨w,hw⟩
end Program

namespace Star
abbrev Code (r : Nat) := Fin r → Bool
def atStage {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) (k : ℕ) : A :=
  if k=0 then a else if inside : k-1 < r then relay ⟨k-1,inside⟩ else b

@[simp] theorem at_start {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) :
    atStage a b relay 0=a := by simp [atStage]

@[simp] theorem at_end {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) :
    atStage a b relay (r+1)=b := by simp [atStage]

theorem at_relay {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) (k : Fin r) :
    atStage a b relay (k.val+1)=relay k := by simp [atStage,k.isLt]

def Neighbor (a b : ℤ) : Prop := (b-a).natAbs≤1

theorem neighbor_iff (a b : ℤ) : Neighbor a b ↔ -1≤b-a ∧ b-a≤1 := by
  unfold Neighbor
  omega

theorem same_even (a b : ℤ) (ha : a % 2=0) (hb : b % 2=0) (near : Neighbor a b) : a=b := by
  obtain ⟨one,two⟩ := (neighbor_iff a b).mp near
  omega

theorem even_path {r : ℕ} (a b : ℤ) (values : Fin r→ℤ)
    (ha : a % 2=0) (hb : b % 2=0) (evens : ∀ i, values i % 2=0)
    (close : ∀ k≤r, Neighbor (atStage a b values k) (atStage a b values (k+1))) :
    a=b := by
  have parity (i : ℕ) : atStage a b values i % 2=0 := by
    unfold atStage
    split
    · exact ha
    · split
      · exact evens _
      · exact hb
  have equals (i : ℕ) (hi : i≤r+1) : atStage a b values i=a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have near := close i (by omega)
      exact (same_even _ _ (parity i) (parity (i+1)) near).symm.trans (ih (by omega))
  simpa using (equals (r+1) le_rfl).symm

theorem connect_path {r : ℕ} (mismatch : Fin r→Bool) (a b : ℤ)
    (aMode : a=0 ∨ a=2) (bMode : b=0 ∨ b=2)
    (allow : a=b ∨ ∃ i, mismatch i=true) :
    ∃ values : Fin r→ℤ, (∀ i, 0≤values i ∧ values i≤2 ∧
      values i % 2=(if mismatch i then 1 else 0)) ∧
      ∀ k≤r, Neighbor (atStage a b values k) (atStage a b values (k+1)) := by
  classical
  let mid := atStage false false mismatch
  have zeroMid : mid 0=false := at_start _ _ _
  have endMid : mid (r+1)=false := at_end _ _ _
  have relayMid (i : Fin r) : mid (i.val+1)=mismatch i := at_relay _ _ _ _
  have pivot : ∃ p : ℕ, 0<p ∧ p≤r+1 ∧ (a=b ∨ mid p=true) := by
    rcases allow with yes|⟨i,yes⟩
    · exact ⟨1,by omega,by omega,Or.inl yes⟩
    · exact ⟨i.val+1,by omega,by have h:=i.isLt; omega,Or.inr ((relayMid i).trans yes)⟩
  obtain ⟨p,pr,pl,splitOK⟩ := pivot
  let seq (k : ℕ) : ℤ := if mid k then 1 else if k<p then a else b
  let values (i : Fin r) := seq (i.val+1)
  have ends₀ : seq 0=a := by simp [seq,zeroMid,pr]
  have ends₁ : seq (r+1)=b := by simp [seq,endMid,show ¬r+1<p by omega]
  have same (k : ℕ) (hk : k≤r+1) : atStage a b values k=seq k := by
    by_cases e0 : k=0
    · subst k
      exact (at_start _ _ _).trans ends₀.symm
    by_cases er : k=r+1
    · subst k
      exact (at_end _ _ _).trans ends₁.symm
    let i : Fin r := ⟨k-1,by omega⟩
    have val : i.val+1=k := by dsimp [i]; omega
    rw [← val,at_relay]
  refine ⟨values,?_ ,?_⟩
  · intro i
    change 0 ≤ seq (i.val+1) ∧ seq (i.val+1) ≤ 2 ∧ seq (i.val+1) % 2=(if mismatch i then 1 else 0)
    by_cases m : mismatch i=true
    · simp [seq,relayMid,m]
    · have f : mismatch i=false := Bool.eq_false_iff.mpr m
      by_cases iP : i.val+1<p
      · simp only [seq,relayMid,f,Bool.false_eq_true,ite_false,ite_eq_left iP]
        rcases aMode with rfl|rfl <;> decide
      · simp only [seq,relayMid,f,Bool.false_eq_true,ite_false,ite_eq_right iP]
        rcases bMode with rfl|rfl <;> decide
  · intro k hk
    rw [same k (by omega),same (k+1) (by omega)]
    rw [neighbor_iff]
    cases hm : mid k <;> cases hn : mid (k+1)
    · by_cases l : k<p <;> by_cases s : k+1<p
      · simp [seq,hm,hn,l,s]
      · have eq : a=b := by
          have ep : k+1=p := by omega
          rcases splitOK with e|bad
          · exact e
          · rw [ep,bad] at hn
            contradiction
        simp [seq,hm,hn,eq]
      · omega
      · simp [seq,hm,hn,l,s]
    · by_cases le : k<p <;> rcases aMode with ea|ea <;> rcases bMode with eb|eb <;>
        simp [seq,hm,hn,le,ea,eb]
    · by_cases le : k+1<p <;> rcases aMode with ea|ea <;> rcases bMode with eb|eb <;>
        simp [seq,hm,hn,le,ea,eb]
    · simp [seq,hm,hn]

theorem selected_reference_odd (value : Bool → ℤ)
    (step : (value true-value false).natAbs=1) :
    value (!decide (value false % 2=1)) % 2=1 := by
  by_cases h : value false % 2=1
  · simp only [h,decide_true,Bool.not_true]
  · simp only [h,decide_false,Bool.not_false]
    omega

private theorem even_across_unit {a b : ℤ} (difference : (b-a).natAbs=1)
    (odd : a % 2=1) : b % 2=0 := by omega

theorem stage_map {α β : Type} {r : ℕ} (f : α→β) (a b : α) (relay : Fin r→α) (k : ℕ) :
    f (atStage a b relay k)=atStage (f a) (f b) (fun j => f (relay j)) k := by
  unfold atStage
  split
  · simp_all
  · split <;> rfl




inductive Node (n d r : Nat) where
  | zero
  | one
  | port (v : Port n d)
  | ref (j : Fin r) (b : Bool)
  | relay (c : Code r) (v : Port n d) (j : Fin r)
  | shadow (c : Code r) (v : Port n d)
  | flag (f : Fin d)
  | mid (c : Code r) (v : Port n d) (f : Fin d)
abbrev NodeIndex (n d r : Nat) :=
  Unit ⊕ Unit ⊕ (Port n d) ⊕ (Fin r × Bool) ⊕ (Code r × Port n d × Fin r) ⊕ (Code r × Port n d) ⊕ (Fin d) ⊕ (Code r × Port n d × Fin d)
def encNode (n d r : Nat) : Node n d r ≃ NodeIndex n d r where
  toFun
    | .zero  => Sum.inl (())
    | .one  => Sum.inr (Sum.inl (()))
    | .port v => Sum.inr (Sum.inr (Sum.inl (v)))
    | .ref j b => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((j,b)))))
    | .relay c v j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,j))))))
    | .shadow c v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v)))))))
    | .flag f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (f)))))))
    | .mid c v f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((c,v,f))))))))
  invFun
    | Sum.inl (()) => .zero 
    | Sum.inr (Sum.inl (())) => .one 
    | Sum.inr (Sum.inr (Sum.inl (v))) => .port v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((j,b))))) => .ref j b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,j)))))) => .relay c v j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v))))))) => .shadow c v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (f))))))) => .flag f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((c,v,f)))))))) => .mid c v f
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩|⟨⟩|v|⟨j,b⟩|⟨c,v,j⟩|⟨c,v⟩|f|⟨c,v,f⟩ <;> rfl
noncomputable instance (n d r : Nat) : Fintype (Node n d r) := Fintype.ofEquiv _ (encNode n d r).symm
inductive Edge (n d r : Nat) where
  | anchor
  | portRange (v : Port n d)
  | refPair (j : Fin r)
  | refRange (j : Fin r) (b : Bool)
  | relayLink (c : Code r) (v : Port n d) (j : Fin r)
  | scan (c : Code r) (v : Port n d) (k : Fin (r+1))
  | shadowRange (c : Code r) (v : Port n d)
  | flagRange (f : Fin d)
  | midRange (c : Code r) (v : Port n d) (f : Fin d)
  | left (c : Code r) (v : Port n d) (f : Fin d)
  | right (c : Code r) (v : Port n d) (f : Fin d)
abbrev EdgeIndex (n d r : Nat) :=
  Unit ⊕ (Port n d) ⊕ (Fin r) ⊕ (Fin r × Bool) ⊕ (Code r × Port n d × Fin r) ⊕ (Code r × Port n d × Fin (r+1)) ⊕ (Code r × Port n d) ⊕ (Fin d) ⊕ (Code r × Port n d × Fin d) ⊕ (Code r × Port n d × Fin d) ⊕ (Code r × Port n d × Fin d)
def encEdge (n d r : Nat) : Edge n d r ≃ EdgeIndex n d r where
  toFun
    | .anchor  => Sum.inl (())
    | .portRange v => Sum.inr (Sum.inl (v))
    | .refPair j => Sum.inr (Sum.inr (Sum.inl (j)))
    | .refRange j b => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((j,b)))))
    | .relayLink c v j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,j))))))
    | .scan c v k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,k)))))))
    | .shadowRange c v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v))))))))
    | .flagRange f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (f))))))))
    | .midRange c v f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,f))))))))))
    | .left c v f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,f)))))))))))
    | .right c v f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((c,v,f)))))))))))
  invFun
    | Sum.inl (()) => .anchor 
    | Sum.inr (Sum.inl (v)) => .portRange v
    | Sum.inr (Sum.inr (Sum.inl (j))) => .refPair j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((j,b))))) => .refRange j b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,j)))))) => .relayLink c v j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,k))))))) => .scan c v k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v)))))))) => .shadowRange c v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (f)))))))) => .flagRange f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,f)))))))))) => .midRange c v f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((c,v,f))))))))))) => .left c v f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((c,v,f))))))))))) => .right c v f
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩|v|j|⟨j,b⟩|⟨c,v,j⟩|⟨c,v,k⟩|⟨c,v⟩|f|⟨c,v,f⟩|⟨c,v,f⟩|⟨c,v,f⟩ <;> rfl
noncomputable instance (n d r : Nat) : Fintype (Edge n d r) := Fintype.ofEquiv _ (encEdge n d r).symm
variable {n d r : Nat}
def stage (c : Code r) (v : Port n d) (k : Nat) : Node n d r := atStage (.port v) (.shadow c v) (.relay c v) k
def tail : Edge n d r → Node n d r
  | .anchor  => .zero
  | .portRange v => .one
  | .refPair j => .ref j false
  | .refRange j b => .one
  | .relayLink c v j => .ref j (!c j)
  | .scan c v k => stage c v k.val
  | .shadowRange c v => .one
  | .flagRange f => .one
  | .midRange c v f => .zero
  | .left c v f => .shadow c v
  | .right c v f => .mid c v f
def head : Edge n d r → Node n d r
  | .anchor  => .one
  | .portRange v => .port v
  | .refPair j => .ref j true
  | .refRange j b => .ref j b
  | .relayLink c v j => .relay c v j
  | .scan c v k => stage c v (k.val+1)
  | .shadowRange c v => .shadow c v
  | .flagRange f => .flag f
  | .midRange c v f => .mid c v f
  | .left c v f => .mid c v f
  | .right c v f => .flag f
def kind : Edge n d r → Fin 4
  | .anchor  => 2
  | .portRange v => 1
  | .refPair j => 1
  | .refRange j b => 0
  | .relayLink c v j => 1
  | .scan c v k => 0
  | .shadowRange c v => 1
  | .flagRange f => 1
  | .midRange c v f => 1
  | .left c v f => 0
  | .right c v f => 0
def group : Node n d r → Fin (r+1)
  | .ref j _ | .relay _ _ j => j.succ
  | _ => 0
def link (x y : Node n d r) := ∃ e, kind e≠0 ∧ ((tail e=x ∧ head e=y) ∨ (tail e=y ∧ head e=x))
theorem symLink {x y : Node n d r} (h : link x y) : link y x := by
  obtain ⟨e,h,ends⟩ := h
  exact ⟨e,h,ends.symm⟩
theorem edgeLink (e : Edge n d r) (h : kind e≠0) : link (tail e) (head e) :=
  ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩
def rep (g : Fin (r+1)) : Node n d r := Fin.cases .zero (fun j => .ref j false) g
theorem reaches (x : Node n d r) : Relation.ReflTransGen link x (rep (group x)) := by
  have one : Relation.ReflTransGen link (.one : Node n d r) .zero := .single (symLink (edgeLink .anchor (by simp [kind])))
  have ref (j : Fin r) (b : Bool) : Relation.ReflTransGen link (.ref j b : Node n d r) (.ref j false) := by
    cases b
    · exact .refl
    · exact .single (symLink (edgeLink (.refPair j) (by simp [kind])))
  cases x with
  | zero => exact .refl
  | one => exact one
  | port v => exact one.head (symLink (edgeLink (.portRange v) (by simp [kind])))
  | shadow c v => exact one.head (symLink (edgeLink (.shadowRange c v) (by simp [kind])))
  | flag f => exact one.head (symLink (edgeLink (.flagRange f) (by simp [kind])))
  | mid c v f => exact .single (symLink (edgeLink (.midRange c v f) (by simp [kind])))
  | ref j b => exact ref j b
  | relay c v j => exact (ref j (!c j)).head (symLink (edgeLink (.relayLink c v j) (by simp [kind])))

theorem components (x y : Node n d r) : Relation.ReflTransGen link x y ↔ group x=group y := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge <;> apply ih.trans <;>
        cases e <;> simp [group,kind,head,tail] at he ⊢
  · intro eq
    have hx := reaches x
    rw [eq] at hx
    have hy := reaches y
    have rev {a b : Node n d r} (h : Relation.ReflTransGen link a b) : Relation.ReflTransGen link b a := by
      induction h with
      | refl => exact .refl
      | tail _ edge ih => exact ih.head (symLink edge)
    exact hx.trans (rev hy)
set_option maxHeartbeats 1700000 in
theorem bounds (n d r : Nat) :
    Fintype.card (Node n d r) ≤ 64*(n+1)*(d+1)*(r+d+2)*(2^r+1) ∧
    Fintype.card (Edge n d r) ≤ 64*(n+1)*(d+1)*(r+d+2)*(2^r+1) := by
  rw [Fintype.card_congr (encNode n d r),Fintype.card_congr (encEdge n d r)]
  simp only [NodeIndex,EdgeIndex,Code,Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  constructor <;> ring_nf <;> omega
end Star

namespace Star
variable {n d r : Nat}
noncomputable abbrev nodeCount (n d r : ℕ) := Fintype.card (Node n d r)
noncomputable abbrev edgeCount (n d r : ℕ) := Fintype.card (Edge n d r)

noncomputable def indexNode {n d r : ℕ} : Node n d r ≃ Fin (nodeCount n d r) := Fintype.equivFin _
noncomputable def indexEdge {n d r : ℕ} : Edge n d r ≃ Fin (edgeCount n d r) := Fintype.equivFin _

noncomputable def indexedTail (e : Fin (edgeCount n d r)) : Fin (nodeCount n d r) :=
  indexNode (tail (n:=n) (d:=d) (r:=r) (indexEdge.symm e))

noncomputable def indexedHead (e : Fin (edgeCount n d r)) : Fin (nodeCount n d r) :=
  indexNode (head (n:=n) (d:=d) (r:=r) (indexEdge.symm e))

noncomputable def indexedKind (e : Fin (edgeCount n d r)) : Fin 4 :=
  kind ((indexEdge (n:=n) (d:=d) (r:=r)).symm e)

theorem indexed_link (x y : Node n d r) :
    Links (indexedTail (n:=n) (d:=d) (r:=r)) (indexedHead (n:=n) (d:=d) (r:=r)) (indexedKind (n:=n) (d:=d) (r:=r))
        (indexNode x) (indexNode y) ↔ link (n:=n) (d:=d) (r:=r) x y := by
  constructor
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge.symm e,nonzero,?_⟩
    simpa only [indexedTail,indexedHead,indexNode.injective.eq_iff] using ends
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge e,?_,?_⟩
    · simpa only [indexedKind,Equiv.symm_apply_apply] using nonzero
    · simpa only [indexedTail,indexedHead,Equiv.symm_apply_apply,indexNode.injective.eq_iff] using ends

noncomputable def network (n d r : Nat) : Network n d r (nodeCount n d r) (edgeCount n d r) where
  source := indexNode .zero
  port := fun i => indexNode (.port i)
  tail := indexedTail (n:=n) (d:=d) (r:=r)
  head := indexedHead (n:=n) (d:=d) (r:=r)
  kind := indexedKind
  group := fun x => group (indexNode.symm x)
  inj := by
    intro i j h
    exact Node.port.inj (indexNode.injective h)
  offSource := by
    intro i h
    have eq := indexNode.injective h
    contradiction
  sourceGroup := by simp only [Equiv.symm_apply_apply,group]
  portGroup := by intro i; simp only [Equiv.symm_apply_apply,group]
  components := by
    intro x y
    obtain ⟨x,rfl⟩ := indexNode.surjective x
    obtain ⟨y,rfl⟩ := indexNode.surjective y
    simp only [Equiv.symm_apply_apply]
    rw [← components (n:=n) (d:=d) (r:=r) x y]
    constructor
    · intro h
      have transfer (a b : Fin (nodeCount n d r))
          (e : Links (indexedTail (n:=n) (d:=d) (r:=r)) (indexedHead (n:=n) (d:=d) (r:=r)) indexedKind a b) :
          link (n:=n) (d:=d) (r:=r) (indexNode.symm a) (indexNode.symm b) := by
        apply (indexed_link (n:=n) (d:=d) (r:=r) _ _).mp
        simpa only [Equiv.apply_symm_apply] using e
      have h' := Relation.ReflTransGen.lift indexNode.symm transfer _ _ h
      simpa only [Function.onFun,Equiv.symm_apply_apply] using h'
    · intro h
      exact Relation.ReflTransGen.lift indexNode (fun a b h => (indexed_link (n:=n) (d:=d) (r:=r) a b).mpr h) _ _ h

@[simp] theorem source_index : (network n d r).source = indexNode .zero := rfl

@[simp] theorem port_index (i : Port n d) :
    (network n d r).port i = indexNode (.port i) := rfl

@[simp] theorem tail_index (e : Edge n d r) :
    (network n d r).tail (indexEdge e) = indexNode (tail (n:=n) (d:=d) (r:=r) e) := by
  simp only [network,indexedTail,Equiv.symm_apply_apply]

@[simp] theorem head_index (e : Edge n d r) :
    (network n d r).head (indexEdge e) = indexNode (head (n:=n) (d:=d) (r:=r) e) := by
  simp only [network,indexedHead,Equiv.symm_apply_apply]

@[simp] theorem kind_index (e : Edge n d r) :
    (network n d r).kind (indexEdge e) = kind e := by
  simp only [network,indexedKind,Equiv.symm_apply_apply]

@[simp] theorem group_index (x : Node n d r) :
    (network n d r).group (indexNode x) = group x := by
  simp only [network,Equiv.symm_apply_apply]

@[simp] theorem diff_index (h : Fin (nodeCount n d r) → ℤ) (e : Edge n d r) :
    (network n d r).diff h (indexEdge e) = h (indexNode (head (n:=n) (d:=d) (r:=r) e))-h (indexNode (tail (n:=n) (d:=d) (r:=r) e)) := by
  simp only [Network.diff,head_index,tail_index]


end Star

namespace Star
variable {n d r : Nat}
def Good (S : Finset (Port n d)) (h : Node n d r → Int) :=
  h .zero=0 ∧ (∀ v, h (.port v)=(if v ∈ S then 2 else 0)) ∧
  (∀ x, -(2:Int)≤h x ∧ h x≤2) ∧ ∀ e, WallOK (kind e) (h (head e)-h (tail e))
def codeOf (h : Node n d r → Int) : Code r := fun j => decide (h (.ref j false) % 2=1)
theorem read (S : Finset (Port n d)) (h : Node n d r → Int) (good : Good S h) :
    ∀ v, h (.shadow (codeOf h) v) = (if v ∈ S then 2 else 0) := by
  intro v
  obtain ⟨zero,ports,_,walls⟩ := good
  have a := walls .anchor
  change h .one-h .zero=1 at a
  let c := codeOf h
  have s := walls (.shadowRange c v)
  change (h (.shadow c v)-h .one).natAbs=1 at s
  have sh : h (.shadow c v) % 2=0 := by omega
  have po : h (.port v) % 2=0 := by rw [ports];split <;> decide
  have re (j : Fin r) : h (.relay c v j) % 2=0 := by
    have pair := walls (.refPair j)
    change (h (.ref j true)-h (.ref j false)).natAbs=1 at pair
    have odd : h (.ref j (!c j)) % 2=1 := selected_reference_odd (fun b => h (.ref j b)) pair
    have near := walls (.relayLink c v j)
    change (h (.relay c v j)-h (.ref j (!c j))).natAbs=1 at near
    omega
  rw [←ports v]
  symm
  apply even_path _ _ (fun j => h (.relay c v j)) po sh re
  intro k hk
  have near := walls (.scan c v ⟨k,by omega⟩)
  change Neighbor (h (stage c v k)) (h (stage c v (k+1))) at near
  simpa only [stage,stage_map] using near

noncomputable def fee (enable : Bool) (ban : Code r → Port n d → Prop)
    (send : Code r → Port n d → Fin d → Prop) (e : Edge n d r) (z : Int) : Nat := by
  classical
  exact match e with
  | .anchor => if enable then 0 else 2
  | .shadowRange c v => if ban c v ∧ z=1 then 2 else 0
  | .flagRange _ => if z=1 then 1 else 0
  | .right c v f => if send c v f ∧ z<0 then 2 else 0
  | _ => 0
def delta (h : Node n d r → Int) (e : Edge n d r) := h (head e)-h (tail e)
theorem interpret (enable : Bool) (ban : Code r → Port n d → Prop)
    (send : Code r → Port n d → Fin d → Prop) (S : Finset (Port n d)) (hd : 2≤d)
    (h : Node n d r → Int) (good : Good S h) (total : (∑ e, fee enable ban send e (delta h e))≤1) :
    enable=true ∧ ∃ c, Program.passes (ban c) (send c) S := by
  classical
  let pay (e : Edge n d r) := fee enable ban send e (delta h e)
  have bound (e : Edge n d r) : pay e≤1 := le_trans (Finset.single_le_sum (f:=pay) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)) total
  have readS := read S h good
  obtain ⟨hz,_,_,walls⟩ := good
  have a := walls .anchor
  change h .one-h .zero=1 at a
  have one : h .one=1 := by omega
  have en : enable=true := by
    have q := bound .anchor
    cases enable <;> simp_all [pay,fee]
  let c := codeOf h
  have flagPay (f : Fin d) (hi : h (.flag f)=2) : pay (.flagRange f)=1 := by simp [pay,fee,delta,head,tail,hi,one]
  have uniq (f g : Fin d) (hf : h (.flag f)=2) (hg : h (.flag g)=2) : f=g := by
    by_contra ne
    have neq : (Edge.flagRange f : Edge n d r)≠.flagRange g := fun eq => ne (Edge.flagRange.inj eq)
    have lim : ∑ e ∈ ({.flagRange f,.flagRange g} : Finset (Edge n d r)), pay e ≤ ∑ e, pay e :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair neq,flagPay f hf,flagPay g hg] at lim
    exact (by change (∑ e, pay e)≤1 at total;omega)
  let pick : Fin d := if found : ∃ f, h (.flag f)=2 then Classical.choose found else ⟨0,by omega⟩
  have chosen (f : Fin d) (hf : h (.flag f)=2) : f=pick := by
    have ex : ∃ t, h (.flag t)=2 := ⟨f,hf⟩
    dsimp [pick]
    rw [dif_pos ex]
    exact uniq f _ hf (Classical.choose_spec ex)
  refine ⟨en,c,pick,?_⟩
  intro v hv
  have shadow : h (.shadow c v)=2 := by simpa [c,hv] using readS v
  constructor
  · intro forbid
    have bd := bound (.shadowRange c v)
    simp [pay,fee,delta,head,tail,shadow,one,forbid] at bd
  · intro f route
    apply chosen
    have fl := walls (.flagRange f)
    have ml := walls (.left c v f)
    have odd := walls (.midRange c v f)
    change (h (.flag f)-h .one).natAbs=1 at fl
    change (h (.mid c v f)-h (.shadow c v)).natAbs≤1 at ml
    change (h (.mid c v f)-h .zero).natAbs=1 at odd
    have m1 : h (.mid c v f)=1 := by omega
    by_contra ne
    have lo : h (.flag f)=0 := by omega
    have bd := bound (.right c v f)
    simp [pay,fee,delta,head,tail,route,lo,m1] at bd
end Star

namespace Star
variable {n d r : Nat}
theorem realize (ban : Code r → Port n d → Prop) (send : Code r → Port n d → Fin d → Prop)
    (S : Finset (Port n d)) (c : Code r) (pick : Fin d) (run : ∀ v ∈ S, ¬ban c v ∧ ∀ f, send c v f → f=pick) :
    ∃ h : Node n d r → Int, Good S h ∧ (∑ e, fee true ban send e (delta h e)) ≤ 1 := by
  classical
  let input (v : Port n d) : Int := if v ∈ S then 2 else 0
  let shadow (t : Code r) (v : Port n d) : Int := if t=c then input v else 0
  let flag (f : Fin d) : Int := if f=pick then 2 else 0
  let middle (t : Code r) (v : Port n d) (f : Fin d) : Int := if shadow t v=2 ∨ f=pick then 1 else -1
  let ref (j : Fin r) (b : Bool) : Int := if c j != b then 1 else 0
  have io (v) : input v=0 ∨ input v=2 := by unfold input;split <;> simp
  have so (t v) : shadow t v=0 ∨ shadow t v=2 := by unfold shadow;split <;> simp [io]
  have fo (f) : flag f=0 ∨ flag f=2 := by unfold flag;split <;> simp
  have mo (t v f) : middle t v f=1 ∨ middle t v f= -1 := by unfold middle;split <;> simp
  have ex (t : Code r) (v : Port n d) := connect_path (fun j => c j != t j) (input v) (shadow t v)
    (io v) (so t v) (by
      by_cases same : t=c
      · left;simp [shadow,same]
      · right
        obtain ⟨j,ne⟩ := Function.ne_iff.mp same
        exact ⟨j,by cases h1 : c j <;> cases h2 : t j <;> simp_all⟩)
  let relay (t : Code r) (v : Port n d) := Classical.choose (ex t v)
  have path (t v) := Classical.choose_spec (ex t v)
  let h : Node n d r → Int := fun
    | .zero => 0
    | .one => 1
    | .port v => input v
    | .ref j b => ref j b
    | .relay t v j => relay t v j
    | .shadow t v => shadow t v
    | .flag f => flag f
    | .mid t v f => middle t v f
  have range (a : Node n d r) : -(2:Int) ≤ h a ∧ h a ≤ 2 := by
    cases a with
    | zero => change -(2:Int) ≤ 0 ∧ (0:Int) ≤ 2;decide
    | one => change -(2:Int) ≤ 1 ∧ (1:Int) ≤ 2;decide
    | port v => change -2 ≤ input v ∧ input v ≤ 2;rcases io v with eq|eq <;> omega
    | ref j b => change -2 ≤ ref j b ∧ ref j b ≤ 2;unfold ref;split <;> decide
    | relay t v j => exact ⟨by have a := ((path t v).1 j).1;change -2 ≤ relay t v j;change 0 ≤ relay t v j at a;omega,((path t v).1 j).2.1⟩
    | shadow t v => change -2 ≤ shadow t v ∧ shadow t v ≤ 2;rcases so t v with eq|eq <;> omega
    | flag f => change -2 ≤ flag f ∧ flag f ≤ 2;rcases fo f with eq|eq <;> omega
    | mid t v f => change -2 ≤ middle t v f ∧ middle t v f ≤ 2;rcases mo t v f with eq|eq <;> omega
  have walls (e : Edge n d r) : WallOK (kind e) (delta h e) := by
    cases e with
    | anchor => change (1:Int)-0=1;decide
    | portRange v => change (input v-1).natAbs=1;rcases io v with e|e <;> rw [e] <;> decide
    | refPair j => change (ref j true-ref j false).natAbs=1;cases e : c j <;> simp [ref,e]
    | refRange j b => change (ref j b-1).natAbs ≤ 1;unfold ref;split <;> decide
    | relayLink t v j =>
      change (relay t v j-ref j (!t j)).natAbs=1
      have hr : 0 ≤ relay t v j ∧ relay t v j ≤ 2 ∧ relay t v j % 2=(if c j != t j then 1 else 0) := (path t v).1 j
      cases a : c j <;> cases b : t j <;> simp [ref,a,b] at hr ⊢ <;> omega
    | scan t v k =>
      change Neighbor (h (stage t v k.val)) (h (stage t v (k.val+1)))
      have hs (i : Nat) : h (stage t v i)=atStage (input v) (shadow t v) (relay t v) i :=
        stage_map h (.port v) (.shadow t v) (.relay t v) i
      rw [hs,hs]
      exact (path t v).2 k.val (Nat.le_of_lt_succ k.isLt)
    | shadowRange t v => change (shadow t v-1).natAbs=1;rcases so t v with e|e <;> rw [e] <;> decide
    | flagRange f => change (flag f-1).natAbs=1;rcases fo f with e|e <;> rw [e] <;> decide
    | midRange t v f => change (middle t v f-0).natAbs=1;rcases mo t v f with e|e <;> rw [e] <;> decide
    | left t v f =>
      change (middle t v f-shadow t v).natAbs ≤ 1
      rcases so t v with z|z <;> by_cases eq : f=pick <;> simp [middle,z,eq]
    | right t v f =>
      change (flag f-middle t v f).natAbs ≤ 1
      rcases so t v with z|z <;> by_cases eq : f=pick <;> simp [middle,flag,z,eq]
  refine ⟨h,⟨rfl,fun _ => rfl,range,walls⟩,?_⟩
  have bill (e : Edge n d r) :
      fee true ban send e (delta h e) = if e=.flagRange pick then 1 else 0 := by
    cases e with
    | anchor | portRange | refPair | refRange | relayLink | scan | midRange | left => simp [fee]
    | shadowRange t v =>
      change (if ban t v ∧ shadow t v-1=1 then 2 else 0)=_
      by_cases eq : t=c <;> by_cases hv : v ∈ S
      · subst t;simp [shadow,input,hv,(run v hv).1]
      all_goals simp [shadow,input,hv,eq]
    | flagRange f =>
      change (if flag f-1=1 then 1 else 0)=_
      by_cases eq : f=pick <;> simp [flag,eq]
    | right t v f =>
      change (if send t v f ∧ flag f-middle t v f<0 then 2 else 0)=_
      by_cases eq : f=pick
      · simp [middle,flag,eq]
      · by_cases hi : shadow t v=2
        · have tc : t=c := by by_contra neq;simp [shadow,neq] at hi
          subst t
          have hv : v ∈ S := by by_contra no;simp [shadow,input,no] at hi
          have no : ¬send c v f := fun yes => eq ((run v hv).2 f yes)
          simp [no]
        · simp [flag,middle,eq,hi]
  simp_rw [bill]
  simp
end Star

namespace Star
variable {n d r : Nat}
theorem goodIff (S : Finset (Port n d)) (h : Fin (nodeCount n d r) → Int) :
    (network n d r).Fit S h ↔ Good S (h ∘ indexNode) := by
  constructor
  · intro fit
    refine ⟨fit.anchor,fit.ports,fun v => fit.range (indexNode v),?_⟩
    intro e
    simpa only [kind_index,diff_index,Function.comp_def] using fit.walls (indexEdge e)
  · rintro ⟨hz,hp,range,walls⟩
    refine ⟨hz,hp,?_,?_⟩
    · intro i
      obtain ⟨v,rfl⟩ := indexNode.surjective i
      exact range v
    · intro i
      obtain ⟨e,rfl⟩ := indexEdge.surjective i
      simpa only [kind_index,diff_index,Function.comp_def] using walls e

theorem billEq (pay : Edge n d r → Int → Nat) (h : Fin (nodeCount n d r) → Int) :
    (network n d r).cost (fun e => pay (indexEdge.symm e)) h =
      ∑ e, pay e (delta (h ∘ indexNode) e) := by
  unfold Network.cost
  symm
  apply Fintype.sum_equiv indexEdge
  intro e
  simp only [Equiv.symm_apply_apply,delta,Function.comp_def,diff_index]

theorem upper {n d r : Nat} (hd : 2≤d) (A : Finset (Word n d)) (hc : cover (r:=r) A) :
    ∃ toll, ∀ S, (network n d r).Draw toll S 1 ↔ target A S := by
  classical
  obtain ⟨enable,ban,send,ok⟩ := Program.compile hd A hc
  let labels := (Fintype.equivFin (Code r)).trans (finCongr (show Fintype.card (Code r)=2^r by simp [Code]))
  let ban' := fun c => ban (labels c)
  let send' := fun c => send (labels c)
  let pay := fee enable ban' send'
  refine ⟨fun e => pay (indexEdge.symm e),?_⟩
  intro S
  rw [Network.draw_iff,ok]
  constructor
  · rintro ⟨h,fit,bill⟩
    rw [billEq] at bill
    obtain ⟨yes,c,pass⟩ := interpret enable ban' send' S hd (h ∘ indexNode) ((goodIff S h).mp fit) bill
    exact ⟨yes,labels c,pass⟩
  · rintro ⟨yes,j,f,run⟩
    let c := labels.symm j
    have run' : ∀ v ∈ S, ¬ban' c v ∧ ∀ k, send' c v k → k=f := by
      simpa only [ban',send',c,Equiv.apply_symm_apply] using run
    obtain ⟨h,good,total⟩ := realize ban' send' S c f run'
    let z := h ∘ indexNode.symm
    have back : z ∘ indexNode=h := by funext a;simp [z]
    refine ⟨z,(goodIff S z).mpr (back ▸ good),?_⟩
    rw [billEq,back]
    simpa only [pay,yes] using total
end Star

end PEqualNP.Outside.L_lib_2931
open PEqualNP.Outside.L_lib_2931 in
theorem PEqualNP.Outside.L_lib_2931 : (∀ n d r : Nat, 2 ≤ d →
  let V := Fin n × Fin d
  let W := Fin n → Fin d
  let target := fun (A : Finset W) (S : Finset V) =>
    ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2
  let cover := fun (A : Finset W) =>
    ∃ bank : Fin (2^r) → Finset W,
      (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
      ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
        (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)
  let models := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4)
      (toll : Fin q → Int → Nat) (S : Finset V) =>
    ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
      h s = 0 ∧ (∀ v, h (port v) = (if v ∈ S then 2 else 0)) ∧
      (∀ i, f i 0 = 0 ∧ f i 12 = 0 ∧ (∀ t < 12, f i t ≠ f i (t+1)) ∧
        (∑ t ∈ Finset.range 12, if ((f i t).val+1) % 3 = (f i (t+1)).val
          then (1 : Int) else -1) = 6*h i) ∧
      (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧
        let d := h (b e)-h (a e)
        if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
        else if kind e = 2 then d = 1 else d = 0) ∧
      (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ 1
  let host := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4) =>
    Function.Injective port ∧ (∀ i, port i ≠ s) ∧
    ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
      let link := fun u v : Fin N => ∃ e, kind e ≠ 0 ∧
        ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
      ∀ u v, Relation.ReflTransGen link u v ↔ group u = group v
  let limit := 64*(n+1)*(d+1)*(r+d+2)*(2^r+1)
  (∃ N q : Nat, N ≤ limit ∧ q ≤ limit ∧ ∃ s port a b kind,
    host N q s port a b kind ∧ ∀ A : Finset W, cover A →
      ∃ toll, ∀ S, models N q s port a b kind toll S ↔ target A S) ∧
  (∀ N q s port a b kind, host N q s port a b kind → ∀ toll (A : Finset W),
    (∀ S, models N q s port a b kind toll S ↔ target A S) → cover A) ∧
  (cover Finset.univ ↔ d^(n-1) ≤ 2^r)) := by
  classical
  intro n d r hd V W tgt cov models host limit
  refine ⟨?_,?_,allCover n d r hd⟩
  · let G := Star.network n d r
    obtain ⟨nb,qb⟩ := Star.bounds n d r
    refine ⟨_,_,nb,qb,G.source,G.port,G.tail,G.head,G.kind,?_,?_⟩
    · exact ⟨G.inj,G.offSource,G.group,G.sourceGroup,G.portGroup,G.components⟩
    · intro A hc
      exact Star.upper hd A hc
  · intro N q s port a b kind hhost toll A sound
    obtain ⟨inj,off,g,gs,gp,groups⟩ := hhost
    let G : Network n d r N q := ⟨s,port,a,b,kind,g,inj,off,gs,gp,groups⟩
    apply G.lower toll A
    intro S
    exact (G.draw_iff toll S 1).symm.trans (sound S)
