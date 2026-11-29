import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2915

def WallOK (kind : Fin 4) (d : ℤ) : Prop :=
  if kind=0 then d.natAbs≤1 else if kind=1 then d.natAbs=1 else if kind=2 then d=1 else d=0

def Links {N q : ℕ} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (x y : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x))

structure Network (n r N q : ℕ) where
  source : Fin N
  port : (Fin n × Bool) → Fin N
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

variable {n r N q : ℕ}

def diff (G : Network n r N q) (h : Fin N → ℤ) (e : Fin q) : ℤ :=
  h (G.head e)-h (G.tail e)

def cost (G : Network n r N q) (toll : Fin q → ℤ → ℕ) (h : Fin N → ℤ) : ℕ :=
  ∑ e : Fin q, toll e (G.diff h e)

structure Fit (G : Network n r N q) (S : Finset (Fin n × Bool)) (h : Fin N → ℤ) : Prop where
  anchor : h G.source=0
  ports : ∀ i, h (G.port i)=(if i∈S then 2 else 0)
  range : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (G.kind e) (G.diff h e)

end Network

end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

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

variable {n r N q : ℕ}

def Draw (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n × Bool)) (B : ℕ) : Prop :=
  ∃ (h : Fin N→ℤ) (f : Fin N→ℕ→Fin 3) (mid : Fin q→Fin 3),
    h G.source=0 ∧ (∀ i, h (G.port i)=(if i∈S then 2 else 0)) ∧
    (∀ v, Winding (f v) (h v)) ∧
    (∀ e, mid e≠f (G.tail e) 12 ∧ mid e≠f (G.head e) 12 ∧
      WallOK (G.kind e) (G.diff h e)) ∧ G.cost toll h≤B

theorem draw_iff (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n × Bool)) (B : ℕ) :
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
end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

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

variable {n r N q : ℕ} (G : Network n r N q)

def SameParity (h k : Fin N → ℤ) : Prop := ∀ x, (h x-k x) % 2=0

private theorem parity_eq_of_link {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (link : Links G.tail G.head G.kind x y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  obtain ⟨e,positive,endpoints⟩ := link
  have even := wall_parity positive (hf.walls e) (kf.walls e)
  dsimp [diff] at even
  rcases endpoints with ⟨first,second⟩ | ⟨first,second⟩ <;>
    rw [first,second] at even <;> omega

theorem parity_eq_of_group {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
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

theorem sameParity_of_mode {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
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

private theorem wall_order {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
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

private theorem wall_reorder {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (G.diff (meetHeight h k) e=G.diff h e ∧ G.diff (joinHeight h k) e=G.diff k e) ∨
      (G.diff (meetHeight h k) e=G.diff k e ∧ G.diff (joinHeight h k) e=G.diff h e) := by
  rcases G.wall_order hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by simp only [diff,meetHeight,joinHeight,min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b, and_self])
  · exact Or.inr (by simp only [diff,meetHeight,joinHeight,min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b, and_self])

theorem meet_join_fit {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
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

theorem meet_join_cost {S T : Finset (Fin n × Bool)} {h k : Fin N→ℤ}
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
end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

abbrev Word (n : Nat) := Fin n → Bool
abbrev Port (n : Nat) := Fin n × Bool
def consistent {n : Nat} (w : Word n) (S : Finset (Port n)) := ∀ v ∈ S, w v.1=v.2
def target {n : Nat} (A : Finset (Word n)) (S : Finset (Port n)) := ∃ w ∈ A, consistent w S
def full {n : Nat} (w : Word n) : Finset (Port n) := Finset.univ.filter (fun v => w v.1=v.2)
theorem consistent_full {n : Nat} (w : Word n) : consistent w (full w) :=
  fun v hv => (Finset.mem_filter.mp hv).2

theorem split_bound {n b : Nat} {f : Finset (Port n) → ℕ}
    (hf : ∀ X Y, f X ≤ b → f Y ≤ b → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (conflict : ∀ S i s, (i,s) ∈ S → (i,!s) ∈ S → b < f S)
    (B : Finset (Word n)) (ne : B.Nonempty) (cheap : ∀ w ∈ B, f (full w) ≤ b) :
    ∃ S, (∀ i s, (∀ w ∈ B, w i = s) → (i,s) ∈ S) ∧ f S + B.card ≤ b+1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨u,hu⟩ := ne
    by_cases same : ∀ w ∈ B, w = u
    · have eq : B = {u} := Finset.ext fun w => by
        simp only [Finset.mem_singleton]
        exact ⟨same w, fun h => h ▸ hu⟩
      refine ⟨full u, fun i s h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩, ?_⟩
      simpa [eq] using Nat.add_le_add_right (cheap u hu) 1
    · push_neg at same
      obtain ⟨v,hv,hdiff⟩ := same
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ u i := by
        by_contra! h
        exact hdiff (funext h)
      let P (w : Word n) := w i = u i
      let L := B.filter P
      let R := B.filter (fun w => ¬ P w)
      have hLu : u ∈ L := Finset.mem_filter.mpr ⟨hu,rfl⟩
      have hRv : v ∈ R := Finset.mem_filter.mpr ⟨hv,hi⟩
      have left := ih L (Finset.filter_ssubset.mpr ⟨v,hv,hi⟩) ⟨u,hLu⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      have right := ih R (Finset.filter_ssubset.mpr ⟨u,hu,fun h => h rfl⟩) ⟨v,hRv⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      obtain ⟨X,hX,cX⟩ := left
      obtain ⟨Y,hY,cY⟩ := right
      have pL : 0 < L.card := Finset.card_pos.mpr ⟨u,hLu⟩
      have pR : 0 < R.card := Finset.card_pos.mpr ⟨v,hRv⟩
      have hx : (i,u i) ∈ X := hX _ _ fun w hw => (Finset.mem_filter.mp hw).2
      have hy : (i, !(u i)) ∈ Y := by
        apply hY
        intro w hw
        have h : w i ≠ u i := (Finset.mem_filter.mp hw).2
        cases h₁ : w i <;> cases h₂ : u i <;> simp_all
      have costly := conflict (X ∪ Y) i (u i) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
      have hsub := hf X Y (by omega) (by omega)
      have counts : L.card + R.card = B.card := Finset.card_filter_add_card_filter_not P
      refine ⟨X ∩ Y, fun j s h => Finset.mem_inter.mpr ⟨hX j s (fun w hw =>
        h w (Finset.mem_filter.mp hw).1), hY j s (fun w hw => h w (Finset.mem_filter.mp hw).1)⟩, ?_⟩
      omega

namespace Network
variable {n r N q : ℕ}

theorem meet_mode (G : Network n r N q) {h k : Fin N → Int}
    (equal : G.mode h=G.mode k) : G.mode (meetHeight h k)=G.mode h := by
  funext j
  change decide (min (h _) (k _) % 2=1)=_
  rcases le_total (h (G.representative j)) (k (G.representative j)) with le|le
  · rw [min_eq_left le];rfl
  · rw [min_eq_right le];exact congrFun equal.symm j

theorem join_mode (G : Network n r N q) {h k : Fin N → Int}
    (equal : G.mode h=G.mode k) : G.mode (joinHeight h k)=G.mode h := by
  funext j
  change decide (max (h _) (k _) % 2=1)=_
  rcases le_total (h (G.representative j)) (k (G.representative j)) with le|le
  · rw [max_eq_right le];exact congrFun equal.symm j
  · rw [max_eq_left le];rfl

noncomputable def best (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ) (c : Fin r → Bool)
    (S : Finset (Port n)) : ℕ := by
  classical
  exact if p : ∃ x, x ≤ B ∧ ∃ h, G.Fit S h ∧ G.mode h = c ∧ G.cost toll h = x then Nat.find p else B+1

theorem best_le (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ) (c : Fin r → Bool)
    (S : Finset (Port n)) : G.best toll B c S ≤ B+1 := by
  classical
  unfold best
  split
  · rename_i p
    have := (Nat.find_spec p).1
    convert Nat.le_succ_of_le this
  · exact le_rfl

theorem best_spec (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ) (c : Fin r → Bool)
    (S : Finset (Port n)) (le : G.best toll B c S ≤ B) :
    ∃ h, G.Fit S h ∧ G.mode h = c ∧ G.cost toll h = G.best toll B c S := by
  classical
  unfold best at le ⊢
  split at le
  · rename_i p
    rw [dif_pos p]
    convert (Nat.find_spec p).2 using 4
  · omega

theorem best_min (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ) (c : Fin r → Bool)
    (S : Finset (Port n)) (h : Fin N → Int) (fit : G.Fit S h) (md : G.mode h = c) :
    G.best toll B c S ≤ G.cost toll h := by
  classical
  by_cases small : G.cost toll h ≤ B
  · have p : ∃ x, x ≤ B ∧ ∃ h, G.Fit S h ∧ G.mode h = c ∧ G.cost toll h = x := ⟨_,small,h,fit,md,rfl⟩
    unfold best
    rw [dif_pos p]
    convert Nat.find_min' p ⟨small,h,fit,md,rfl⟩
  · have := G.best_le toll B c S
    omega

theorem best_submod (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ) (c : Fin r → Bool)
    (X Y : Finset (Port n)) (hx : G.best toll B c X ≤ B) (hy : G.best toll B c Y ≤ B) :
    G.best toll B c (X ∩ Y) + G.best toll B c (X ∪ Y) ≤ G.best toll B c X + G.best toll B c Y := by
  obtain ⟨h,hf,hm,hc⟩ := G.best_spec toll B c X hx
  obtain ⟨k,kf,km,kc⟩ := G.best_spec toll B c Y hy
  have same : G.mode h = G.mode k := hm.trans km.symm
  have even := G.sameParity_of_mode hf kf same
  obtain ⟨meet,join⟩ := G.meet_join_fit hf kf even
  have cons := G.meet_join_cost hf kf even toll
  have a := G.best_min toll B c _ _ meet ((G.meet_mode same).trans hm)
  have b := G.best_min toll B c _ _ join ((G.join_mode same).trans hm)
  omega

theorem lower (G : Network n r N q) (toll : Fin q → Int → Nat) (B : ℕ)
    (A : Finset (Word n)) (spec : ∀ S, (∃ h, G.Fit S h ∧ G.cost toll h≤B) ↔ target A S) :
    A.card ≤ 2^r*(B+1) := by
  classical
  let bank (c : Fin r → Bool) := A.filter (fun w => G.best toll B c (full w) ≤ B)
  have bound (c : Fin r → Bool) : (bank c).card ≤ B + 1 := by
    by_cases ne : (bank c).Nonempty
    · have conflict (S : Finset (Port n)) (i : Fin n) (s : Bool)
          (hl : (i,s) ∈ S) (hr : (i,!s) ∈ S) : B < G.best toll B c S := by
        by_contra! small
        obtain ⟨h,hf,_,hc⟩ := G.best_spec toll B c S small
        obtain ⟨w, -, hw⟩ := (spec S).1 ⟨h,hf,by omega⟩
        have eq : s = !s := (hw _ hl).symm.trans (hw _ hr)
        cases s <;> contradiction
      obtain ⟨S,-,hs⟩ := split_bound (G.best_submod toll B c) conflict (bank c) ne
        (fun w hw => (Finset.mem_filter.mp hw).2)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have cover : A ⊆ Finset.univ.biUnion bank := by
    intro w hw
    obtain ⟨h,hf,hc⟩ := (spec (full w)).2 ⟨w,hw,consistent_full w⟩
    have le := G.best_min toll B (G.mode h) _ h hf rfl
    exact Finset.mem_biUnion.mpr ⟨G.mode h,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hw,by omega⟩⟩
  have total := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun c _ => bound c)))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun] using total

end Network
end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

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




inductive Node (n B r : Nat) where
  | zero
  | one
  | port (v : Port n)
  | ref (j : Fin r) (b : Bool)
  | relay (c : Code r) (v : Port n) (j : Fin r)
  | shadow (c : Code r) (v : Port n)
  | flag (f : Fin (B+1))
  | mid (c : Code r) (v : Port n) (f : Fin (B+1))
abbrev NodeIndex (n B r : Nat) :=
  Unit ⊕ Unit ⊕ (Port n) ⊕ (Fin r × Bool) ⊕ (Code r × Port n × Fin r) ⊕ (Code r × Port n) ⊕ (Fin (B+1)) ⊕ (Code r × Port n × Fin (B+1))
def encNode (n B r : Nat) : Node n B r ≃ NodeIndex n B r where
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
noncomputable instance (n B r : Nat) : Fintype (Node n B r) := Fintype.ofEquiv _ (encNode n B r).symm
inductive Edge (n B r : Nat) where
  | anchor
  | portRange (v : Port n)
  | refPair (j : Fin r)
  | refRange (j : Fin r) (b : Bool)
  | relayLink (c : Code r) (v : Port n) (j : Fin r)
  | scan (c : Code r) (v : Port n) (k : Fin (r+1))
  | shadowRange (c : Code r) (v : Port n)
  | flagRange (f : Fin (B+1))
  | midRange (c : Code r) (v : Port n) (f : Fin (B+1))
  | left (c : Code r) (v : Port n) (f : Fin (B+1))
  | right (c : Code r) (v : Port n) (f : Fin (B+1))
abbrev EdgeIndex (n B r : Nat) :=
  Unit ⊕ (Port n) ⊕ (Fin r) ⊕ (Fin r × Bool) ⊕ (Code r × Port n × Fin r) ⊕ (Code r × Port n × Fin (r+1)) ⊕ (Code r × Port n) ⊕ (Fin (B+1)) ⊕ (Code r × Port n × Fin (B+1)) ⊕ (Code r × Port n × Fin (B+1)) ⊕ (Code r × Port n × Fin (B+1))
def encEdge (n B r : Nat) : Edge n B r ≃ EdgeIndex n B r where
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
noncomputable instance (n B r : Nat) : Fintype (Edge n B r) := Fintype.ofEquiv _ (encEdge n B r).symm
variable {n B r : Nat}
def stage (c : Code r) (v : Port n) (k : Nat) : Node n B r := atStage (.port v) (.shadow c v) (.relay c v) k
def tail : Edge n B r → Node n B r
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
def head : Edge n B r → Node n B r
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
def kind : Edge n B r → Fin 4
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
def group : Node n B r → Fin (r+1)
  | .ref j _ | .relay _ _ j => j.succ
  | _ => 0
def link (x y : Node n B r) := ∃ e, kind e≠0 ∧ ((tail e=x ∧ head e=y) ∨ (tail e=y ∧ head e=x))
theorem symLink {x y : Node n B r} (h : link x y) : link y x := by
  obtain ⟨e,h,ends⟩ := h
  exact ⟨e,h,ends.symm⟩
theorem edgeLink (e : Edge n B r) (h : kind e≠0) : link (tail e) (head e) :=
  ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩
def rep (g : Fin (r+1)) : Node n B r := Fin.cases .zero (fun j => .ref j false) g
theorem reaches (x : Node n B r) : Relation.ReflTransGen link x (rep (group x)) := by
  have one : Relation.ReflTransGen link (.one : Node n B r) .zero := .single (symLink (edgeLink .anchor (by simp [kind])))
  have ref (j : Fin r) (b : Bool) : Relation.ReflTransGen link (.ref j b : Node n B r) (.ref j false) := by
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

theorem components (x y : Node n B r) : Relation.ReflTransGen link x y ↔ group x=group y := by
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
    have rev {a b : Node n B r} (h : Relation.ReflTransGen link a b) : Relation.ReflTransGen link b a := by
      induction h with
      | refl => exact .refl
      | tail _ edge ih => exact ih.head (symLink edge)
    exact hx.trans (rev hy)
set_option maxHeartbeats 1700000 in
theorem bounds (n B r : Nat) :
    Fintype.card (Node n B r) ≤ 64*(n+1)*(r+B+2)*(2^r+1) ∧
    Fintype.card (Edge n B r) ≤ 64*(n+1)*(r+B+2)*(2^r+1) := by
  rw [Fintype.card_congr (encNode n B r),Fintype.card_congr (encEdge n B r)]
  simp only [NodeIndex,EdgeIndex,Code,Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  constructor <;> ring_nf <;> omega
end Star

namespace Star
variable {n B r : Nat}
noncomputable abbrev nodeCount (n B r : ℕ) := Fintype.card (Node n B r)
noncomputable abbrev edgeCount (n B r : ℕ) := Fintype.card (Edge n B r)

noncomputable def indexNode {n B r : ℕ} : Node n B r ≃ Fin (nodeCount n B r) := Fintype.equivFin _
noncomputable def indexEdge {n B r : ℕ} : Edge n B r ≃ Fin (edgeCount n B r) := Fintype.equivFin _

noncomputable def indexedTail (e : Fin (edgeCount n B r)) : Fin (nodeCount n B r) :=
  indexNode (tail (n:=n) (B:=B) (r:=r) (indexEdge.symm e))

noncomputable def indexedHead (e : Fin (edgeCount n B r)) : Fin (nodeCount n B r) :=
  indexNode (head (n:=n) (B:=B) (r:=r) (indexEdge.symm e))

noncomputable def indexedKind (e : Fin (edgeCount n B r)) : Fin 4 :=
  kind ((indexEdge (n:=n) (B:=B) (r:=r)).symm e)

theorem indexed_link (x y : Node n B r) :
    Links (indexedTail (n:=n) (B:=B) (r:=r)) (indexedHead (n:=n) (B:=B) (r:=r)) (indexedKind (n:=n) (B:=B) (r:=r))
        (indexNode x) (indexNode y) ↔ link (n:=n) (B:=B) (r:=r) x y := by
  constructor
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge.symm e,nonzero,?_⟩
    simpa only [indexedTail,indexedHead,indexNode.injective.eq_iff] using ends
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge e,?_,?_⟩
    · simpa only [indexedKind,Equiv.symm_apply_apply] using nonzero
    · simpa only [indexedTail,indexedHead,Equiv.symm_apply_apply,indexNode.injective.eq_iff] using ends

noncomputable def network (n B r : Nat) : Network n r (nodeCount n B r) (edgeCount n B r) where
  source := indexNode .zero
  port := fun i => indexNode (.port i)
  tail := indexedTail (n:=n) (B:=B) (r:=r)
  head := indexedHead (n:=n) (B:=B) (r:=r)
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
    rw [← components (n:=n) (B:=B) (r:=r) x y]
    constructor
    · intro h
      have transfer (a b : Fin (nodeCount n B r))
          (e : Links (indexedTail (n:=n) (B:=B) (r:=r)) (indexedHead (n:=n) (B:=B) (r:=r)) indexedKind a b) :
          link (n:=n) (B:=B) (r:=r) (indexNode.symm a) (indexNode.symm b) := by
        apply (indexed_link (n:=n) (B:=B) (r:=r) _ _).mp
        simpa only [Equiv.apply_symm_apply] using e
      have h' := Relation.ReflTransGen.lift indexNode.symm transfer _ _ h
      simpa only [Function.onFun,Equiv.symm_apply_apply] using h'
    · intro h
      exact Relation.ReflTransGen.lift indexNode (fun a b h => (indexed_link (n:=n) (B:=B) (r:=r) a b).mpr h) _ _ h

@[simp] theorem source_index : (network n B r).source = indexNode .zero := rfl

@[simp] theorem port_index (i : Port n) :
    (network n B r).port i = indexNode (.port i) := rfl

@[simp] theorem tail_index (e : Edge n B r) :
    (network n B r).tail (indexEdge e) = indexNode (tail (n:=n) (B:=B) (r:=r) e) := by
  simp only [network,indexedTail,Equiv.symm_apply_apply]

@[simp] theorem head_index (e : Edge n B r) :
    (network n B r).head (indexEdge e) = indexNode (head (n:=n) (B:=B) (r:=r) e) := by
  simp only [network,indexedHead,Equiv.symm_apply_apply]

@[simp] theorem kind_index (e : Edge n B r) :
    (network n B r).kind (indexEdge e) = kind e := by
  simp only [network,indexedKind,Equiv.symm_apply_apply]

@[simp] theorem group_index (x : Node n B r) :
    (network n B r).group (indexNode x) = group x := by
  simp only [network,Equiv.symm_apply_apply]

@[simp] theorem diff_index (h : Fin (nodeCount n B r) → ℤ) (e : Edge n B r) :
    (network n B r).diff h (indexEdge e) = h (indexNode (head (n:=n) (B:=B) (r:=r) e))-h (indexNode (tail (n:=n) (B:=B) (r:=r) e)) := by
  simp only [Network.diff,head_index,tail_index]


end Star

end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

namespace Star
variable {n B r : Nat}
def Good (S : Finset (Port n)) (h : Node n B r → Int) :=
  h .zero=0 ∧ (∀ v, h (.port v)=(if v ∈ S then 2 else 0)) ∧
  (∀ x, -(2:Int)≤h x ∧ h x≤2) ∧ ∀ e, WallOK (kind e) (h (head e)-h (tail e))
def codeOf (h : Node n B r → Int) : Code r := fun j => decide (h (.ref j false) % 2=1)
theorem read (S : Finset (Port n)) (h : Node n B r → Int) (good : Good S h) :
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

noncomputable def fee (enable : Bool) (send : Code r → Port n → Fin (B+1) → Prop)
    (e : Edge n B r) (z : Int) : Nat := by
  classical
  exact match e with
  | .anchor => if enable then 0 else B+1
  | .flagRange _ => if z=1 then 1 else 0
  | .right c v f => if send c v f ∧ z<0 then B+1 else 0
  | _ => 0
def delta (h : Node n B r → Int) (e : Edge n B r) := h (head e)-h (tail e)

theorem interpret (enable : Bool) (send : Code r → Port n → Fin (B+1) → Prop)
    (S : Finset (Port n)) (h : Node n B r → Int) (good : Good S h)
    (total : (∑ e, fee enable send e (delta h e))≤B) :
    enable=true ∧ ∃ c f, ∀ v ∈ S, ¬ send c v f := by
  classical
  let pay (e : Edge n B r) := fee enable send e (delta h e)
  have bound (e : Edge n B r) : pay e≤B :=
    le_trans (Finset.single_le_sum (f:=pay) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)) total
  have readS := read S h good
  obtain ⟨hz,_,_,walls⟩ := good
  have a := walls .anchor
  change h .one-h .zero=1 at a
  have one : h .one=1 := by omega
  have en : enable=true := by
    have q := bound .anchor
    cases enable <;> simp_all [pay,fee]
  have low : ∃ f : Fin (B+1), h (.flag f)=0 := by
    by_contra! none
    have flagPay (f : Fin (B+1)) : pay (.flagRange f)=1 := by
      have fl := walls (.flagRange f)
      change (h (.flag f)-h .one).natAbs=1 at fl
      have hi : h (.flag f)=2 := by have := none f; omega
      simp [pay,fee,delta,head,tail,hi,one]
    have inj : Set.InjOn (fun f : Fin (B+1) => (Edge.flagRange f : Edge n B r))
        (Finset.univ : Finset (Fin (B+1))) := fun a _ b _ e => Edge.flagRange.inj e
    have lim : ∑ e ∈ Finset.univ.image (fun f : Fin (B+1) => (Edge.flagRange f : Edge n B r)), pay e
        ≤ ∑ e, pay e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_image inj] at lim
    simp only [flagPay, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at lim
    exact (by change (∑ e, pay e)≤B at total;omega)
  obtain ⟨f,lo⟩ := low
  let c := codeOf h
  refine ⟨en,c,f,?_⟩
  intro v hv route
  have shadow : h (.shadow c v)=2 := by simpa [c,hv] using readS v
  have ml := walls (.left c v f)
  have odd := walls (.midRange c v f)
  change (h (.mid c v f)-h (.shadow c v)).natAbs≤1 at ml
  change (h (.mid c v f)-h .zero).natAbs=1 at odd
  have m1 : h (.mid c v f)=1 := by omega
  have bd := bound (.right c v f)
  simp [pay,fee,delta,head,tail,route,lo,m1] at bd

theorem realize (send : Code r → Port n → Fin (B+1) → Prop)
    (S : Finset (Port n)) (c : Code r) (pick : Fin (B+1)) (run : ∀ v ∈ S, ¬ send c v pick) :
    ∃ h : Node n B r → Int, Good S h ∧ (∑ e, fee true send e (delta h e)) ≤ B := by
  classical
  let input (v : Port n) : Int := if v ∈ S then 2 else 0
  let shadow (t : Code r) (v : Port n) : Int := if t=c then input v else 0
  let flag (f : Fin (B+1)) : Int := if f=pick then 0 else 2
  let middle (t : Code r) (v : Port n) (f : Fin (B+1)) : Int := if shadow t v=2 ∨ f≠pick then 1 else -1
  let ref (j : Fin r) (b : Bool) : Int := if c j != b then 1 else 0
  have io (v) : input v=0 ∨ input v=2 := by unfold input;split <;> simp
  have so (t v) : shadow t v=0 ∨ shadow t v=2 := by unfold shadow;split <;> simp [io]
  have fo (f) : flag f=0 ∨ flag f=2 := by unfold flag;split <;> simp
  have mo (t v f) : middle t v f=1 ∨ middle t v f= -1 := by unfold middle;split <;> simp
  have ex (t : Code r) (v : Port n) := connect_path (fun j => c j != t j) (input v) (shadow t v)
    (io v) (so t v) (by
      by_cases same : t=c
      · left;simp [shadow,same]
      · right
        obtain ⟨j,ne⟩ := Function.ne_iff.mp same
        exact ⟨j,by cases h1 : c j <;> cases h2 : t j <;> simp_all⟩)
  let relay (t : Code r) (v : Port n) := Classical.choose (ex t v)
  have path (t v) := Classical.choose_spec (ex t v)
  let h : Node n B r → Int := fun
    | .zero => 0
    | .one => 1
    | .port v => input v
    | .ref j b => ref j b
    | .relay t v j => relay t v j
    | .shadow t v => shadow t v
    | .flag f => flag f
    | .mid t v f => middle t v f
  have range (a : Node n B r) : -(2:Int) ≤ h a ∧ h a ≤ 2 := by
    cases a with
    | zero => change -(2:Int) ≤ 0 ∧ (0:Int) ≤ 2;decide
    | one => change -(2:Int) ≤ 1 ∧ (1:Int) ≤ 2;decide
    | port v => change -2 ≤ input v ∧ input v ≤ 2;rcases io v with eq|eq <;> omega
    | ref j b => change -2 ≤ ref j b ∧ ref j b ≤ 2;unfold ref;split <;> decide
    | relay t v j => exact ⟨by have a := ((path t v).1 j).1;change -2 ≤ relay t v j;change 0 ≤ relay t v j at a;omega,((path t v).1 j).2.1⟩
    | shadow t v => change -2 ≤ shadow t v ∧ shadow t v ≤ 2;rcases so t v with eq|eq <;> omega
    | flag f => change -2 ≤ flag f ∧ flag f ≤ 2;rcases fo f with eq|eq <;> omega
    | mid t v f => change -2 ≤ middle t v f ∧ middle t v f ≤ 2;rcases mo t v f with eq|eq <;> omega
  have walls (e : Edge n B r) : WallOK (kind e) (delta h e) := by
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
  let T : Finset (Edge n B r) := (Finset.univ.erase pick).image Edge.flagRange
  have hT : T.card = B := by
    rw [Finset.card_image_of_injective _ (fun a b e => Edge.flagRange.inj e),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have bill (e : Edge n B r) :
      fee true send e (delta h e) = if e ∈ T then 1 else 0 := by
    cases e with
    | anchor | portRange | refPair | refRange | relayLink | scan | shadowRange | midRange | left =>
      simp [fee,T]
    | flagRange f =>
      change (if flag f-1=1 then 1 else 0)=_
      by_cases eq : f=pick <;> simp [flag,eq,T]
    | right t v f =>
      change (if send t v f ∧ flag f-middle t v f<0 then B+1 else 0)=_
      have nt : (Edge.right t v f : Edge n B r) ∉ T := by simp [T]
      rw [if_neg nt]
      by_cases eq : f=pick
      · by_cases hi : shadow t v=2
        · have tc : t=c := by by_contra neq;simp [shadow,neq] at hi
          subst t
          have hv : v ∈ S := by by_contra no;simp [shadow,input,no] at hi
          have no : ¬send c v f := eq ▸ run v hv
          simp [no]
        · simp [flag,middle,eq,hi]
      · simp [middle,flag,eq]
  simp_rw [bill]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one, hT]

end Star
end PEqualNP.Outside.L_lib_2915

namespace PEqualNP.Outside.L_lib_2915

namespace Star
variable {n B r : Nat}
theorem goodIff (S : Finset (Port n)) (h : Fin (nodeCount n B r) → Int) :
    (network n B r).Fit S h ↔ Good S (h ∘ indexNode) := by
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

theorem billEq (pay : Edge n B r → Int → Nat) (h : Fin (nodeCount n B r) → Int) :
    (network n B r).cost (fun e => pay (indexEdge.symm e)) h =
      ∑ e, pay e (delta (h ∘ indexNode) e) := by
  unfold Network.cost
  symm
  apply Fintype.sum_equiv indexEdge
  intro e
  simp only [Equiv.symm_apply_apply,delta,Function.comp_def,diff_index]


theorem compile (A : Finset (Word n)) (hc : A.card ≤ 2^r*(B+1)) :
    ∃ (enable : Bool) (word : Code r → Fin (B+1) → Word n),
      ∀ S, target A S ↔ enable=true ∧ ∃ c f, consistent (word c f) S := by
  classical
  rcases A.eq_empty_or_nonempty with empty | ⟨w,hw⟩
  · subst A
    refine ⟨false, fun _ _ _ => false, ?_⟩
    intro S
    simp [target]
  have card : Fintype.card ↥A ≤ Fintype.card (Code r × Fin (B+1)) := by simpa [Code] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  have : Nonempty ↥A := ⟨⟨w,hw⟩⟩
  let dd : Code r × Fin (B+1) → ↥A := Function.invFun e
  have inv (a : ↥A) : dd (e a) = a := Function.leftInverse_invFun e.injective a
  refine ⟨true, fun c f => (dd (c,f)).val, ?_⟩
  intro S
  simp only [true_and]
  constructor
  · rintro ⟨v,hv,hfit⟩
    refine ⟨(e ⟨v,hv⟩).1, (e ⟨v,hv⟩).2, ?_⟩
    change consistent (dd (e ⟨v,hv⟩)).val S
    rw [inv]
    exact hfit
  · rintro ⟨c,f,h⟩
    exact ⟨_, (dd (c,f)).property, h⟩

theorem upper (A : Finset (Word n)) (hc : A.card ≤ 2^r*(B+1)) :
    ∃ toll, ∀ S, (network n B r).Draw toll S B ↔ target A S := by
  classical
  obtain ⟨enable,word,ok⟩ := compile (B:=B) (r:=r) A hc
  let send := fun (c : Code r) (v : Port n) (f : Fin (B+1)) => word c f v.1 ≠ v.2
  let pay := fee enable send
  refine ⟨fun e => pay (indexEdge.symm e),?_⟩
  intro S
  rw [Network.draw_iff,ok]
  constructor
  · rintro ⟨h,fit,bill⟩
    rw [billEq] at bill
    obtain ⟨yes,c,f,pass⟩ := interpret enable send S (h ∘ indexNode) ((goodIff S h).mp fit) bill
    exact ⟨yes,c,f,fun v hv => not_not.mp (pass v hv)⟩
  · rintro ⟨yes,c,f,run⟩
    obtain ⟨h,good,total⟩ := realize send S c f (fun v hv => not_not.mpr (run v hv))
    let z := h ∘ indexNode.symm
    have back : z ∘ indexNode=h := by funext a;simp [z]
    refine ⟨z,(goodIff S z).mpr (back ▸ good),?_⟩
    rw [billEq,back]
    simpa only [pay,yes] using total
end Star

end PEqualNP.Outside.L_lib_2915
open PEqualNP.Outside.L_lib_2915 in

theorem PEqualNP.Outside.L_lib_2915 : (∀ n r B : Nat, let V := Fin n × Bool
  let W := Fin n → Bool
  let target := fun (A : Finset W) (S : Finset V) =>
    ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2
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
      (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ B
  let host := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4) =>
    Function.Injective port ∧ (∀ i, port i ≠ s) ∧
    ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
      let link := fun u v : Fin N => ∃ e, kind e ≠ 0 ∧
        ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
      ∀ u v, Relation.ReflTransGen link u v ↔ group u = group v
  let limit := 64*(n+1)*(r+B+2)*(2^r+1)
  (∃ N q : Nat, N ≤ limit ∧ q ≤ limit ∧ ∃ s port a b kind,
    host N q s port a b kind ∧ ∀ A : Finset W, A.card ≤ 2^r*(B+1) →
      ∃ toll, ∀ S, models N q s port a b kind toll S ↔ target A S) ∧
  ∀ N q s port a b kind, host N q s port a b kind → ∀ toll (A : Finset W),
    (∀ S, models N q s port a b kind toll S ↔ target A S) → A.card ≤ 2^r*(B+1)) := by
  classical
  intro n r B V W tgt models host limit
  refine ⟨?_,?_⟩
  · let G := Star.network n B r
    obtain ⟨nb,qb⟩ := Star.bounds n B r
    refine ⟨_,_,nb,qb,G.source,G.port,G.tail,G.head,G.kind,?_,?_⟩
    · exact ⟨G.inj,G.offSource,G.group,G.sourceGroup,G.portGroup,G.components⟩
    · intro A hc
      exact Star.upper A hc
  · intro N q s port a b kind hhost toll A sound
    obtain ⟨inj,off,g,gs,gp,groups⟩ := hhost
    let G : Network n r N q := ⟨s,port,a,b,kind,g,inj,off,gs,gp,groups⟩
    apply G.lower toll B A
    intro S
    exact (G.draw_iff toll S B).symm.trans (sound S)
