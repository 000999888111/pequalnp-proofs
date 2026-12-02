import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619
import Mathlib


namespace PEqualNP.Outside.L_pcx_620
open PEqualNP.Outside.L_pcx_619

namespace Trace
open Moves Clamp Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
abbrev Ports (k : Nat) := Fin (k+1)

def lookup (p : Ports k → V) (v : V) := (List.finRange (k+1)).find? (fun i => p i == v)
def tag (p : Ports k → V) (e : V × Bool) := (lookup p e.1).map (fun i => (i,e.2))
def project (p : Ports k → V) (u : List (V × Bool)) := u.filterMap (tag p)

lemma lookup_spec (p : Ports k → V) (inj : Function.Injective p) (i : Ports k) (v : V) :
    lookup p v = some i ↔ p i = v := by
  constructor
  · intro eq
    simpa only [beq_iff_eq] using List.find?_some eq
  · rintro rfl
    cases eq : lookup p (p i) with
    | none =>
      have no := List.find?_eq_none.mp eq i (List.mem_finRange i)
      simp at no
    | some j =>
      have h : p j = p i := by simpa only [beq_iff_eq] using List.find?_some eq
      rw [inj h]

lemma recorded (p : Ports k → V) (inj : Function.Injective p)
    (u : List (V × Bool)) (i : Ports k) :
    displacement (project p u) i = displacement u (p i) := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    obtain ⟨v,b⟩ := e
    cases eq : lookup p v with
    | none =>
      have ne : v ≠ p i := fun h => by have := (lookup_spec p inj i v).2 h.symm; simp_all
      simpa [project,tag,eq,displacement,ne] using ih
    | some j =>
      have hj := (lookup_spec p inj j v).1 eq
      have test : j=i ↔ v=p i := by rw [← hj]; exact inj.eq_iff.symm
      simpa [project,tag,eq,displacement,test] using ih

lemma project_append (p : Ports k → V) (u v : List (V × Bool)) :
    project p (u++v) = project p u ++ project p v := by simp [project]

lemma projected_prefix (p : Ports k → V) (u : List (V × Bool)) (r : Nat) :
    (project p u).take (project p (u.take r)).length = project p (u.take r) := by
  conv_lhs => rw [← List.take_append_drop r u,project_append]
  simp

def portsAt (H : V → ℤ) (p : Ports k → V) (w : List (Ports k × Bool)) (t : Nat)
    (i : Ports k) := H (p i) + 2 * displacement (w.take t) i

noncomputable def profile (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) (v : V) :=
  (List.range t).foldl (fun a j => min (hi G p (portsAt H p w (j+1)) v)
    (max (lo G p (portsAt H p w (j+1)) v) a)) (H v)

lemma profile_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    profile G H p w (t+1) = clip G p (portsAt H p w (t+1)) (profile G H p w t) := by
  funext v
  simp [profile,clip,List.range_succ]

def norm (X Y : V → ℤ) := ∑ v, (X v-Y v).natAbs

noncomputable def variation (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :=
  ((List.range t).map (fun j => norm (profile G H p w (j+1)) (profile G H p w j))).sum

lemma var_succ (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (t : Nat) :
    variation G H p w (t+1) = variation G H p w t +
      norm (profile G H p w (t+1)) (profile G H p w t) := by
  simp [variation,List.range_succ]

lemma clamp_cost (G : SimpleGraph V) (p : Ports k → V) (h : Ports k → ℤ)
    (X Y : V → ℤ) (a : ∀ v, lo G p h v ≤ X v ∧ X v ≤ hi G p h v) :
    norm (clip G p h Y) Y + norm X (clip G p h Y) = norm X Y := by
  unfold norm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have bounds := a v
  unfold clip
  omega

lemma changed_norm (X Y Z : V → ℤ) (v : V)
    (jump : (X v-Y v).natAbs=2) (others : ∀ j, j≠v → X j=Y j) :
    norm X Z ≤ norm Y Z + 2 := by
  calc
    _ ≤ ∑ j, ((Y j-Z j).natAbs + (if j=v then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases eq : j=v
      · subst j; simp; omega
      · simp [eq,others _ eq]
    _ = _ := by simp [norm,Finset.sum_add_distrib]

lemma ports_sample (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat)
    (ok : fits G p (portsAt H p w t)) :
    profile G H p w t ∘ p = portsAt H p w t := by
  funext i
  cases t with
  | zero => simp [profile,portsAt,displacement]
  | succ j => rw [Function.comp_apply,profile_succ]; exact at_port G conn p _ ok _ i

lemma profile_unit (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (w : List (Ports k × Bool)) (initial : unit G H) (conn : G.Connected) (t : Nat) :
    unit G (profile G H p w t) ∧ ∀ v, profile G H p w t v % 2 = H v % 2 := by
  induction t with
  | zero => exact ⟨initial,fun _ => rfl⟩
  | succ t ih =>
    rw [profile_succ]
    apply clip_unit conn p initial ih.1 _ _ ih.2
    intro i
    unfold portsAt
    omega

end Trace

namespace Trace
open Moves Clamp Physical Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem lower_bound (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (u : List (V × Bool)) (ok : legal G H u) :
    let w := project p u
    (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*u.length := by
  let w := project p u
  let q := fun r => (project p (u.take r)).length
  let X := sample H u
  let Y := profile G H p w
  let C := variation G H p w
  have portEq (r : Nat) : portsAt H p w (q r) = X r ∘ p := by
    funext i
    unfold portsAt
    rw [show w.take (q r) = project p (u.take r) from projected_prefix p u r,recorded p inj]
    rfl
  have valid (r : Nat) (hr : r ≤ u.length) : unit G (X r) := prefix_tight G H u initial ok r hr
  have fit (r : Nat) (hr : r ≤ u.length) : fits G p (portsAt H p w (q r)) := by
    rw [portEq]
    exact fun i j => (dist_info conn (valid r hr) (p i) (p j)).1
  have inv (r : Nat) (hr : r ≤ u.length) :
      (∀ t ≤ q r, fits G p (portsAt H p w t)) ∧ C (q r) + norm (X r) (Y (q r)) ≤ 2*r := by
    induction r with
    | zero =>
      have q0 : q 0=0 := rfl
      refine ⟨fun t ht => ?_,?_⟩
      · have eq : t=q 0 := by omega
        rw [eq]; exact fit 0 hr
      · simp [q0,C,variation,norm,X,Y,profile,sample,Raise.height,displacement]
    | succ r ih =>
      have lt : r<u.length := by omega
      obtain ⟨oldfit,oldcost⟩ := ih (by omega)
      have small : q (r+1)=q r ∨ q (r+1)=q r+1 := by
        unfold q
        rw [List.take_succ_eq_append_getElem lt,project_append]
        cases h : tag p u[r] <;> simp [project,h]
      have step : norm (X (r+1)) (Y (q r)) ≤ norm (X r) (Y (q r)) + 2 := by
        apply changed_norm _ _ _ u[r].1
        · change (sample H u (r+1) _ - sample H u r _).natAbs=2
          rw [next H u r lt]
          cases h : u[r].2 <;> simp [h] <;> omega
        · intro j hj
          change sample H u (r+1) j = sample H u r j
          rw [next H u r lt]
          simp [Ne.symm hj]
      refine ⟨fun t ht => ?_,?_⟩
      · by_cases eq : t=q (r+1)
        · rw [eq]; exact fit (r+1) hr
        · exact oldfit t (by omega)
      · rcases small with same | inc
        · rw [same]; omega
        · have a (v : V) := inside conn (valid (r+1) hr) p v
          have price := clamp_cost G p (portsAt H p w (q (r+1))) (X (r+1)) (Y (q r))
            (by rw [portEq]; exact a)
          rw [inc] at price ⊢
          change norm (clip G p _ _) _ + norm _ (clip G p _ _) = _ at price
          rw [← profile_succ] at price
          change norm (Y (q r+1)) (Y (q r)) + norm (X (r+1)) (Y (q r+1)) = _ at price
          have ds : C (q r+1) = C (q r) + norm (Y (q r+1)) (Y (q r)) := var_succ _ _ _ _ _
          omega
  have final := inv u.length (Nat.le_refl _)
  have last : q u.length = w.length := by simp [q,w]
  rw [last] at final
  exact ⟨final.1,by change C w.length ≤ _; omega⟩

end Trace

namespace Trace
open Moves Clamp Raise Trips Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

lemma up_count (vertices : List V) (v : V) :
    displacement (vertices.map (fun j => (j,true))) v = (vertices.count v : ℤ) := by
  induction vertices with
  | nil => rfl
  | cons i vs ih =>
    simp only [List.map_cons,List.count_cons,Nat.cast_add]
    change (if i=v then (1:ℤ) else 0) + displacement _ _ = _
    rw [ih]
    by_cases h : i=v <;> simp [h,beq_iff_eq] <;> omega

theorem ascent (G : SimpleGraph V) (H x y : V → ℤ)
    (a : tight G H x) (b : tight G H y) (le : ∀ v, x v ≤ y v) :
    ∃ vs : List V, Trip G H x y (vs.map (fun v => (v,true))) ∧
      vs.length=remaining x y ∧ ∀ v, (vs.count v : ℤ)=y v-x v := by
  obtain ⟨vs,len,route⟩ := shortest_raise G H x y a b le
  have trip := from_route G H x y vs route
  refine ⟨vs,trip,len,fun v => ?_⟩
  have h := congrFun trip.finish v
  change x v + displacement _ v = y v at h
  rw [up_count] at h
  omega

lemma projected_list (p : Ports k → V) (b : Bool) (vs : List V) :
    project p (vs.map (fun v => (v,b))) = (vs.filterMap (lookup p)).map (fun i => (i,b)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases eq : lookup p v <;> simpa [project,tag,eq] using ih

lemma lookup_count (p : Ports k → V) (inj : Function.Injective p) (vs : List V)
    (i : Ports k) : (vs.filterMap (lookup p)).count i = vs.count (p i) := by
  rw [List.count_filterMap,List.count_eq_countP]
  apply congrArg (fun f => vs.countP f)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,lookup_spec p inj]
  exact eq_comm

lemma one_record (p : Ports k → V) (inj : Function.Injective p) (vs : List V)
    (i : Ports k) (b : Bool) (cnt : ∀ j, vs.count (p j) = if j=i then 1 else 0) :
    project p (vs.map (fun v => (v,b))) = [(i,b)] := by
  let l := vs.filterMap (lookup p)
  have c (j : Ports k) : l.count j = if j=i then 1 else 0 := (lookup_count p inj vs j).trans (cnt j)
  have all : ∀ j∈l, i=j := by
    intro j hj
    by_contra ne
    have z := c j
    simp [Ne.symm ne] at z
    exact (List.count_pos_iff.mpr hj).ne' z
  have len := (List.count_eq_length.mpr all)
  have one : l.count i=1 := by simpa using c i
  have eq := List.replicate_count_eq_of_count_eq_length len
  rw [one] at eq
  rw [projected_list,show vs.filterMap (lookup p) = [i] from eq.symm]
  rfl

theorem phase (G : SimpleGraph V) (H x y : V → ℤ) (p : Ports k → V)
    (inj : Function.Injective p) (a : tight G H x) (b : tight G H y)
    (i : Ports k) (s : Bool)
    (mon : ∀ v, if s then x v ≤ y v else y v ≤ x v)
    (delta : ∀ j, y (p j)-x (p j) = if j=i then (if s then 1 else -1) else 0) :
    ∃ u, Trip G H x y u ∧ project p u = [(i,s)] ∧
      2*u.length = norm (height H y) (height H x) := by
  cases s with
  | true =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G H x y a b mon
    refine ⟨_,trip,one_record p inj vs i true (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases eq : j=i <;> simp [eq] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.true_eq,if_true] at z
      unfold height
      omega
  | false =>
    obtain ⟨vs,trip,len,cnt⟩ := ascent G (fun v => -H v) (fun v => -x v) (fun v => -y v)
      ((neg_tight _ _ _).mpr a) ((neg_tight _ _ _).mpr b) (fun v => neg_le_neg (mon v))
    have tr := flip_trip trip
    have eq : ((vs.map (fun v => (v,true))).map Trips.flip) = vs.map (fun v => (v,false)) := by
      simp [List.map_map,Function.comp_def,Trips.flip]
    rw [eq] at tr
    refine ⟨_,tr,one_record p inj vs i false (fun j => ?_),?_⟩
    · have h := cnt (p j)
      have d := delta j
      by_cases e : j=i <;> simp [e] at h d ⊢ <;> omega
    · simp only [List.length_map,len,remaining,norm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have z := mon v
      simp only [Bool.false_eq_true,if_false] at z
      unfold height
      omega

end Trace

namespace Trace
open Clamp Moves Raise Trips Physical Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

theorem construct (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (ok : ∀ t ≤ w.length, fits G p (portsAt H p w t)) :
    ∃ u, project p u = w ∧ legal G H u ∧ 2*u.length = variation G H p w w.length := by
  let Y := profile G H p w
  let h := portsAt H p w
  let x := fun t v => (Y t v-H v)/2
  have yh (t : Nat) : height H (x t) = Y t := by
    funext v
    have par := (profile_unit G H p w initial conn t).2 v
    change Y t v % 2 = H v % 2 at par
    change H v + 2*((Y t v-H v)/2) = Y t v
    omega
  have tightX (t : Nat) : tight G H (x t) := by
    intro v z e
    rw [yh]
    exact (profile_unit G H p w initial conn t).1 v z e
  have hp (t : Nat) (ht : t ≤ w.length) (i : Ports k) : Y t (p i) = h t i :=
    congrFun (ports_sample G H p w initial conn t (ok t ht)) i
  have start : x 0 = fun _ => 0 := by
    funext v
    change (H v - H v)/2=0
    simp
  have build (t : Nat) (ht : t ≤ w.length) :
      ∃ u, Trip G H (fun _ => 0) (x t) u ∧ project p u = w.take t ∧
        2*u.length=variation G H p w t := by
    induction t with
    | zero =>
      refine ⟨[],⟨?_,?_⟩,rfl,rfl⟩
      · rw [start,shift_nil]
      · intro j; simpa [shift_nil,tight,height,unit] using initial
    | succ t ih =>
      have lt : t<w.length := by omega
      obtain ⟨u,trip,pr,cost⟩ := ih (by omega)
      let e := w[t]
      have dp (i : Ports k) : h (t+1) i = h t i + (if e.1=i then (if e.2 then 2 else -2) else 0) :=
        next (H ∘ p) w t lt i
      have old (v : V) (i : Ports k) :
          h t i - G.dist (p i) v ≤ Y t v ∧ Y t v ≤ h t i + G.dist (p i) v := by
        have a := abs_le.mp (dist_info conn (profile_unit G H p w initial conn t).1 (p i) v).1
        rw [← hp t (by omega) i]
        change -(G.dist (p i) v : ℤ) ≤ Y t (p i)-Y t v ∧
          Y t (p i)-Y t v ≤ (G.dist (p i) v : ℤ) at a
        omega
      have dir (v : V) : if e.2 then x t v ≤ x (t+1) v else x (t+1) v ≤ x t v := by
        have step : Y (t+1) v = min (hi G p (h (t+1)) v) (max (lo G p (h (t+1)) v) (Y t v)) :=
          congrFun (profile_succ G H p w t) v
        have a := congrFun (yh t) v
        have b := congrFun (yh (t+1)) v
        unfold height at a b
        cases sign : e.2 with
        | true =>
          have ub : Y t v ≤ hi G p (h (t+1)) v := by
            apply le_inf'
            intro i _
            have q := (old v i).2
            have d := dp i
            simp only [sign,if_true] at d
            split at d <;> omega
          simp only [if_true]
          omega
        | false =>
          have lb : lo G p (h (t+1)) v ≤ Y t v := by
            apply sup'_le
            intro i _
            have q := (old v i).1
            have d := dp i
            simp only [sign,Bool.false_eq_true,if_false] at d
            split at d <;> omega
          simp only [Bool.false_eq_true,if_false]
          omega
      have delta (j : Ports k) : x (t+1) (p j)-x t (p j) =
          if j=e.1 then (if e.2 then 1 else -1) else 0 := by
        have a := congrFun (yh t) (p j)
        have b := congrFun (yh (t+1)) (p j)
        unfold height at a b
        rw [hp t (by omega)] at a
        rw [hp (t+1) ht] at b
        have d := dp j
        by_cases eq : j=e.1 <;> cases sign : e.2 <;> simp [eq,Ne.symm,sign] at a b d ⊢ <;> omega
      obtain ⟨v,vtrip,vpr,vlen⟩ := phase G H _ _ p inj (tightX t) (tightX (t+1)) e.1 e.2 dir delta
      refine ⟨u++v,concatenate trip vtrip,?_,?_⟩
      · rw [project_append,pr,vpr,List.take_succ_eq_append_getElem lt]
      · rw [yh,yh] at vlen
        rw [List.length_append,var_succ]
        change 2*(u.length+v.length) = variation G H p w t + norm (Y (t+1)) (Y t)
        omega
  obtain ⟨u,trip,pr,cost⟩ := build w.length (Nat.le_refl _)
  refine ⟨u,by simpa using pr,?_,cost⟩
  intro j _ v z adj
  have good := trip.every j
  have zero (l : List (V × Bool)) : shifted (fun _ => 0) l = displacement l := by
    funext a; simp [shifted]
  rw [zero] at good
  exact legal_mod good v z adj

theorem exact_budget (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (initial : unit G H)
    (w : List (Ports k × Bool)) (b : Nat) :
    (∃ u : List (V × Bool), u.length ≤ b ∧ project p u = w ∧ legal G H u) ↔
      (∀ t ≤ w.length, fits G p (portsAt H p w t)) ∧ variation G H p w w.length ≤ 2*b := by
  constructor
  · rintro ⟨u,ub,rfl,ok⟩
    obtain ⟨fit,cost⟩ := lower_bound G H p conn inj initial u ok
    exact ⟨fit,by omega⟩
  · rintro ⟨fit,budget⟩
    obtain ⟨u,recorded,ok,cost⟩ := construct G H p conn inj initial w fit
    exact ⟨u,by omega,recorded,ok⟩

end Trace

namespace Trace
open Clamp Physical Moves
variable {V : Type} [Fintype V] [DecidableEq V] {k : Nat}

def language (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V) : Set (List (Ports k × Bool)) :=
  {w | ∃ u, project p u = w ∧ legal G H u}
def positive (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V) : Set (List (Ports k × Bool)) :=
  {w | w∈language G H p ∧ ∀ e∈w, e.2=true}

theorem mem_language (G : SimpleGraph V) (H : V → ℤ) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (hu : unit G H) (w : List (Ports k × Bool)) :
    w∈language G H p ↔ ∀ t≤w.length, fits G p (portsAt H p w t) := by
  constructor
  · rintro ⟨u,rfl,ok⟩
    exact (lower_bound G H p conn inj hu u ok).1
  · intro fit
    obtain ⟨u,hw,ok,_⟩ := construct G H p conn inj hu w fit
    exact ⟨u,hw,ok⟩

theorem profile_eq_language (G : SimpleGraph V) (p : Ports k → V)
    (conn : G.Connected) (inj : Function.Injective p) (H K : V → ℤ)
    (hu : unit G H) (ku : unit G K) (delta : ∀ i j, H (p i)-H (p j)=K (p i)-K (p j)) :
    language G H p = language G K p := by
  ext w
  rw [mem_language G H p conn inj hu,mem_language G K p conn inj ku]
  have eq (t) (i j : Ports k) : portsAt H p w t i-portsAt H p w t j=portsAt K p w t i-portsAt K p w t j := by
    have := delta i j
    unfold portsAt
    omega
  simp only [fits,eq]
end Trace
end PEqualNP.Outside.L_pcx_620
namespace PEqualNP.Outside.L_pcx_620.Trace
open PEqualNP.Outside.L_pcx_619
open Moves Raise Physical Trips Clamp
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {k : Nat}
theorem saturate (G : SimpleGraph V) (p : Ports k → V) (conn : G.Connected) (inj : Function.Injective p)
    (H L : V→ℤ) (hu : unit G H) (lu : unit G L) :
    ∃ w ∈ positive G H p, ∀ i j, portsAt H p w w.length i - portsAt H p w w.length j =
      L (p i) - L (p j) := by
  classical
  let o : V := Classical.choice inferInstance
  let d := H o-L o
  let m := (Finset.univ : Finset V).sup (fun v=> (H v-(L v+d)).toNat)
  let Y (v : V) := L v+d+2*(m:ℤ)
  let y (v : V) := (Y v-H v)/2
  have high (v : V) : H v≤Y v := by
    have cmp : (H v-(L v+d)).toNat ≤ m := Finset.le_sup (f:=fun a => (H a-(L a+d)).toNat) (Finset.mem_univ v)
    dsimp [Y]
    omega
  have eq (v : V) : H v+2*y v=Y v := by
    have hh := (dist_info conn hu v o).2
    have hl := (dist_info conn lu v o).2
    dsimp [y,Y,d]
    omega
  have init : tight G H (fun _=>0) := by simpa [tight,height,unit] using hu
  have final : tight G H y := by
    intro v z adj
    change |(H v+2*y v)-(H z+2*y z)|=1
    rw [eq,eq]
    simpa [Y] using lu v z adj
  obtain ⟨vs,trip,_,_⟩ := ascent G H (fun _=>0) y init final (by
    intro v
    have h := high v
    dsimp [y]
    omega)
  let u := vs.map (fun v=>(v,true))
  let w := project p u
  have ok : legal G H u := by
    intro t ht v z e
    have h := trip.every t
    have zero (l : List (V × Bool)) : shifted (fun _=>0) l=displacement l := by
      funext a;simp [shifted]
    rw [zero] at h
    exact legal_mod h v z e
  have pos : ∀ a∈w, a.2=true := by
    dsimp [w,u]
    rw [projected_list]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rfl
  refine ⟨w,⟨⟨u,rfl,ok⟩,pos⟩,?_⟩
  have endpoint (i : Ports k) : portsAt H p w w.length i=Y (p i) := by
    have done := congrFun trip.finish (p i)
    have disp : displacement u (p i)=y (p i) := by simpa [shifted,u] using done
    simp only [portsAt,List.take_length,w,recorded p inj,disp,eq]
  intro i j
  rw [endpoint,endpoint]
  dsimp [Y]
  omega

theorem ordered_le (G : SimpleGraph V) (p : Ports k → V) (conn : G.Connected) (inj : Function.Injective p)
    (H K L : V→ℤ) (hu : unit G H) (ku : unit G K) (lu : unit G L)
    (incl : positive G H p ⊆ positive G K p) (a b : Ports k)
    (metric : (G.dist (p b) (p a) : ℤ)=L (p b)-L (p a)) :
    K (p b)-K (p a)≤H (p b)-H (p a) := by
  obtain ⟨w,hw,ep⟩ := saturate G p conn inj H L hu lu
  have mem := (incl hw).1
  have fit := (mem_language G K p conn inj ku w).mp mem w.length le_rfl b a
  have eq := ep b a
  rw [metric] at fit
  have hi := (abs_le.mp fit).2
  unfold portsAt at eq hi
  omega
end PEqualNP.Outside.L_pcx_620.Trace


namespace PEqualNP.Outside.L_pcx_620.Grid
open PEqualNP.Outside.L_pcx_619.Clamp

abbrev V (W B : Nat) := Fin (W+1) × Fin (B+1)
def graph (W B : Nat) : SimpleGraph (V W B) where
  Adj u v := Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  symm := ⟨by intro u v h; simpa only [Nat.dist_comm v.1.val u.1.val,Nat.dist_comm v.2.val u.2.val] using h⟩
  loopless := ⟨by intro u; simp [Nat.dist]⟩
def point (W B x y : Nat) : V W B :=
  (⟨min x W,by omega⟩,⟨min y B,by omega⟩)
variable {W B : Nat}
theorem atPoint (v : V W B) : point W B v.1.val v.2.val=v := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [point] <;> omega
theorem rightEdge {x y : Nat} (h : x<W) :
    (graph W B).Adj (point W B x y) (point W B (x+1) y) := by
  change Nat.dist (min x W) (min (x+1) W)+Nat.dist (min y B) (min y B)=1
  unfold Nat.dist
  omega
theorem upEdge {x y : Nat} (h : y<B) :
    (graph W B).Adj (point W B x y) (point W B x (y+1)) := by
  change Nat.dist (min x W) (min x W)+Nat.dist (min y B) (min (y+1) B)=1
  unfold Nat.dist
  omega

theorem horizontal (x y d : Nat) (h : x+d≤W) :
    ∃ w : (graph W B).Walk (point W B x y) (point W B (x+d) y), w.length=d := by
  induction d with
  | zero => exact ⟨.nil,rfl⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.concat (rightEdge (by omega)),by rw [SimpleGraph.Walk.length_concat,hw]⟩
theorem vertical (x y d : Nat) (h : y+d≤B) :
    ∃ w : (graph W B).Walk (point W B x y) (point W B x (y+d)), w.length=d := by
  induction d with
  | zero => exact ⟨.nil,rfl⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.concat (upEdge (by omega)),by rw [SimpleGraph.Walk.length_concat,hw]⟩

theorem connected (W B : Nat) : (graph W B).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨point W B 0 0,?_⟩
  intro v
  obtain ⟨a,_⟩ := horizontal (B:=B) 0 0 v.1.val (by have := v.1.isLt; omega : 0+v.1.val≤W)
  obtain ⟨b,_⟩ := vertical (W:=W) v.1.val 0 v.2.val (by have := v.2.isLt; omega : 0+v.2.val≤B)
  have ar := a.reachable
  have br := b.reachable
  simp only [Nat.zero_add] at ar
  simp only [Nat.zero_add,atPoint] at br
  exact ar.trans br

def level (v : V W B) : ℤ := (v.1.val : ℤ)+(v.2.val : ℤ)
theorem levelUnit (W B : Nat) : unit (graph W B) level := by
  intro u v h
  change Nat.dist u.1.val v.1.val+Nat.dist u.2.val v.2.val=1 at h
  unfold Nat.dist at h
  unfold level
  rw [abs_eq (by decide : 0≤(1:ℤ))]
  omega

theorem bottomDist (a b : Fin (W+1)) (h : a≤b) :
    ((graph W B).dist (a,0) (b,0):ℤ)=(b.val:ℤ)-a.val := by
  have ab : a.val≤b.val := h
  obtain ⟨walk,len⟩ := horizontal (B:=B) a.val 0 (b.val-a.val) (by have := b.isLt;omega : a.val+(b.val-a.val)≤W)
  have pa : point W B a.val 0=(a,0) := by apply Prod.ext <;> apply Fin.ext <;> simp [point] <;> omega
  have pb : point W B (a.val+(b.val-a.val)) 0=(b,0) := by apply Prod.ext <;> apply Fin.ext <;> simp [point] <;> omega
  have upper := SimpleGraph.dist_le walk
  rw [len,pa,pb] at upper
  have lower := (dist_info (connected W B) (levelUnit W B) (b,0) (a,0)).1
  rw [SimpleGraph.dist_comm] at lower
  simp only [level,Fin.val_zero,Nat.cast_zero,add_zero] at lower
  exact le_antisymm (by omega) ((le_abs_self _).trans lower)

def nextHeight (h : ℤ) (c : Fin 3) : ℤ := if (h+1)%3 = (c.val:ℤ) then h+1 else h-1
theorem nextStep (h : ℤ) (c : Fin 3) : nextHeight h c=h+1 ∨ nextHeight h c=h-1 := by
  unfold nextHeight
  split <;> simp_all
theorem nextResidue (h : ℤ) (a b : Fin 3) (ha : h%3=(a.val:ℤ)) (hn : a≠b) :
    nextHeight h b%3=(b.val:ℤ) := by
  have diff : a.val≠b.val := fun e => hn (Fin.ext e)
  have := a.isLt
  have := b.isLt
  unfold nextHeight
  split <;> omega

def bottom (F : Nat → Nat → Fin 3) : Nat → ℤ
  | 0 => (F 0 0).val
  | i+1 => nextHeight (bottom F i) (F (i+1) 0)
def liftLine (F : Nat → Nat → Fin 3) (i : Nat) : Nat → ℤ
  | 0 => bottom F i
  | j+1 => nextHeight (liftLine F i j) (F i (j+1))

theorem lifted (f : V W B → Fin 3) (proper : ∀ u v, (graph W B).Adj u v → f u≠f v) :
    ∃ H : V W B → ℤ, (∀ v, H v%3=(f v).val) ∧ unit (graph W B) H := by
  let F (i j : Nat) := f (point W B i j)
  let L := liftLine F
  have res0 (i : Nat) (hi : i≤W) : (bottom F i)%3=((F i 0).val:ℤ) := by
    induction i with
    | zero =>
      change ((F 0 0).val : ℤ) % 3 = _
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (F 0 0).isLt)
    | succ i ih => exact nextResidue _ _ _ (ih (by omega)) (proper _ _ (rightEdge (by omega)))
  have res (i j : Nat) (hi : i≤W) (hj : j≤B) : L i j%3=((F i j).val:ℤ) := by
    induction j with
    | zero => exact res0 i hi
    | succ j ih => exact nextResidue _ _ _ (ih (by omega)) (proper _ _ (upEdge (by omega)))
  have vstep (i j : Nat) : L i (j+1)=L i j+1 ∨ L i (j+1)=L i j-1 := nextStep _ _
  have hstep (i j : Nat) (hi : i<W) (hj : j≤B) :
      L (i+1) j=L i j+1 ∨ L (i+1) j=L i j-1 := by
    induction j with
    | zero => exact nextStep _ _
    | succ j ih =>
      have old := ih (by omega)
      have a := vstep i j
      have b := vstep (i+1) j
      have e := res i (j+1) (by omega) hj
      have d := res (i+1) (j+1) (by omega) hj
      have ne : (F i (j+1)).val≠(F (i+1) (j+1)).val :=
        fun e => proper _ _ (rightEdge hi) (Fin.ext e)
      omega
  refine ⟨fun v => L v.1.val v.2.val,?_,?_⟩
  · intro v
    simpa only [F,atPoint] using res v.1.val v.2.val (by have := v.1.isLt;omega) (by have := v.2.isLt;omega)
  · intro u v e
    change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val=1 at e
    simp only [Nat.dist] at e
    change |L u.1.val u.2.val - L v.1.val v.2.val|=1
    rw [abs_eq (by decide : 0≤(1:ℤ))]
    by_cases h : u.1.val=v.1.val
    · have h' : u.2.val+1=v.2.val ∨ v.2.val+1=u.2.val := by omega
      rcases h' with hh|hh
      · have d := vstep u.1.val u.2.val
        rw [hh,h] at d
        rw [h]
        omega
      · have d := vstep v.1.val v.2.val
        rw [hh] at d
        rw [h]
        omega
    · have k : u.2.val=v.2.val := by omega
      have h' : u.1.val+1=v.1.val ∨ v.1.val+1=u.1.val := by omega
      rcases h' with hh|hh
      · have d := hstep u.1.val v.2.val (by have := v.1.isLt;omega) (by have := v.2.isLt;omega)
        rw [hh] at d
        rw [k]
        omega
      · have d := hstep v.1.val v.2.val (by have := u.1.isLt;omega) (by have := v.2.isLt;omega)
        rw [hh] at d
        rw [k]
        omega
end PEqualNP.Outside.L_pcx_620.Grid


namespace PEqualNP.Outside.L_pcx_620.Count
theorem image_card {X Y P : Type*} [Fintype P] (S : Set X) (F : X→Y)
    (key : S→P) (onto : Function.Surjective key)
    (same : ∀ a b : S, F a.val=F b.val ↔ key a=key b) :
    (F '' S).ncard=Fintype.card P := by
  classical
  choose rep spec using onto
  let act (p : P) : ↥(F '' S) := ⟨F (rep p).val,⟨(rep p).val,(rep p).property,rfl⟩⟩
  have inj : Function.Injective act := by
    intro i j h
    have e : F (rep i).val = F (rep j).val := congrArg Subtype.val h
    simpa only [spec] using (same _ _).mp e
  have sur : Function.Surjective act := by
    rintro ⟨z,x,hx,rfl⟩
    let a : S := ⟨x,hx⟩
    refine ⟨key a,Subtype.ext ?_⟩
    exact (same (rep (key a)) a).mpr (spec _)
  let e := Equiv.ofBijective act ⟨inj,sur⟩
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card] using (Nat.card_congr e.symm)

def allowed (s a b : Nat) : Finset Nat :=
  (Finset.range (s+1)).filter fun p => (a+p+2*(s-p)) % 3=b

theorem mem_allowed {s a b p : Nat} :
    p∈allowed s a b ↔ p ≤ s ∧ (a+p+2*(s-p)) % 3=b := by
  simp [allowed,Nat.lt_succ_iff]
theorem card_allowed (s a b : Nat) :
    (allowed s a b).card=(List.range (s+1)).countP (fun p => (a+p+2*(s-p)) % 3==b) := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((show (List.range (s+1)).Nodup from List.nodup_range).filter _)]
  congr 1
  ext p
  simp [allowed]
def width {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (i : Fin r) := (q i.succ).val-(q i.castSucc).val
abbrev Keys {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) :=
  ∀ i : Fin r, ↥(allowed (width q i) (s i.castSucc).val (s i.succ).val)

theorem card_keys {r W : Nat} (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) :
    Fintype.card (Keys q s) =
      (List.ofFn (fun i : Fin r => (List.range (width q i+1)).countP
        (fun p => ((s i.castSucc).val+p+2*(width q i-p)) % 3 == (s i.succ).val))).prod := by
  rw [List.prod_ofFn,Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe,card_allowed]

theorem encode (s : Nat) (a b : Fin 3) (loHeight hiHeight : ℤ)
    (hl : loHeight % 3=(a.val:ℤ)) (hr : hiHeight % 3=(b.val:ℤ))
    (bound : |hiHeight-loHeight| ≤ (s:ℤ)) (even : (hiHeight-loHeight-(s:ℤ)) % 2=0) :
    ∃ p : ↥(allowed s a.val b.val), hiHeight-loHeight=2*(p.val:ℤ)-(s:ℤ) := by
  let p := ((hiHeight-loHeight+(s:ℤ))/2).toNat
  have abs := abs_le.mp bound
  have ep : hiHeight-loHeight=2*(p:ℤ)-(s:ℤ) := by dsimp [p];omega
  have cap : p ≤ s := by omega
  have congr : (a.val+p+2*(s-p)) % 3=b.val := by
    have := a.isLt
    have := b.isLt
    omega
  exact ⟨⟨p,mem_allowed.mpr ⟨cap,congr⟩⟩,ep⟩

theorem integrate {r : Nat} {H K : Fin (r+1)→ℤ}
    (steps : ∀ i : Fin r, H i.succ-H i.castSucc=K i.succ-K i.castSucc) :
    ∀ i j, H i-H j=K i-K j := by
  have norm (i : Fin (r+1)) : H i-H 0=K i-K 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => have := steps i;omega
  intro i j
  have := norm i
  have := norm j
  omega
end PEqualNP.Outside.L_pcx_620.Count


namespace PEqualNP.Outside.L_pcx_620.GapWalk

private def integrate (step : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => integrate step n + step n

theorem realize {W r : ℕ} (q : Fin (r+1) → Fin (W+1)) (hq : StrictMono q)
    (p : Fin r → ℕ) (hp : ∀ i, p i ≤ (q i.succ).val - (q i.castSucc).val) (z : ℤ) :
    ∃ H : ℕ → ℕ → ℤ, H (q 0).val 0 = z ∧
      (∀ i : Fin r, H (q i.succ).val 0 - H (q i.castSucc).val 0 =
        2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ)) ∧
      ∀ a b c d : ℕ, Nat.dist a c + Nat.dist b d = 1 →
        |H a b - H c d| = 1 := by
  classical
  let left := fun i : Fin r => (q i.castSucc).val
  let right := fun i : Fin r => (q i.succ).val
  have ordered (i : Fin r) : left i < right i := by
    apply hq
    change i.val < i.val + 1
    omega
  have cap (i : Fin r) : left i + p i ≤ right i := by
    have h := hp i
    change p i ≤ right i - left i at h
    have ho := ordered i
    omega
  have separated (i j : Fin r) (h : i < j) : right i ≤ left j := by
    apply hq.monotone
    change i.val + 1 ≤ j.val
    exact h
  let marked := fun n : ℕ => ∃ i : Fin r, left i ≤ n ∧ n < left i + p i
  let step := fun n : ℕ => if marked n then (1 : ℤ) else -1
  have localMark (i : Fin r) (k : ℕ) (hk : left i + k < right i) :
      marked (left i + k) ↔ k < p i := by
    constructor
    · rintro ⟨j, hlo, hhi⟩
      rcases lt_trichotomy j i with h | h | h
      · have hs := separated j i h
        have hc := cap j
        omega
      · subst j
        omega
      · have hs := separated i j h
        omega
    · intro h
      exact ⟨i, by omega, by omega⟩
  have partialSum (i : Fin r) (k : ℕ) (hk : k ≤ right i - left i) :
      integrate step (left i + k) = integrate step (left i) +
        (2 * (min k (p i) : ℕ) - (k : ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ho := ordered i
      have hprev := ih (by omega)
      have hin := localMark i k (by omega)
      rw [show left i + (k+1) = (left i + k) + 1 by omega, integrate, hprev]
      by_cases hkp : k < p i
      · have hstep : step (left i + k) = 1 := if_pos (hin.mpr hkp)
        rw [hstep, min_eq_left (by omega : k+1 ≤ p i),
          min_eq_left (Nat.le_of_lt hkp)]
        push_cast
        ring
      · have hstep : step (left i + k) = -1 := if_neg (fun hm => hkp (hin.mp hm))
        rw [hstep, min_eq_right (by omega : p i ≤ k+1),
          min_eq_right (by omega : p i ≤ k)]
        push_cast
        ring
  let H := fun x y : ℕ => z + integrate step x - integrate step (q 0).val + (y : ℤ)
  refine ⟨H, by simp [H], ?_, ?_⟩
  · intro i
    have h := partialSum i (right i - left i) (le_refl _)
    have ho := ordered i
    have hcap := hp i
    change p i ≤ right i - left i at hcap
    rw [show left i + (right i - left i) = right i by omega, min_eq_right hcap] at h
    change z + integrate step (right i) - integrate step (q 0).val + 0 -
      (z + integrate step (left i) - integrate step (q 0).val + 0) = _
    rw [h]
    change _ = 2 * (p i : ℤ) - (↑(right i - left i) : ℤ)
    ring
  · intro a b c d hd
    simp only [Nat.dist] at hd
    have cases : (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ d = b) ∨
        (c = a ∧ d = b+1) ∨ (c = a ∧ b = d+1) := by omega
    have unit (n : ℕ) : step n = 1 ∨ step n = -1 := by
      by_cases hm : marked n
      · exact Or.inl (if_pos hm)
      · exact Or.inr (if_neg hm)
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases unit a with h | h <;> simp [H, integrate, h] <;> omega
    · rcases unit c with h | h <;> simp [H, integrate, h] <;> omega
    · simp [H] <;> omega
    · simp [H] <;> omega

end PEqualNP.Outside.L_pcx_620.GapWalk


namespace PEqualNP.Outside.L_pcx_620.GapWalk

theorem colors {W B r : ℕ} (q : Fin (r+1) → Fin (W+1))
    (start : Fin (r+1) → Fin 3) (p : Fin r → ℕ)
    (hp : ∀ i, p i ≤ (q i.succ).val - (q i.castSucc).val)
    (allowed : ∀ i : Fin r, ((start i.castSucc).val + p i +
      2 * (((q i.succ).val - (q i.castSucc).val) - p i)) % 3 = (start i.succ).val)
    (H : ℕ → ℕ → ℤ)
    (hzero : H (q 0).val 0 = ((start 0).val : ℤ))
    (hg : ∀ i : Fin r, H (q i.succ).val 0 - H (q i.castSucc).val 0 =
      2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ))
    (hunit : ∀ a b c d : ℕ, Nat.dist a c + Nat.dist b d = 1 →
      |H a b - H c d| = 1) :
    ∃ (f : Fin (W+1) × Fin (B+1) → Fin 3) (height : Fin (W+1) × Fin (B+1) → ℤ),
      (∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 →
        |height u - height v| = 1 ∧ f u ≠ f v) ∧
      (∀ i, f (q i, 0) = start i) ∧
      (∀ v, ((f v).val : ℤ) = height v % 3) ∧
      ∀ i : Fin r, height (q i.succ, 0) - height (q i.castSucc, 0) =
        2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ) := by
  let height := fun v : Fin (W+1) × Fin (B+1) => H v.1.val v.2.val
  let f := fun v : Fin (W+1) × Fin (B+1) =>
    (⟨(height v % 3).toNat, by omega⟩ : Fin 3)
  have spec (v) : ((f v).val : ℤ) = height v % 3 := by
    change ((height v % 3).toNat : ℤ) = _
    omega
  have terminal : ∀ i, H (q i).val 0 % 3 = ((start i).val : ℤ) := by
    intro i
    refine Fin.induction ?_ (fun j ih => ?_) i
    · rw [hzero]
      have bound := (start 0).isLt
      omega
    · let s := (q j.succ).val - (q j.castSucc).val
      let v := (start j.castSucc).val + p j + 2 * (s - p j)
      have hc : (v : ℤ) % 3 = ((start j.succ).val : ℤ) := by exact_mod_cast allowed j
      have hh := hg j
      change H (q j.succ).val 0 - H (q j.castSucc).val 0 = 2 * (p j : ℤ) - (s : ℤ) at hh
      have bound : p j ≤ s := hp j
      let k : ℤ := (H (q j.castSucc).val 0) / 3 + (p j : ℤ) - (s : ℤ)
      have heq : H (q j.succ).val 0 = (v : ℤ) + k * 3 := by
        dsimp only [v, k]
        push_cast [Nat.cast_sub bound]
        omega
      rw [heq]
      simpa using hc
  refine ⟨f, height, ?_, ?_, spec, ?_⟩
  · intro u v h
    have hu : |height u - height v| = 1 := hunit _ _ _ _ h
    refine ⟨hu, ?_⟩
    intro e
    have hv : height u % 3 = height v % 3 := by rw [← spec u, ← spec v, e]
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hu
    omega
  · intro i
    apply Fin.ext
    have hs := spec (q i, (0 : Fin (B+1)))
    change ((f (q i, 0)).val : ℤ) = H (q i).val 0 % 3 at hs
    have hi := terminal i
    omega
  · exact hg

end PEqualNP.Outside.L_pcx_620.GapWalk

namespace PEqualNP.Outside.L_pcx_620.Model
open PEqualNP.Outside.L_pcx_619
open Grid Count
variable {W B r : Nat}
def port (q : Fin (r+1)→Fin (W+1)) (i : Fin (r+1)) : V W B := (q i,0)
def starts (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) : Set (V W B → Fin 3) :=
  { f | (∀ u v, (graph W B).Adj u v → f u≠f v) ∧ ∀ i, f (port q i)=s i }
def heights (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) : Set (V W B → ℤ) :=
  { H | Clamp.unit (graph W B) H ∧ ∀ i,H (port q i)%3=((s i).val:ℤ) }
def mode (b : Bool) (q : Fin (r+1)→Fin (W+1)) (H : V W B→ℤ) : Set (List (Fin (r+1)×Bool)) :=
  if b then Trace.positive (graph W B) H (port q) else Trace.language (graph W B) H (port q)
def tones (f : V W B→Fin 3) (v : V W B) : ℤ := (f v).val
def paint (H : V W B→ℤ) (v : V W B) : Fin 3 := ⟨(H v%3).toNat,by omega⟩
theorem paint_spec (H : V W B→ℤ) (v : V W B) : ((paint H v).val:ℤ)=H v%3 := by
  change ((H v%3).toNat:ℤ)=_
  omega
theorem same_residue (b : Bool) (q : Fin (r+1)→Fin (W+1)) (H K : V W B→ℤ)
    (modEq : ∀ v,H v%3=K v%3) : mode b q H=mode b q K := by
  have em (v : V W B) (d : ℤ) : (H v+2*d)%3=(K v+2*d)%3 := by
    have := modEq v
    omega
  have eq (u : List (V W B×Bool)) : Physical.legal (graph W B) H u ↔ Physical.legal (graph W B) K u := by
    simp only [Physical.legal,Physical.sample,Raise.height,em]
  have lang : Trace.language (graph W B) H (port q)=Trace.language (graph W B) K (port q) := by
    ext w
    change (∃ u, _ ∧ Physical.legal (graph W B) H u) ↔ _
    exact exists_congr fun u => and_congr_right' (eq u)
  cases b <;> simp [mode,Trace.positive,lang]

theorem images (b : Bool) (q : Fin (r+1)→Fin (W+1)) (s : Fin (r+1)→Fin 3) :
    (fun f : V W B→Fin 3 => mode b q (tones f)) '' starts q s = mode b q '' heights (B:=B) q s := by
  ext z
  constructor
  · rintro ⟨f,⟨good,pres⟩,rfl⟩
    obtain ⟨H,res,hu⟩ := lifted f good
    refine ⟨H,⟨hu,fun i => (res _).trans (by rw [pres i])⟩,same_residue b q H (tones f) ?_⟩
    intro v
    dsimp [tones]
    rw [res v, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (f v).isLt)]
  · rintro ⟨H,⟨hu,pres⟩,rfl⟩
    let f := paint H
    have rs (v : V W B) : ((f v).val:ℤ)=H v%3 := paint_spec _ _
    have good (u v : V W B) (e : (graph W B).Adj u v) : f u≠f v := by
      intro eq
      have m := congrArg (fun c : Fin 3 => (c.val:ℤ)) eq
      have a := rs u
      have z := rs v
      have d := (abs_eq (by decide : 0≤(1:ℤ))).mp (hu u v e)
      omega
    refine ⟨f,⟨good,?_⟩,same_residue b q (tones f) H ?_⟩
    · intro i
      apply Fin.ext
      have a := rs (port q i)
      have v := pres i
      omega
    · intro v
      change ((f v).val:ℤ)%3=H v%3
      rw [rs,Int.emod_emod]

theorem port_inj (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) :
    Function.Injective (port (B:=B) q) :=
  fun i j h => hq.injective (congrArg Prod.fst h)

theorem port_metric (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (i : Fin r) :
    ((graph W B).dist (port q i.succ) (port q i.castSucc):ℤ)=
      (width q i:ℤ) := by
  have h : q i.castSucc ≤ q i.succ := (hq (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
  rw [SimpleGraph.dist_comm]
  have m := bottomDist (B:=B) (q i.castSucc) (q i.succ) h
  change ((graph W B).dist (q i.castSucc,0) (q i.succ,0):ℤ) = ((q i.succ).val-(q i.castSucc).val:ℕ)
  rw [m,Nat.cast_sub (show (q i.castSucc).val≤(q i.succ).val from h)]

theorem extract (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3)
    (H : ↥(heights (B:=B) q s)) (i : Fin r) :
    ∃ p : ↥(allowed (width q i) (s i.castSucc).val (s i.succ).val),
      H.val (port q i.succ)-H.val (port q i.castSucc)=2*(p.val:ℤ)-(width q i:ℤ) := by
  have ds := Clamp.dist_info (connected W B) H.property.1 (port q i.succ) (port q i.castSucc)
  rw [port_metric q hq i] at ds
  exact encode _ _ _ _ _ (H.property.2 _) (H.property.2 _) ds.1 ds.2

noncomputable def key (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3)
    (H : ↥(heights (B:=B) q s)) : Keys q s := fun i=>Classical.choose (extract q hq s H i)

theorem key_eq (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3)
    (H : ↥(heights (B:=B) q s)) (i : Fin r) :
    H.val (port q i.succ)-H.val (port q i.castSucc)=2*((key q hq s H i).val:ℤ)-(width q i:ℤ) :=
  Classical.choose_spec (extract q hq s H i)

theorem key_surj (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3) :
    Function.Surjective (key (B:=B) q hq s) := by
  intro P
  let p := fun i => (P i).val
  have cap (i) : p i≤width q i := (mem_allowed.mp (P i).property).1
  have fits (i) : ((s i.castSucc).val+p i+2*(width q i-p i))%3=(s i.succ).val :=
    (mem_allowed.mp (P i).property).2
  obtain ⟨L,base,gaps,gu⟩ := GapWalk.realize q hq p cap (s 0).val
  obtain ⟨f,H,unitAnd,initial,res,inc⟩ := GapWalk.colors (B:=B) q s p cap fits L base gaps gu
  let A : ↥(heights (B:=B) q s) := ⟨H,⟨fun u v e=>(unitAnd u v e).1,fun i => (res (q i, 0)).symm.trans (congrArg (fun c : Fin 3 => (c.val:ℤ)) (initial i))⟩⟩
  refine ⟨A,?_⟩
  funext i
  apply Subtype.ext
  have a := key_eq q hq s A i
  have z := inc i
  change H (q i.succ,0)-H (q i.castSucc,0)=2*((key q hq s A i).val:ℤ)-(width q i:ℤ) at a
  change H (q i.succ,0)-H (q i.castSucc,0)=2*((P i).val:ℤ)-(width q i:ℤ) at z
  omega

theorem classify (b : Bool) (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3)
    (H K : ↥(heights (B:=B) q s)) :
    mode b q H.val=mode b q K.val ↔ key q hq s H=key q hq s K := by
  have inj := port_inj (B:=B) q hq
  constructor
  · intro hm
    have pos : Trace.positive (graph W B) H.val (port q)=Trace.positive (graph W B) K.val (port q) := by
      cases b
      · change Trace.language _ _ _=Trace.language _ _ _ at hm
        simp only [Trace.positive,hm]
      · exact hm
    funext i
    apply Subtype.ext
    have geo : ((graph W B).dist (port q i.succ) (port q i.castSucc):ℤ)=
        level (port (B:=B) q i.succ)-level (port (B:=B) q i.castSucc) := by
      rw [port_metric q hq i]
      have h := (hq (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
      simpa [level,port,width,Nat.cast_sub (show (q i.castSucc).val≤(q i.succ).val from h)]
    have le1 := Trace.ordered_le (graph W B) (port q) (connected _ _) inj H.val K.val level
      H.property.1 K.property.1 (levelUnit _ _) pos.le i.castSucc i.succ geo
    have le2 := Trace.ordered_le (graph W B) (port q) (connected _ _) inj K.val H.val level
      K.property.1 H.property.1 (levelUnit _ _) pos.ge i.castSucc i.succ geo
    have z := key_eq q hq s H i
    have a := key_eq q hq s K i
    omega
  · intro eq
    have steps (i : Fin r) := key_eq q hq s H i
    have delta : ∀ i : Fin r, H.val (port q i.succ)-H.val (port q i.castSucc) =
        K.val (port q i.succ)-K.val (port q i.castSucc) := by
      intro i
      rw [steps,key_eq q hq s K i,eq]
    have same := Trace.profile_eq_language (graph W B) (port q) (connected _ _) inj H.val K.val
      H.property.1 K.property.1 (Count.integrate (H:=H.val ∘ port q) (K:=K.val ∘ port q) delta)
    cases b <;> simp [mode,Trace.positive,same]

theorem total (b : Bool) (q : Fin (r+1)→Fin (W+1)) (hq : StrictMono q) (s : Fin (r+1)→Fin 3) :
    ((fun f : V W B→Fin 3=>mode b q (tones f)) '' starts q s).ncard=Fintype.card (Keys q s) := by
  rw [images]
  exact image_card _ _ (key q hq s) (key_surj q hq s) (classify b q hq s)

end PEqualNP.Outside.L_pcx_620.Model

open PEqualNP.Outside.L_pcx_620 in
theorem PEqualNP.Outside.L_pcx_620 : ∀ (W B r : ℕ) (q : Fin (r+1) → Fin (W+1)) (start : Fin (r+1) → Fin 3),
  StrictMono q →
  let V := Fin (W+1) × Fin (B+1)
  let port := fun i : Fin (r+1) => ((q i, 0) : V)
  let edge := fun u v : V => Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  let starts : Set (V → Fin 3) := {f | (∀ u v, edge u v → f u ≠ f v) ∧
    ∀ i, f (port i) = start i}
  let lang := fun (f : V → Fin 3) => {w : List (Fin (r+1) × Bool) |
    ∃ u : List (V × Bool),
      u.filterMap (fun e => ((List.finRange (r+1)).find? (fun i => port i == e.1)).map
        (fun i => (i,e.2))) = w ∧
      ∀ t ≤ u.length,
        let c := fun a : V =>
          let h := ((u.take t).map (fun e =>
            if e.1 = a then (if e.2 then (1 : ℤ) else -1) else 0)).sum
          (((f a).val : ℤ) + 2*h) % 3
        ∀ v z, edge v z → c v ≠ c z}
  let pos := fun f => {w : List (Fin (r+1) × Bool) | w ∈ lang f ∧ ∀ e ∈ w, e.2 = true}
  let count := (List.ofFn (fun i : Fin r =>
    let s := (q i.succ).val - (q i.castSucc).val
    (List.range (s+1)).countP (fun p =>
      ((start i.castSucc).val + p + 2*(s-p)) % 3 == (start i.succ).val))).prod
  (Set.image lang starts).ncard = count ∧ (Set.image pos starts).ncard = count := by
  intro W B r q start hq
  constructor
  · exact (Model.total (B:=B) false q hq start).trans (Count.card_keys q start)
  · exact (Model.total (B:=B) true q hq start).trans (Count.card_keys q start)
