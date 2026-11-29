import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2893

def WallOK (kind : Fin 4) (d : ℤ) : Prop :=
  if kind=0 then d.natAbs≤1 else if kind=1 then d.natAbs=1 else if kind=2 then d=1 else d=0

def Links {N q : ℕ} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (x y : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x))

structure Network (n r N q : ℕ) where
  source : Fin N
  port : Fin n → Fin N
  tail : Fin q → Fin N
  head : Fin q → Fin N
  kind : Fin q → Fin 4
  group : Fin N → Fin (r+1)
  inj : Function.Injective port
  offSource : ∀ i, port i ≠ source
  sourceGroup : group source=0
  portGroup : ∀ i, group (port i)=0
  components : ∀ x y, Relation.ReflTransGen (Links tail head kind) x y ↔ group x=group y

def Target {n : ℕ} (w : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i<j ∧ i∈S ∧ j∈S then w i j else 0

namespace Network

variable {n r N q : ℕ}

def diff (G : Network n r N q) (h : Fin N → ℤ) (e : Fin q) : ℤ :=
  h (G.head e)-h (G.tail e)

def cost (G : Network n r N q) (toll : Fin q → ℤ → ℕ) (h : Fin N → ℤ) : ℕ :=
  ∑ e : Fin q, toll e (G.diff h e)

structure Fit (G : Network n r N q) (S : Finset (Fin n)) (h : Fin N → ℤ) : Prop where
  anchor : h G.source=0
  ports : ∀ i, h (G.port i)=(if i∈S then 2 else 0)
  range : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (G.kind e) (G.diff h e)

def Prices (G : Network n r N q) (w : Fin n→Fin n→ℕ) (toll : Fin q→ℤ→ℕ) : Prop :=
  ∀ S : Finset (Fin n), ∀ B : ℕ, Target w S≤B ↔
    ∃ h, G.Fit S h ∧ G.cost toll h≤B

end Network

def Represents (n r : ℕ) (bounded : Bool) : Prop :=
  ∃ N q : ℕ, (bounded=true →
    N≤16*(r+1)*(n+1)*(2^r+1) ∧ q≤16*(r+1)*(n+1)*(2^r+1)) ∧
    ∃ G : Network n r N q, ∀ w : Fin n→Fin n→ℕ, ∃ toll, G.Prices w toll

end PEqualNP.Outside.L_lib_2893

namespace PEqualNP.Outside.L_lib_2893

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

def Draw (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n)) (B : ℕ) : Prop :=
  ∃ (h : Fin N→ℤ) (f : Fin N→ℕ→Fin 3) (mid : Fin q→Fin 3),
    h G.source=0 ∧ (∀ i, h (G.port i)=(if i∈S then 2 else 0)) ∧
    (∀ v, Winding (f v) (h v)) ∧
    (∀ e, mid e≠f (G.tail e) 12 ∧ mid e≠f (G.head e) 12 ∧
      WallOK (G.kind e) (G.diff h e)) ∧ G.cost toll h≤B

theorem draw_iff (G : Network n r N q) (toll : Fin q→ℤ→ℕ) (S : Finset (Fin n)) (B : ℕ) :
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
end PEqualNP.Outside.L_lib_2893

namespace PEqualNP.Outside.L_lib_2893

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

private theorem parity_eq_of_link {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (link : Links G.tail G.head G.kind x y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  obtain ⟨e,positive,endpoints⟩ := link
  have even := wall_parity positive (hf.walls e) (kf.walls e)
  dsimp [diff] at even
  rcases endpoints with ⟨first,second⟩ | ⟨first,second⟩ <;>
    rw [first,second] at even <;> omega

theorem parity_eq_of_group {S T : Finset (Fin n)} {h k : Fin N→ℤ}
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

theorem sameParity_of_mode {S T : Finset (Fin n)} {h k : Fin N→ℤ}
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

private theorem wall_order {S T : Finset (Fin n)} {h k : Fin N→ℤ}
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

private theorem wall_reorder {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (G.diff (meetHeight h k) e=G.diff h e ∧ G.diff (joinHeight h k) e=G.diff k e) ∨
      (G.diff (meetHeight h k) e=G.diff k e ∧ G.diff (joinHeight h k) e=G.diff h e) := by
  rcases G.wall_order hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by simp only [diff,meetHeight,joinHeight,min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b, and_self])
  · exact Or.inr (by simp only [diff,meetHeight,joinHeight,min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b, and_self])

theorem meet_join_fit {S T : Finset (Fin n)} {h k : Fin N→ℤ}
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

theorem meet_join_cost {S T : Finset (Fin n)} {h k : Fin N→ℤ}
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
end PEqualNP.Outside.L_lib_2893

namespace PEqualNP.Outside.L_lib_2893

private def pair {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : ℕ :=
  if i<j ∧ i∈S ∧ j∈S then 1 else 0

private theorem pair_le {n : ℕ} (S T : Finset (Fin n)) (i j : Fin n) :
    pair S i j + pair T i j ≤ pair (S∩T) i j + pair (S∪T) i j := by
  by_cases order : i<j
  · by_cases si : i∈S <;> by_cases sj : j∈S <;> by_cases ti : i∈T <;> by_cases tj : j∈T <;>
      simp [pair,order,si,sj,ti,tj]
  · simp [pair,order]

private theorem pair_strict {n : ℕ} {S T : Finset (Fin n)} {i j : Fin n}
    (order : i<j) (si : i∈S) (ti : i∉T) (tj : j∈T) (sj : j∉S) :
    pair S i j + pair T i j < pair (S∩T) i j + pair (S∪T) i j := by
  simp [pair,order,si,ti,tj,sj]

theorem target_strict {n : ℕ} {S T : Finset (Fin n)} (same : S.card=T.card) (different : S≠T) :
    Target (fun _ _ => 1) S + Target (fun _ _ => 1) T <
      Target (fun _ _ => 1) (S∩T) + Target (fun _ _ => 1) (S∪T) := by
  have nsub : ¬ S⊆T := fun inc => different (Finset.eq_of_subset_of_card_le inc same.ge)
  have nsub' : ¬ T⊆S := fun inc => different (Finset.eq_of_subset_of_card_le inc same.le).symm
  obtain ⟨i,si,ti⟩ := Finset.not_subset.mp nsub
  obtain ⟨j,tj,sj⟩ := Finset.not_subset.mp nsub'
  have ne : i≠j := fun eq => ti (eq.symm ▸ tj)
  have found : ∃ i j, pair S i j + pair T i j <
      pair (S∩T) i j + pair (S∪T) i j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,pair_strict lt si ti tj sj⟩
    · refine ⟨j,i,?_⟩
      simpa only [Nat.add_comm (pair T j i),Finset.inter_comm T S,Finset.union_comm T S]
        using (pair_strict gt tj sj si ti)
  obtain ⟨x,y,strict⟩ := found
  have all :
      (∑ i : Fin n, ∑ j : Fin n, (pair S i j + pair T i j)) <
        ∑ i : Fin n, ∑ j : Fin n, (pair (S∩T) i j + pair (S∪T) i j) := by
    apply Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum (fun j _ => pair_le S T i j))
    exact ⟨x,Finset.mem_univ _,Finset.sum_lt_sum (fun j _ => pair_le S T x j)
      ⟨y,Finset.mem_univ _,strict⟩⟩
  simpa only [pair,Target,Finset.sum_add_distrib] using all

theorem represents_lower {n r : ℕ} (existsNetwork : Represents n r false) :
    Nat.choose n (n/2) ≤ 2^r := by
  classical
  obtain ⟨N,q,_,G,allPrices⟩ := existsNetwork
  let w : Fin n→Fin n→ℕ := fun _ _ => 1
  obtain ⟨toll,prices⟩ := allPrices w
  have optimal (S : Finset (Fin n)) := (prices S (Target w S)).mp le_rfl
  choose h fit tight using optimal
  let family := (Finset.univ : Finset (Fin n)).powersetCard (n/2)
  let label (S : ↥family) := G.mode (h S.val)
  have inj : Function.Injective label := by
    intro S T equal
    have sameH := G.sameParity_of_mode (fit S.val) (fit T.val) equal
    apply Subtype.ext
    by_contra unequal
    have s := (Finset.mem_powersetCard.mp S.property).2
    have t := (Finset.mem_powersetCard.mp T.property).2
    have strict := target_strict (s.trans t.symm) unequal
    change Target w S.val+Target w T.val < Target w (S.val∩T.val)+Target w (S.val∪T.val) at strict
    obtain ⟨low,high⟩ := G.meet_join_fit (fit S.val) (fit T.val) sameH
    have conserve := G.meet_join_cost (fit S.val) (fit T.val) sameH toll
    have needL := (prices _ _).mpr ⟨_,low,le_rfl⟩
    have needH := (prices _ _).mpr ⟨_,high,le_rfl⟩
    have canS := tight S.val
    have canT := tight T.val
    omega
  have count := Fintype.card_le_of_injective label inj
  simpa only [family,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_bool] using count

end PEqualNP.Outside.L_lib_2893

namespace PEqualNP.Outside.L_lib_2893.Upper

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

end PEqualNP.Outside.L_lib_2893.Upper

namespace PEqualNP.Outside.L_lib_2893.Upper

variable {n : ℕ}

def orderedWeight (w : Fin n→Fin n→ℕ) (i j : Fin n) : ℕ :=
  if i<j then w i j else w j i

def charge (w : Fin n→Fin n→ℕ) (order : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if order.symm j<order.symm i then orderedWeight w i j else 0

theorem charges_total (w : Fin n→Fin n→ℕ) (o : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (prefixClosed : ∀ i j, o.symm j<o.symm i → i∈S → j∈S) :
    (∑ i : Fin n, if i∈S then charge w o i else 0)=Target w S := by
  let f (i j : Fin n) := if i<j ∧ i∈S ∧ j∈S ∧ o.symm i<o.symm j then w i j else 0
  let g (i j : Fin n) := if i<j ∧ i∈S ∧ j∈S ∧ o.symm j<o.symm i then w i j else 0
  have parts (i j : Fin n) : (if i<j ∧ i∈S ∧ j∈S then w i j else 0)=f i j+g i j := by
    by_cases q : i<j ∧ i∈S ∧ j∈S
    · have re : o.symm i≠o.symm j := fun e => (ne_of_lt q.1) (o.symm.injective e)
      rcases lt_or_gt_of_ne re with up | down
      · simp [f,g,q.1,q.2.1,q.2.2,up,not_lt_of_ge up.le]
      · simp [f,g,q.1,q.2.1,q.2.2,down,not_lt_of_ge down.le]
    · have left : ¬(i<j ∧ i∈S ∧ j∈S ∧ o.symm i<o.symm j) :=
        fun h => q ⟨h.1,h.2.1,h.2.2.1⟩
      have right : ¬(i<j ∧ i∈S ∧ j∈S ∧ o.symm j<o.symm i) :=
        fun h => q ⟨h.1,h.2.1,h.2.2.1⟩
      simp [f,g,q,left,right]
  have line (i : Fin n) : (if i∈S then charge w o i else 0)=∑ j : Fin n,(f j i+g i j) := by
    by_cases incl : i∈S
    · rw [ite_eq_left incl,charge]
      apply Finset.sum_congr rfl
      intro j _
      by_cases rank : o.symm j<o.symm i
      · have inJ := prefixClosed i j rank incl
        have diff : j≠i := fun eq => (ne_of_lt rank) (congrArg o.symm eq)
        rcases lt_or_gt_of_ne diff with first | second
        · simp [orderedWeight,f,g,first,not_lt_of_ge first.le,rank,incl,inJ]
        · simp [orderedWeight,f,g,second,not_lt_of_ge second.le,rank,incl,inJ]
      · simp [f,g,rank]
    · simp [f,g,incl]
  unfold Target
  simp only [line,parts,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => f j i)]

theorem ordered_of_steps (height : Fin n→ℤ)
    (steps : ∀ i j : Fin n, i.val+1=j.val → height j≤height i) :
    ∀ i j : Fin n, i.val≤j.val → height j≤height i := by
  have each (j : ℕ) : ∀ i k : Fin n, k.val=j → i.val≤k.val → height k≤height i := by
    induction j with
    | zero =>
      intro i k eq low
      have same : i=k := Fin.ext (by omega)
      rw [same]
    | succ j ih =>
      intro i k eq low
      by_cases same : i=k
      · rw [same]
      have lt : i.val<k.val := lt_of_le_of_ne low (fun h => same (Fin.ext h))
      let prev : Fin n := ⟨j,by have h:=k.isLt; omega⟩
      exact (steps prev k (by change j+1=k.val; omega)).trans
        (ih i prev rfl (by change i.val≤j; omega))
  exact fun i j h => each j.val i j rfl h

def portValue (S : Finset (Fin n)) (i : Fin n) : ℤ := if i∈S then 2 else 0

theorem port_cases (S : Finset (Fin n)) (i : Fin n) :
    portValue S i=0 ∨ portValue S i=2 := by
  by_cases hi : i∈S <;> simp [portValue,hi]

theorem port_range (S : Finset (Fin n)) (i : Fin n) :
    0≤portValue S i ∧ portValue S i≤2 := by
  rcases port_cases S i with h|h <;> simp [h]

theorem port_even (S : Finset (Fin n)) (i : Fin n) : portValue S i % 2=0 := by
  rcases port_cases S i with h|h <;> simp [h]

theorem port_le (S : Finset (Fin n)) (i j : Fin n) :
    portValue S j≤portValue S i ↔ (j∈S → i∈S) := by
  by_cases jS : j∈S <;> by_cases iS : i∈S <;> simp [portValue,jS,iS]

theorem closed_of_next (o : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (next : Fin n→Fin n)
    (nextVal : ∀ i, i.val+1 < n → (next i).val=i.val+1)
    (ordered : ∀ i, portValue S (o (next i)) ≤ portValue S (o i)) :
    ∀ i j, o.symm j < o.symm i → i∈S → j∈S := by
  have nested := ordered_of_steps (fun i => portValue S (o i)) (by
    intro i j adj
    have h : i.val+1 < n := adj ▸ j.isLt
    have same : next i=j := Fin.ext ((nextVal i h).trans adj)
    simpa only [same] using ordered i)
  intro i j rel hi
  have le := nested (o.symm j) (o.symm i) (Fin.le_iff_val_le_val.mp rel.le)
  rw [o.apply_symm_apply,o.apply_symm_apply] at le
  exact (port_le S j i).mp le hi

theorem step_of_prefix (o : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (next : Fin n→Fin n)
    (nextLe : ∀ i, i.val ≤ (next i).val) (t : ℕ)
    (prefixMember : ∀ i, i∈S ↔ (o.symm i).val < t) :
    ∀ i, portValue S (o (next i)) ≤ portValue S (o i) := by
  intro i
  apply (port_le S _ _).mpr
  intro hi
  have h := (prefixMember _).mp hi
  rw [o.symm_apply_apply] at h
  apply (prefixMember _).mpr
  rw [o.symm_apply_apply]
  exact (nextLe i).trans_lt h

theorem charges_positions (w : Fin n→Fin n→ℕ) (o : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (closed : ∀ i j, o.symm j < o.symm i → i∈S → j∈S) :
    (∑ j : Fin n, if o j∈S then charge w o (o j) else 0)=Target w S := by
  exact (Equiv.sum_comp o (fun i => if i∈S then charge w o i else 0)).trans
    (charges_total w o S closed)

private theorem sum_current_le {E : Type} [Fintype E] (f : E→ℕ) (current : Fin n ↪ E) :
    (∑ j, f (current j)) ≤ ∑ x, f x := by
  classical
  have h := Finset.sum_le_sum_of_subset (f:=f) (Finset.subset_univ (Finset.univ.map current))
  simpa only [Finset.sum_map] using h

theorem cost_at_least {E : Type} [Fintype E] (f : E→ℕ) (current : Fin n ↪ E)
    (w : Fin n→Fin n→ℕ) (o : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (closed : ∀ i j, o.symm j < o.symm i → i∈S → j∈S)
    (charged : ∀ i, f (current i)=if o i∈S then charge w o (o i) else 0) :
    Target w S ≤ ∑ x, f x := by
  rw [← charges_positions w o S closed]
  exact (Finset.sum_congr rfl (fun i _ => (charged i).symm)).le.trans (sum_current_le f current)

theorem cost_exact {E : Type} [Fintype E] (f : E→ℕ) (current : Fin n ↪ E)
    (w : Fin n→Fin n→ℕ) (o : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (closed : ∀ i j, o.symm j < o.symm i → i∈S → j∈S)
    (charged : ∀ i, f (current i)=if o i∈S then charge w o (o i) else 0)
    (zeroElse : ∀ x, (∀ i, current i≠x) → f x=0) :
    (∑ x, f x)=Target w S := by
  classical
  have eq := Finset.sum_subset (f:=f) (Finset.subset_univ (Finset.univ.map current)) (by
    intro e _ absent
    exact zeroElse e (fun i h => absent (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,h⟩)))
  simp only [Finset.sum_map] at eq
  rw [← eq,← charges_positions w o S closed]
  exact Finset.sum_congr rfl (fun i _ => charged i)

end PEqualNP.Outside.L_lib_2893.Upper

namespace PEqualNP.Outside.L_lib_2893.Chains

def prefixSet {n : ℕ} (order : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ (order.symm i).val < t)

private theorem prefix_card {n : ℕ} (order : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (prefixSet order t).card = t := by
  have eq : prefixSet order t =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < t)).map order.toEmbedding := by
    ext i
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨order.symm i, h, order.apply_symm_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa only [Equiv.symm_apply_apply] using hj
  rw [eq, Finset.card_map, Fin.card_filter_val_lt, min_eq_right ht]

private def liftOrder {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr e).trans (finSuccEquiv n).symm)

private theorem lift_symm_zero {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin (n+1)) :
    (liftOrder e p).symm 0 = p := by
  change (finSuccEquiv' p).symm (Option.map e.symm ((finSuccEquiv n) 0)) = p
  rw [finSuccEquiv_zero]
  rfl

private theorem lift_symm_succ {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin (n+1)) (i : Fin n) :
    (liftOrder e p).symm i.succ = p.succAbove (e.symm i) := by
  change (finSuccEquiv' p).symm (Option.map e.symm ((finSuccEquiv n) i.succ)) = _
  rw [finSuccEquiv_succ]
  rfl

private def dropZero {n : ℕ} (S : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i.succ ∈ S)

private theorem eq_of_drop {n : ℕ} {S T : Finset (Fin (n+1))}
    (zero : (0 : Fin (n+1)) ∈ S ↔ (0 : Fin (n+1)) ∈ T) (rest : dropZero S = dropZero T) :
    S = T := by
  ext i
  refine Fin.cases zero (fun j ↦ ?_) i
  have at_j := Finset.ext_iff.mp rest j
  simpa [dropZero] using at_j

private theorem drop_prefix {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin (n+1)) (t : ℕ) :
    dropZero (prefixSet (liftOrder e p) t) =
      prefixSet e (if p.val < t then t-1 else t) := by
  ext i
  simp only [dropZero, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, lift_symm_succ]
  by_cases h : (e.symm i).castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change (e.symm i).val < p.val at h
    change (e.symm i).val < t ↔ (e.symm i).val < (if p.val < t then t-1 else t)
    split <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ (e.symm i).val < p.val at h
    change (e.symm i).val + 1 < t ↔ (e.symm i).val < (if p.val < t then t-1 else t)
    split <;> omega

private theorem lift_prefix_iff {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin (n+1)) (t : ℕ)
    (S : Finset (Fin (n+1))) :
    S = prefixSet (liftOrder e p) t ↔
      ((0 : Fin (n+1)) ∈ S ↔ p.val < t) ∧
        dropZero S = prefixSet e (if p.val < t then t-1 else t) := by
  have zero : (0 : Fin (n+1)) ∈ prefixSet (liftOrder e p) t ↔ p.val < t := by
    simp [prefixSet, lift_symm_zero]
  constructor
  · rintro rfl
    exact ⟨zero, drop_prefix e p t⟩
  · rintro ⟨hzero, hrest⟩
    exact eq_of_drop (hzero.trans zero.symm) (hrest.trans (drop_prefix e p t).symm)

private structure Span (n : ℕ) where
  order : Equiv.Perm (Fin n)
  lo : ℕ
  valid : lo ≤ n-lo

private def Covers {n : ℕ} (c : Span n) (S : Finset (Fin n)) : Prop :=
  ∃ t : ℕ, c.lo ≤ t ∧ t ≤ n-c.lo ∧ S = prefixSet c.order t

private theorem rank_bounds {n : ℕ} {c : Span n} {S : Finset (Fin n)} (h : Covers c S) :
    c.lo ≤ S.card ∧ S.card ≤ n-c.lo := by
  obtain ⟨t, hlo, hhi, heq⟩ := h
  rw [heq, prefix_card _ (hhi.trans (Nat.sub_le _ _))]
  exact ⟨hlo, hhi⟩

private def mainSpan {n : ℕ} (c : Span n) : Span (n+1) :=
  ⟨liftOrder c.order ⟨n-c.lo, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, c.lo, by
    have h := c.valid
    omega⟩

private def sideSpan {n : ℕ} (c : Span n) (h : c.lo < n-c.lo) : Span (n+1) :=
  ⟨liftOrder c.order 0, c.lo+1, by omega⟩

private theorem main_iff {n : ℕ} (c : Span n) (S : Finset (Fin (n+1))) :
    Covers (mainSpan c) S ↔ Covers c (dropZero S) ∧ ((0 : Fin (n+1)) ∈ S →
      (dropZero S).card = n-c.lo) := by
  change (∃ t : ℕ, c.lo ≤ t ∧ t ≤ n+1-c.lo ∧
    S = prefixSet (liftOrder c.order ⟨n-c.lo, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) t) ↔ _
  simp only [lift_prefix_iff]
  have valid := c.valid
  constructor
  · rintro ⟨t, lo, hi, hzero, hrest⟩
    by_cases hasZero : n-c.lo < t
    · have final : t-1 = n-c.lo := by omega
      rw [ite_eq_left hasZero, final] at hrest
      refine ⟨⟨n-c.lo, valid, le_rfl, hrest⟩, fun _ ↦ ?_⟩
      rw [hrest, prefix_card _ (Nat.sub_le _ _)]
    · rw [ite_eq_right hasZero] at hrest
      exact ⟨⟨t, lo, by omega, hrest⟩, fun hz ↦ (hasZero (hzero.mp hz)).elim⟩
  · rintro ⟨⟨t, lo, hi, hrest⟩, final⟩
    by_cases hz : (0 : Fin (n+1)) ∈ S
    · have top := final hz
      rw [hrest, prefix_card _ (hi.trans (Nat.sub_le _ _))] at top
      have hasZero : n-c.lo < t+1 := by omega
      exact ⟨t+1, by omega, by omega, by simp [hz, hasZero], by simpa [hasZero] using hrest⟩
    · have noZero : ¬ n-c.lo < t := by omega
      exact ⟨t, lo, by omega, by simp [hz, noZero], by simpa [noZero] using hrest⟩

private theorem side_iff {n : ℕ} (c : Span n) (h : c.lo < n-c.lo) (S : Finset (Fin (n+1))) :
    Covers (sideSpan c h) S ↔ Covers c (dropZero S) ∧
      (0 : Fin (n+1)) ∈ S ∧ (dropZero S).card < n-c.lo := by
  change (∃ t : ℕ, c.lo+1 ≤ t ∧ t ≤ n+1-(c.lo+1) ∧
    S = prefixSet (liftOrder c.order 0) t) ↔ _
  simp only [lift_prefix_iff]
  constructor
  · rintro ⟨t, lo, hi, hzero, hrest⟩
    have pos : (0 : Fin (n+1)).val < t := by
      change 0 < t
      omega
    rw [ite_eq_left pos] at hrest
    have below : t-1 < n-c.lo := by omega
    refine ⟨⟨t-1, by omega, by omega, hrest⟩, hzero.mpr pos, ?_⟩
    rw [hrest, prefix_card _ (by omega)]
    exact below
  · rintro ⟨⟨t, lo, hi, hrest⟩, hzero, below⟩
    rw [hrest, prefix_card _ (hi.trans (Nat.sub_le _ _))] at below
    have pos : (0 : Fin (n+1)).val < t+1 := by
      change 0 < t+1
      omega
    refine ⟨t+1, by omega, by omega, iff_of_true hzero pos, ?_⟩
    rw [ite_eq_left pos]
    simpa using hrest

private def extendSpans {n : ℕ} {I : Type} (spans : I → Span n) :
    (I ⊕ {i : I // (spans i).lo < n-(spans i).lo}) → Span (n+1)
  | .inl i => mainSpan (spans i)
  | .inr i => sideSpan (spans i.val) i.property

private theorem partition_spans (n : ℕ) :
    ∃ (I : Type) (spans : I → Span n), ∀ S : Finset (Fin n), ∃! i, Covers (spans i) S := by
  induction n with
  | zero =>
    refine ⟨Unit, fun _ ↦ ⟨Equiv.refl _, 0, le_rfl⟩, fun S ↦ ⟨(), ?_, ?_⟩⟩
    · exact ⟨0, le_rfl, le_rfl, Finset.ext (fun i ↦ Fin.elim0 i)⟩
    · intro i _
      exact Subsingleton.elim i ()
  | succ n ih =>
    obtain ⟨I, spans, old⟩ := ih
    refine ⟨_, extendSpans spans, ?_⟩
    intro S
    obtain ⟨i, hi, unique⟩ := old (dropZero S)
    have bounds := rank_bounds hi
    by_cases right : (0 : Fin (n+1)) ∈ S ∧ (dropZero S).card < n-(spans i).lo
    · let j : {i : I // (spans i).lo < n-(spans i).lo} := ⟨i, bounds.1.trans_lt right.2⟩
      refine ⟨Sum.inr j, (side_iff _ j.property S).mpr ⟨hi, right⟩, ?_⟩
      intro a ha
      cases a with
      | inl k =>
        have alt := (main_iff (spans k) S).mp ha
        have eq := unique k alt.1
        subst k
        exact (right.2.ne (alt.2 right.1)).elim
      | inr k =>
        apply congrArg Sum.inr
        apply Subtype.ext
        exact unique k.val ((side_iff _ k.property S).mp ha).1
    · refine ⟨Sum.inl i, (main_iff (spans i) S).mpr ⟨hi, ?_⟩, ?_⟩
      · intro hz
        exact le_antisymm bounds.2 (le_of_not_gt (fun h ↦ right ⟨hz, h⟩))
      · intro a ha
        cases a with
        | inl k => exact congrArg Sum.inl (unique k ((main_iff _ S).mp ha).1)
        | inr k =>
          have alt := (side_iff _ k.property S).mp ha
          have eq := unique k.val alt.1
          exact (right ⟨alt.2.1, by simpa only [eq] using alt.2.2⟩).elim

theorem chain_for_codes {n r : ℕ} (h : Nat.choose n (n/2) ≤ 2^r) :
    ∃ order : (Fin r → Bool) → Equiv.Perm (Fin n),
      ∀ S : Finset (Fin n), ∃ code t, t ≤ n ∧ S = prefixSet (order code) t := by
  classical
  obtain ⟨I, spans, cover⟩ := partition_spans n
  let Middle := {S : Finset (Fin n) // S.card = n/2}
  let middle (i : I) : Middle := ⟨prefixSet (spans i).order (n/2), prefix_card _ (by omega)⟩
  have occupies (i : I) : Covers (spans i) (middle i).val := by
    have h := (spans i).valid
    exact ⟨n/2, by omega, by omega, rfl⟩
  have middle_inj : Function.Injective middle := by
    intro i j eq
    obtain ⟨k, _, only⟩ := cover (middle i).val
    exact (only i (occupies i)).trans (only j (eq.symm ▸ occupies j)).symm
  have capacity : Fintype.card Middle ≤ Fintype.card (Fin r → Bool) := by
    simpa [Middle, Fintype.card_fun] using h
  obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le capacity
  obtain ⟨default, _⟩ := cover ∅
  let _ : Nonempty I := ⟨default⟩
  let encode (i : I) := pack (middle i)
  have encode_inj : Function.Injective encode := pack.injective.comp middle_inj
  let order (code : Fin r → Bool) := (spans (Function.invFun encode code)).order
  refine ⟨order, fun S ↦ ?_⟩
  obtain ⟨i, ⟨t, _, hi, eq⟩, _⟩ := cover S
  exact ⟨encode i, t, hi.trans (Nat.sub_le _ _), by
    simpa only [order, Function.leftInverse_invFun encode_inj i] using eq⟩

end PEqualNP.Outside.L_lib_2893.Chains

namespace PEqualNP.Outside.L_lib_2893.Layout

abbrev Code (r : ℕ) := Fin r → Bool

inductive Node (n r : ℕ) where
  | zero
  | one
  | port (i : Fin n)
  | ref (j : Fin r) (bit : Bool)
  | relay (c : Code r) (purpose : Bool) (t : Fin n) (j : Fin r)
  | shadow (c : Code r) (purpose : Bool) (t : Fin n)
  | down (c : Code r) (t : Fin n)

inductive Edge (n r : ℕ) where
  | anchor
  | portRange (i : Fin n)
  | refPair (j : Fin r)
  | refRange (j : Fin r) (bit : Bool)
  | relayLink (c : Code r) (purpose : Bool) (t : Fin n) (j : Fin r)
  | relayRange (c : Code r) (purpose : Bool) (t : Fin n) (j : Fin r)
  | scan (c : Code r) (purpose : Bool) (t : Fin n) (k : Fin (r+1))
  | shadowRange (c : Code r) (purpose : Bool) (t : Fin n)
  | down (c : Code r) (t : Fin n)
  | order (c : Code r) (t : Fin n)

abbrev Ordering (n r : ℕ) := Code r → Fin n → Fin n

variable {n r : ℕ}

def next (t : Fin n) : Fin n :=
  ⟨min (t.val+1) (n-1), (Nat.min_le_right _ _).trans_lt (by have h := t.isLt; omega)⟩

theorem next_val_step (t : Fin n) (h : t.val+1 < n) : (next t).val=t.val+1 := by
  change min (t.val+1) (n-1)=t.val+1
  exact min_eq_left (by omega)

theorem le_next (t : Fin n) : t ≤ next t := by
  change t.val ≤ min (t.val+1) (n-1)
  exact le_min (by omega) (by have h := t.isLt; omega)

theorem next_last (t : Fin n) (h : t.val+1=n) : next t=t := by
  apply Fin.ext
  change min (t.val+1) (n-1)=t.val
  rw [min_eq_right (by omega)]
  omega

def stage (o : Ordering n r) (c : Code r) (p : Bool) (t : Fin n) (k : ℕ) : Node n r :=
  Upper.atStage (.port (o c t)) (.shadow c p t) (fun j => .relay c p t j) k

@[simp] theorem stage_start (o : Ordering n r) (c : Code r) (p : Bool) (t : Fin n) :
    stage o c p t 0 = .port (o c t) := Upper.at_start _ _ _

@[simp] theorem stage_end (o : Ordering n r) (c : Code r) (p : Bool) (t : Fin n) :
    stage o c p t (r+1) = .shadow c p t := Upper.at_end _ _ _

theorem stage_relay (o : Ordering n r) (c : Code r) (p : Bool) (t : Fin n) (j : Fin r) :
    stage o c p t (j.val+1) = .relay c p t j := Upper.at_relay _ _ _ j

def tail (o : Ordering n r) : Edge n r → Node n r
  | .anchor => .zero
  | .portRange _ => .one
  | .refPair j => .ref j false
  | .refRange _ _ => .one
  | .relayLink c _ _ j => .ref j (!c j)
  | .relayRange _ _ _ _ => .one
  | .scan c p t k => stage o c p t k.val
  | .shadowRange _ _ _ => .one
  | .down c t => .down c t
  | .order c t => .down c t

def head (o : Ordering n r) : Edge n r → Node n r
  | .anchor => .one
  | .portRange i => .port i
  | .refPair j => .ref j true
  | .refRange j b => .ref j b
  | .relayLink c p t j => .relay c p t j
  | .relayRange c p t j => .relay c p t j
  | .scan c p t k => stage o c p t (k.val+1)
  | .shadowRange c p t => .shadow c p t
  | .down c t => .shadow c true t
  | .order c t => .port (o c (next t))

def kind : Edge n r → Fin 4
  | .anchor => 2
  | .portRange _ => 1
  | .refPair _ => 1
  | .refRange _ _ => 0
  | .relayLink _ _ _ _ => 1
  | .relayRange _ _ _ _ => 0
  | .scan _ _ _ _ => 0
  | .shadowRange _ _ _ => 1
  | .down _ _ => 2
  | .order _ _ => 0

def group : Node n r → Fin (r+1)
  | .ref j _ | .relay _ _ _ j => j.succ
  | _ => 0

def link (o : Ordering n r) (x y : Node n r) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((tail o e=x ∧ head o e=y) ∨ (tail o e=y ∧ head o e=x))

theorem link_symm {o : Ordering n r} {x y : Node n r} (h : link o x y) : link o y x := by
  obtain ⟨e,he,ends⟩ := h
  exact ⟨e,he,ends.symm⟩

theorem edge_link (o : Ordering n r) (e : Edge n r) (h : kind e ≠ 0) :
    link o (tail o e) (head o e) :=
  ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

theorem link_group {o : Ordering n r} {x y : Node n r} (h : link o x y) :
    group x=group y := by
  have agrees (e : Edge n r) (h : kind e≠0) : group (tail o e)=group (head o e) := by
    cases e <;> simp [kind,tail,head,group] at h ⊢
  obtain ⟨e,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact agrees e k
  · exact (agrees e k).symm

def representative (g : Fin (r+1)) : Node n r :=
  Fin.cases .zero (fun j => .ref j false) g

private theorem to_zero (o : Ordering n r) :
    Relation.ReflTransGen (link o) (.one : Node n r) .zero :=
  .single (link_symm (edge_link o .anchor (by simp [kind])))

private theorem to_ref (o : Ordering n r) (j : Fin r) (b : Bool) :
    Relation.ReflTransGen (link o) (.ref j b) (.ref j false) := by
  cases b
  · exact .refl
  · exact .single (link_symm (edge_link o (.refPair j) (by simp [kind])))

theorem reaches_representative (o : Ordering n r) (x : Node n r) :
    Relation.ReflTransGen (link o) x (representative (group x)) := by
  cases x with
  | zero => exact .refl
  | one => exact to_zero o
  | port i =>
    exact (to_zero o).head (link_symm (edge_link o (.portRange i) (by simp [kind])))
  | ref j b => exact to_ref o j b
  | relay c p t j =>
    exact (to_ref o j (!c j)).head (link_symm (edge_link o (.relayLink c p t j) (by simp [kind])))
  | shadow c p t =>
    exact (to_zero o).head (link_symm (edge_link o (.shadowRange c p t) (by simp [kind])))
  | down c t =>
    have parent := (to_zero o).head (link_symm (edge_link o (.shadowRange c true t) (by simp [kind])))
    exact parent.head (edge_link o (.down c t) (by simp [kind]))

private theorem reverse_path {o : Ordering n r} {x y : Node n r}
    (chain : Relation.ReflTransGen (link o) x y) :
    Relation.ReflTransGen (link o) y x := by
  induction chain with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (link_symm e)

theorem components (o : Ordering n r) (x y : Node n r) :
    Relation.ReflTransGen (link o) x y ↔ group x=group y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (link_group e)
  · intro h
    have past := reverse_path (reaches_representative o y)
    rw [← h] at past
    exact (reaches_representative o x).trans past

abbrev ReferenceIndex (r : ℕ) := Fin r × Bool
abbrev ChainIndex (n r : ℕ) := Code r × Bool × Fin n
abbrev RelayIndex (n r : ℕ) := Code r × Bool × Fin n × Fin r
abbrev ScanIndex (n r : ℕ) := Code r × Bool × Fin n × Fin (r+1)
abbrev OrderIndex (n r : ℕ) := Code r × Fin n

abbrev NodeIndex (n r : ℕ) :=
  Unit ⊕ (Unit ⊕ (Fin n ⊕ (ReferenceIndex r ⊕
    (RelayIndex n r ⊕ (ChainIndex n r ⊕ OrderIndex n r)))))

abbrev EdgeIndex (n r : ℕ) :=
  Unit ⊕ (Fin n ⊕ (Fin r ⊕ (ReferenceIndex r ⊕
    (RelayIndex n r ⊕ (RelayIndex n r ⊕ (ScanIndex n r ⊕
    (ChainIndex n r ⊕ (OrderIndex n r ⊕ OrderIndex n r))))))))

def encodeNode (n r : ℕ) : Node n r ≃ NodeIndex n r where
  toFun
    | .zero => .inl ()
    | .one => .inr (.inl ())
    | .port i => .inr (.inr (.inl i))
    | .ref j b => .inr (.inr (.inr (.inl (j,b))))
    | .relay c p t j => .inr (.inr (.inr (.inr (.inl (c,p,t,j)))))
    | .shadow c p t => .inr (.inr (.inr (.inr (.inr (.inl (c,p,t))))))
    | .down c t => .inr (.inr (.inr (.inr (.inr (.inr (c,t))))))
  invFun
    | .inl _ => .zero
    | .inr (.inl _) => .one
    | .inr (.inr (.inl i)) => .port i
    | .inr (.inr (.inr (.inl (j,b)))) => .ref j b
    | .inr (.inr (.inr (.inr (.inl (c,p,t,j))))) => .relay c p t j
    | .inr (.inr (.inr (.inr (.inr (.inl (c,p,t)))))) => .shadow c p t
    | .inr (.inr (.inr (.inr (.inr (.inr (c,t)))))) => .down c t
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (⟨⟩|⟨⟩|i|⟨j,b⟩|⟨c,p,t,j⟩|⟨c,p,t⟩|⟨c,t⟩) <;> rfl

def encodeEdge (n r : ℕ) : Edge n r ≃ EdgeIndex n r where
  toFun
    | .anchor => .inl ()
    | .portRange i => .inr (.inl i)
    | .refPair j => .inr (.inr (.inl j))
    | .refRange j b => .inr (.inr (.inr (.inl (j,b))))
    | .relayLink c p t j => .inr (.inr (.inr (.inr (.inl (c,p,t,j)))))
    | .relayRange c p t j => .inr (.inr (.inr (.inr (.inr (.inl (c,p,t,j))))))
    | .scan c p t k => .inr (.inr (.inr (.inr (.inr (.inr (.inl (c,p,t,k)))))))
    | .shadowRange c p t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c,p,t))))))))
    | .down c t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c,t)))))))))
    | .order c t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (c,t)))))))))
  invFun
    | .inl _ => .anchor
    | .inr (.inl i) => .portRange i
    | .inr (.inr (.inl j)) => .refPair j
    | .inr (.inr (.inr (.inl (j,b)))) => .refRange j b
    | .inr (.inr (.inr (.inr (.inl (c,p,t,j))))) => .relayLink c p t j
    | .inr (.inr (.inr (.inr (.inr (.inl (c,p,t,j)))))) => .relayRange c p t j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (c,p,t,k))))))) => .scan c p t k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c,p,t)))))))) => .shadowRange c p t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (c,t))))))))) => .down c t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (c,t))))))))) => .order c t
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (⟨⟩|i|j|⟨j,b⟩|⟨c,p,t,j⟩|⟨c,p,t,j⟩|⟨c,p,t,k⟩|⟨c,p,t⟩|⟨c,t⟩|⟨c,t⟩) <;> rfl

noncomputable instance nodeFintype (n r : ℕ) : Fintype (Node n r) :=
  Fintype.ofEquiv (NodeIndex n r) (encodeNode n r).symm

noncomputable instance edgeFintype (n r : ℕ) : Fintype (Edge n r) :=
  Fintype.ofEquiv (EdgeIndex n r) (encodeEdge n r).symm

noncomputable abbrev nodeCount (n r : ℕ) := Fintype.card (Node n r)
noncomputable abbrev edgeCount (n r : ℕ) := Fintype.card (Edge n r)

theorem node_card (n r : ℕ) :
    nodeCount n r = 2+n+2*r+2*(r*n*2^r)+3*(n*2^r) := by
  rw [nodeCount,Fintype.card_congr (encodeNode n r)]
  simp only [NodeIndex,ReferenceIndex,RelayIndex,ChainIndex,OrderIndex,Code,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  ring

theorem edge_card (n r : ℕ) :
    edgeCount n r = 1+n+3*r+4*(r*n*2^r)+2*((r+1)*n*2^r)+4*(n*2^r) := by
  rw [edgeCount,Fintype.card_congr (encodeEdge n r)]
  simp only [EdgeIndex,ReferenceIndex,RelayIndex,ScanIndex,ChainIndex,OrderIndex,Code,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  ring

theorem card_bounds (n r : ℕ) :
    nodeCount n r ≤ 16*(r+1)*(n+1)*(2^r+1) ∧
      edgeCount n r ≤ 16*(r+1)*(n+1)*(2^r+1) := by
  let B := (r+1)*(n+1)*(2^r+1)
  have mult {a b c : ℕ} (ha : a ≤ r+1) (hb : b ≤ n+1) (hc : c≤2^r+1) : a*b*c ≤ B :=
    Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have codePos : 1 ≤ 2^r+1 := Nat.succ_le_succ (Nat.zero_le _)
  have u : 1 ≤ B := by simpa using mult (a:=1) (b:=1) (c:=1) (by omega) (by omega) codePos
  have v : n ≤ B := by simpa using mult (b:=n) (a:=1) (c:=1) (by omega) (by omega) codePos
  have rr : r ≤ B := by simpa using mult (a:=r) (b:=1) (c:=1) (by omega) (by omega) codePos
  have a : r*n*2^r ≤ B := mult (by omega) (by omega) (by omega)
  have b : (r+1)*n*2^r ≤ B := mult (by omega) (by omega) (by omega)
  have c : n*2^r ≤ B := by simpa using mult (a:=1) (b:=n) (c:=2^r) (by omega) (by omega) (by omega)
  have budget : 16*(r+1)*(n+1)*(2^r+1)=16*B := by unfold B; ring
  rw [node_card,edge_card,budget]
  constructor <;> omega

noncomputable def indexNode {n r : ℕ} : Node n r ≃ Fin (nodeCount n r) := Fintype.equivFin _
noncomputable def indexEdge {n r : ℕ} : Edge n r ≃ Fin (edgeCount n r) := Fintype.equivFin _

noncomputable def indexedTail (o : Ordering n r) (e : Fin (edgeCount n r)) : Fin (nodeCount n r) :=
  indexNode (tail o (indexEdge.symm e))

noncomputable def indexedHead (o : Ordering n r) (e : Fin (edgeCount n r)) : Fin (nodeCount n r) :=
  indexNode (head o (indexEdge.symm e))

noncomputable def indexedKind (e : Fin (edgeCount n r)) : Fin 4 :=
  kind ((indexEdge (n:=n) (r:=r)).symm e)

theorem indexed_link (o : Ordering n r) (x y : Node n r) :
    Links (indexedTail o) (indexedHead o) (indexedKind (n:=n) (r:=r))
        (indexNode x) (indexNode y) ↔ link o x y := by
  constructor
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge.symm e,nonzero,?_⟩
    simpa only [indexedTail,indexedHead,indexNode.injective.eq_iff] using ends
  · rintro ⟨e,nonzero,ends⟩
    refine ⟨indexEdge e,?_,?_⟩
    · simpa only [indexedKind,Equiv.symm_apply_apply] using nonzero
    · simpa only [indexedTail,indexedHead,Equiv.symm_apply_apply,indexNode.injective.eq_iff] using ends

noncomputable def network (o : Ordering n r) : Network n r (nodeCount n r) (edgeCount n r) where
  source := indexNode .zero
  port := fun i => indexNode (.port i)
  tail := indexedTail o
  head := indexedHead o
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
    rw [← components o x y]
    constructor
    · intro h
      have transfer (a b : Fin (nodeCount n r))
          (e : Links (indexedTail o) (indexedHead o) indexedKind a b) :
          link o (indexNode.symm a) (indexNode.symm b) := by
        apply (indexed_link o _ _).mp
        simpa only [Equiv.apply_symm_apply] using e
      have h' := Relation.ReflTransGen.lift indexNode.symm transfer _ _ h
      simpa only [Function.onFun,Equiv.symm_apply_apply] using h'
    · intro h
      exact Relation.ReflTransGen.lift indexNode (fun a b h => (indexed_link o a b).mpr h) _ _ h

@[simp] theorem source_index (o : Ordering n r) : (network o).source = indexNode .zero := rfl

@[simp] theorem port_index (o : Ordering n r) (i : Fin n) :
    (network o).port i = indexNode (.port i) := rfl

@[simp] theorem tail_index (o : Ordering n r) (e : Edge n r) :
    (network o).tail (indexEdge e) = indexNode (tail o e) := by
  simp only [network,indexedTail,Equiv.symm_apply_apply]

@[simp] theorem head_index (o : Ordering n r) (e : Edge n r) :
    (network o).head (indexEdge e) = indexNode (head o e) := by
  simp only [network,indexedHead,Equiv.symm_apply_apply]

@[simp] theorem kind_index (o : Ordering n r) (e : Edge n r) :
    (network o).kind (indexEdge e) = kind e := by
  simp only [network,indexedKind,Equiv.symm_apply_apply]

@[simp] theorem group_index (o : Ordering n r) (x : Node n r) :
    (network o).group (indexNode x) = group x := by
  simp only [network,Equiv.symm_apply_apply]

@[simp] theorem diff_index (o : Ordering n r) (h : Fin (nodeCount n r) → ℤ) (e : Edge n r) :
    (network o).diff h (indexEdge e) = h (indexNode (head o e))-h (indexNode (tail o e)) := by
  simp only [Network.diff,head_index,tail_index]

end PEqualNP.Outside.L_lib_2893.Layout

namespace PEqualNP.Outside.L_lib_2893.Upper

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

open Layout

def mode {n r : ℕ} (h : Node n r→ℤ) : Code r :=
  fun j => decide (h (.ref j false) % 2=1)

theorem read_shadow {n r : ℕ} (o : Code r→Equiv.Perm (Fin n)) (h : Node n r→ℤ)
    (S : Finset (Fin n)) (zero : h .zero=0) (ports : ∀ i, h (.port i)=portValue S i)
    (walls : ∀ e : Edge n r, WallOK (kind e) (h (head (fun c => o c) e)-h (tail (fun c => o c) e)))
    (purpose : Bool) (t : Fin n) :
    h (.shadow (mode h) purpose t)=h (.port (o (mode h) t)) := by
  let c := mode h
  have anchor := walls .anchor
  change h .one-h .zero=1 at anchor
  have one : h .one=1 := by omega
  have evenPort : h (.port (o c t)) % 2=0 := by
    rw [ports]
    exact port_even S _
  have evenShadow : h (.shadow c purpose t) % 2=0 := by
    have near := walls (.shadowRange c purpose t)
    change (h (.shadow c purpose t)-h .one).natAbs=1 at near
    exact even_across_unit near (by rw [one]; decide)
  have evenRelay (j : Fin r) : h (.relay c purpose t j) % 2=0 := by
    have pair := walls (.refPair j)
    change (h (.ref j true)-h (.ref j false)).natAbs=1 at pair
    have odd : h (.ref j (!c j)) % 2=1 :=
      selected_reference_odd (fun bit => h (.ref j bit)) pair
    have near := walls (.relayLink c purpose t j)
    change (h (.relay c purpose t j)-h (.ref j (!c j))).natAbs=1 at near
    exact even_across_unit near odd
  refine (even_path _ _ _ evenPort evenShadow evenRelay ?_).symm
  intro k hk
  have scan := walls (.scan c purpose t ⟨k,Nat.lt_succ_of_le hk⟩)
  change Neighbor (h (stage (fun c => o c) c purpose t k))
    (h (stage (fun c => o c) c purpose t (k+1))) at scan
  simpa only [stage,stage_map] using scan

theorem read_order {n r : ℕ} (o : Code r→Equiv.Perm (Fin n)) (h : Node n r→ℤ)
    (S : Finset (Fin n)) (zero : h .zero=0) (ports : ∀ i, h (.port i)=portValue S i)
    (walls : ∀ e : Edge n r, WallOK (kind e) (h (head (fun c => o c) e)-h (tail (fun c => o c) e)))
    (t : Fin n) :
    portValue S (o (mode h) (Layout.next t)) ≤ portValue S (o (mode h) t) := by
  let c := mode h
  have down := walls (.down c t)
  change h (.shadow c true t)-h (.down c t)=1 at down
  have order := walls (.order c t)
  change (h (.port (o c (Layout.next t)))-h (.down c t)).natAbs≤1 at order
  have shadow : h (.shadow c true t)=h (.port (o c t)) :=
    read_shadow o h S zero ports walls true t
  change portValue S (o c (Layout.next t)) ≤ portValue S (o c t)
  rw [ports] at shadow order
  omega

end PEqualNP.Outside.L_lib_2893.Upper

namespace PEqualNP.Outside.L_lib_2893.Upper

open Layout

private def mismatch {r : ℕ} (mode code : Code r) (j : Fin r) : Bool := mode j != code j

private def reference {r : ℕ} (mode : Code r) (j : Fin r) (bit : Bool) : ℤ :=
  if mode j != bit then 1 else 0

private theorem reference_nonneg {r : ℕ} (mode : Code r) (j : Fin r) (bit : Bool) :
    0 ≤ reference mode j bit ∧ reference mode j bit ≤ 1 := by
  unfold reference
  split <;> omega

private noncomputable def shadowValue {n r : ℕ} (o : Code r → Equiv.Perm (Fin n))
    (mode : Code r) (S : Finset (Fin n)) (code : Code r) (purpose : Bool) (t : Fin n) : ℤ :=
  if code = mode then portValue S (o code t) else if purpose then 2 else 0

private theorem shadow_cases {n r : ℕ} (o : Code r → Equiv.Perm (Fin n))
    (mode : Code r) (S : Finset (Fin n)) (code : Code r) (purpose : Bool) (t : Fin n) :
    shadowValue o mode S code purpose t = 0 ∨ shadowValue o mode S code purpose t = 2 := by
  by_cases same : code = mode
  · simpa [shadowValue, same] using port_cases S (o code t)
  · cases purpose <;> simp [shadowValue, same]

private theorem shadow_nonneg {n r : ℕ} (o : Code r → Equiv.Perm (Fin n))
    (mode : Code r) (S : Finset (Fin n)) (code : Code r) (purpose : Bool) (t : Fin n) :
    0 ≤ shadowValue o mode S code purpose t ∧ shadowValue o mode S code purpose t ≤ 2 := by
  rcases shadow_cases o mode S code purpose t with h | h <;> simp [h]

private theorem relay_exists {n r : ℕ} (o : Code r → Equiv.Perm (Fin n))
    (mode : Code r) (S : Finset (Fin n)) (code : Code r) (purpose : Bool) (t : Fin n) :
    ∃ values : Fin r → ℤ, (∀ j, 0 ≤ values j ∧ values j ≤ 2 ∧
      values j % 2 = (if mismatch mode code j then 1 else 0)) ∧
      ∀ k ≤ r, Neighbor
        (atStage (portValue S (o code t)) (shadowValue o mode S code purpose t) values k)
        (atStage (portValue S (o code t)) (shadowValue o mode S code purpose t) values (k+1)) := by
  apply connect_path (mismatch mode code) _ _ (port_cases _ _) (shadow_cases _ _ _ _ _ _)
  by_cases same : code = mode
  · exact Or.inl (by simp [shadowValue, same])
  · right
    by_contra none
    apply same
    funext j
    have unequal : mismatch mode code j ≠ true := fun h ↦ none ⟨j, h⟩
    cases hmode : mode j <;> cases hcode : code j <;> simp_all [mismatch]

private theorem relay_unit (a b : Bool) (v : ℤ) (low : 0 ≤ v) (high : v ≤ 2)
    (parity : v % 2 = (if a != b then 1 else 0)) :
    (v - (if a != !b then 1 else 0)).natAbs = 1 := by
  cases a <;> cases b <;> simp at parity ⊢ <;> omega

private theorem map_stage {A B : Type} {r : ℕ} (h : A → B) (a b : A) (f : Fin r → A) (k : ℕ) :
    h (atStage a b f k) = atStage (h a) (h b) (fun j ↦ h (f j)) k := by
  by_cases zero : k = 0
  · simp [atStage, zero]
  · by_cases mid : k-1 < r <;> simp [atStage, zero, mid]

theorem reverse_height {n r : ℕ} (o : Code r → Equiv.Perm (Fin n)) (mode : Code r)
    (S : Finset (Fin n)) (steps : ∀ t, portValue S (o mode (Layout.next t)) ≤
      portValue S (o mode t)) :
    ∃ h : Node n r → ℤ, h .zero = 0 ∧ (∀ i, h (.port i) = portValue S i) ∧
      (∀ x, -(2 : ℤ) ≤ h x ∧ h x ≤ 2) ∧
      (∀ e : Edge n r, WallOK (kind e)
        (h (head (fun code ↦ o code) e) - h (tail (fun code ↦ o code) e))) ∧
      ∀ code t, h (.shadow code false t) = if code = mode then portValue S (o code t) else 0 := by
  classical
  let relays (code : Code r) (purpose : Bool) (t : Fin n) :=
    Classical.choose (relay_exists o mode S code purpose t)
  have relaySpec (code : Code r) (purpose : Bool) (t : Fin n) :=
    Classical.choose_spec (relay_exists o mode S code purpose t)
  have relay_range (code : Code r) (purpose : Bool) (t : Fin n) (j : Fin r) :
      0 ≤ relays code purpose t j ∧ relays code purpose t j ≤ 2 :=
    ⟨((relaySpec code purpose t).1 j).1, ((relaySpec code purpose t).1 j).2.1⟩
  let shadow := shadowValue o mode S
  let h : Node n r → ℤ := fun
    | .zero => 0
    | .one => 1
    | .port i => portValue S i
    | .ref j bit => reference mode j bit
    | .relay code purpose t j => relays code purpose t j
    | .shadow code purpose t => shadow code purpose t
    | .down code t => shadow code true t - 1
  have bounded (x : Node n r) : -(2 : ℤ) ≤ h x ∧ h x ≤ 2 := by
    cases x with
    | zero => change -(2 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2; omega
    | one => change -(2 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 2; omega
    | port i =>
      change -(2 : ℤ) ≤ portValue S i ∧ portValue S i ≤ 2
      have hp := port_range S i
      omega
    | ref j bit =>
      change -(2 : ℤ) ≤ reference mode j bit ∧ reference mode j bit ≤ 2
      have hb := reference_nonneg mode j bit
      omega
    | relay code purpose t j =>
      change -(2 : ℤ) ≤ relays code purpose t j ∧ relays code purpose t j ≤ 2
      have hb := relay_range code purpose t j
      omega
    | shadow code purpose t =>
      change -(2 : ℤ) ≤ shadow code purpose t ∧ shadow code purpose t ≤ 2
      have hb : 0 ≤ shadow code purpose t ∧ shadow code purpose t ≤ 2 := shadow_nonneg ..
      omega
    | down code t =>
      change -(2 : ℤ) ≤ shadow code true t - 1 ∧ shadow code true t - 1 ≤ 2
      have hb : 0 ≤ shadow code true t ∧ shadow code true t ≤ 2 := shadow_nonneg ..
      omega
  have stage_height (code : Code r) (purpose : Bool) (t : Fin n) (k : ℕ) :
      h (stage (fun code ↦ o code) code purpose t k) =
        atStage (portValue S (o code t)) (shadow code purpose t) (relays code purpose t) k := by
    unfold stage
    exact map_stage h (.port (o code t)) (.shadow code purpose t) (.relay code purpose t) k
  have order_height (code : Code r) (t : Fin n) :
      portValue S (o code (Layout.next t)) ≤ shadow code true t := by
    by_cases same : code = mode
    · subst code
      simpa [shadow, shadowValue] using steps t
    · simpa [shadow, shadowValue, same] using (port_range S (o code (Layout.next t))).2
  refine ⟨h, rfl, fun i ↦ rfl, bounded, ?_, ?_⟩
  · intro e
    cases e with
    | anchor =>
      change (1 : ℤ) - 0 = 1
      decide
    | portRange i =>
      change (portValue S i - 1).natAbs = 1
      rcases port_cases S i with eq | eq <;> rw [eq] <;> decide
    | refPair j =>
      change (reference mode j true - reference mode j false).natAbs = 1
      cases eq : mode j <;> simp [reference, eq]
    | refRange j bit =>
      change (reference mode j bit - 1).natAbs ≤ 1
      have hb := reference_nonneg mode j bit
      omega
    | relayLink code purpose t j =>
      change (relays code purpose t j - reference mode j (!code j)).natAbs = 1
      have hb : 0 ≤ relays code purpose t j ∧ relays code purpose t j ≤ 2 ∧
          relays code purpose t j % 2 = (if mismatch mode code j then 1 else 0) :=
        (relaySpec code purpose t).1 j
      exact relay_unit (mode j) (code j) _ hb.1 hb.2.1 hb.2.2
    | relayRange code purpose t j =>
      change (relays code purpose t j - 1).natAbs ≤ 1
      have hb := relay_range code purpose t j
      omega
    | scan code purpose t k =>
      change Neighbor (h (stage (fun code ↦ o code) code purpose t k.val))
        (h (stage (fun code ↦ o code) code purpose t (k.val+1)))
      rw [stage_height, stage_height]
      exact (relaySpec code purpose t).2 k.val (Nat.le_of_lt_succ k.isLt)
    | shadowRange code purpose t =>
      change (shadow code purpose t - 1).natAbs = 1
      have hc : shadow code purpose t = 0 ∨ shadow code purpose t = 2 := shadow_cases ..
      rcases hc with eq | eq <;> rw [eq] <;> decide
    | down code t =>
      change shadow code true t - (shadow code true t - 1) = 1
      omega
    | order code t =>
      change (portValue S (o code (Layout.next t)) - (shadow code true t - 1)).natAbs ≤ 1
      have h1 : 0 ≤ shadow code true t ∧ shadow code true t ≤ 2 := shadow_nonneg ..
      have h2 := port_range S (o code (Layout.next t))
      have small := order_height code t
      omega
  · intro code t
    change shadow code false t = _
    by_cases same : code = mode <;> simp [shadow, shadowValue, same]

end PEqualNP.Outside.L_lib_2893.Upper

namespace PEqualNP.Outside.L_lib_2893.Upper

open Layout

variable {n r : ℕ}

abbrev Orders (n r : ℕ) := Code r → Equiv.Perm (Fin n)

def allWalls (o : Orders n r) (h : Node n r→ℤ) : Prop :=
  ∀ e, WallOK (kind e) (h (head (fun c => o c) e)-h (tail (fun c => o c) e))

structure AbstractFit (o : Orders n r) (S : Finset (Fin n)) (h : Node n r→ℤ) : Prop where
  zero : h .zero=0
  ports : ∀ i, h (.port i)=portValue S i
  range : ∀ v, -(2:ℤ)≤h v ∧ h v≤2
  walls : allWalls o h

theorem one_height {o : Orders n r} {h : Node n r→ℤ} (zero : h .zero=0)
    (walls : allWalls o h) : h .one=1 := by
  have v := walls .anchor
  norm_num [kind,tail,head,WallOK,zero] at v
  exact v

def edgeToll (w : Fin n→Fin n→ℕ) (o : Orders n r) (e : Edge n r) (d : ℤ) : ℕ :=
  match e with
  | .shadowRange c false t => if d=1 then charge w (o c) (o c t) else 0
  | _ => 0

def edgePayment (w : Fin n→Fin n→ℕ) (o : Orders n r) (h : Node n r→ℤ) (e : Edge n r) : ℕ :=
  edgeToll w o e (h (head (fun c => o c) e)-h (tail (fun c => o c) e))

def payableSlot (c : Code r) : Fin n ↪ Edge n r :=
  ⟨fun i => .shadowRange c false i,fun _ _ h => by injection h⟩

theorem shadow_payment (w : Fin n→Fin n→ℕ) {o : Orders n r} {h : Node n r→ℤ}
    {c : Code r} {S : Finset (Fin n)} (one : h .one=1)
    (shadow : ∀ t, h (.shadow c false t)=portValue S (o c t)) (t : Fin n) :
    edgePayment w o h (payableSlot c t) =
      if o c t∈S then charge w (o c) (o c t) else 0 := by
  change edgePayment w o h (.shadowRange c false t) = _
  by_cases bits : o c t∈S <;> simp [edgePayment,edgeToll,tail,head,one,shadow,portValue,bits]

theorem lower_price (w : Fin n→Fin n→ℕ) {o : Orders n r} {h : Node n r→ℤ}
    {c : Code r} {S : Finset (Fin n)} (one : h .one=1)
    (closed : ∀ i j, (o c).symm j < (o c).symm i → i∈S → j∈S)
    (shadow : ∀ t, h (.shadow c false t)=portValue S (o c t)) :
    Target w S≤∑ e,edgePayment w o h e :=
  cost_at_least (edgePayment w o h) (payableSlot c) w (o c) S closed (shadow_payment w one shadow)

theorem exact_price (w : Fin n→Fin n→ℕ) {o : Orders n r} {h : Node n r→ℤ}
    {c : Code r} {S : Finset (Fin n)} (one : h .one=1)
    (closed : ∀ i j, (o c).symm j < (o c).symm i → i∈S → j∈S)
    (shadow : ∀ k t, h (.shadow k false t)=if k=c then portValue S (o k t) else 0) :
    (∑ e,edgePayment w o h e)=Target w S := by
  classical
  apply cost_exact (edgePayment w o h) (payableSlot c) w (o c) S closed
    (shadow_payment w one (fun t => by simp [shadow]))
  intro e off
  cases e with
  | shadowRange k purpose t =>
    cases purpose with
    | false =>
      have ne : k≠c := by
        intro eq
        subst k
        exact off t rfl
      simp [edgePayment,tail,head,edgeToll,shadow,ne,one]
    | true => rfl
  | _ => rfl

theorem abstract_prices (o : Orders n r)
    (covers : ∀ S : Finset (Fin n), ∃ c t, t≤n ∧ S=Chains.prefixSet (o c) t)
    (decode : ∀ (S : Finset (Fin n)) (h : Node n r→ℤ), AbstractFit o S h →
      ∃ c : Code r, (∀ t, h (.shadow c false t)=portValue S (o c t)) ∧
        ∀ t, portValue S (o c (next t)) ≤ portValue S (o c t))
    (build : ∀ (c : Code r) (S : Finset (Fin n)),
      (∀ t, portValue S (o c (next t)) ≤ portValue S (o c t)) →
      ∃ h : Node n r→ℤ, AbstractFit o S h ∧
        ∀ k t, h (.shadow k false t) = if k=c then portValue S (o k t) else 0)
    (w : Fin n→Fin n→ℕ) (S : Finset (Fin n)) (B : ℕ) : Target w S≤B ↔
      ∃ h : Node n r→ℤ, AbstractFit o S h ∧ (∑ e, edgePayment w o h e)≤B := by
  constructor
  · intro due
    obtain ⟨c,t,_,eq⟩ := covers S
    have member : ∀ i, i∈S ↔ ((o c).symm i).val<t := by
      intro i
      rw [eq]
      simp [Chains.prefixSet]
    have steps : ∀ i, portValue S (o c (next i)) ≤ portValue S (o c i) :=
      step_of_prefix (o c) S next (fun i => Fin.le_iff_val_le_val.mp (le_next i)) t member
    obtain ⟨h,fit,cost⟩ := build c S steps
    have closed := closed_of_next (o c) S next next_val_step steps
    have exactCost := exact_price w (one_height fit.zero fit.walls) closed cost
    exact ⟨h,fit,by rwa [exactCost]⟩
  · rintro ⟨h,fit,bound⟩
    obtain ⟨c,read,steps⟩ := decode S h fit
    have closed := closed_of_next (o c) S next next_val_step steps
    exact (lower_price w (one_height fit.zero fit.walls) closed read).trans bound

theorem indexed_fit (o : Orders n r) (S : Finset (Fin n)) (h : Fin (nodeCount n r)→ℤ) :
    (network (fun c => o c)).Fit S h ↔ AbstractFit o S (h ∘ indexNode) := by
  constructor
  · intro fit
    refine ⟨fit.anchor,fit.ports,fun v => fit.range (indexNode v),?_⟩
    intro e
    simpa only [kind_index,diff_index,Function.comp_def] using fit.walls (indexEdge e)
  · intro fit
    refine ⟨fit.zero,fit.ports,?_,?_⟩
    · intro i
      obtain ⟨v,rfl⟩ := indexNode.surjective i
      exact fit.range v
    · intro i
      obtain ⟨e,rfl⟩ := indexEdge.surjective i
      simpa only [kind_index,diff_index,Function.comp_def] using fit.walls e

noncomputable def indexedToll (w : Fin n→Fin n→ℕ) (o : Orders n r)
    (e : Fin (edgeCount n r)) : ℤ→ℕ := edgeToll w o (indexEdge.symm e)

theorem indexed_cost (w : Fin n→Fin n→ℕ) (o : Orders n r) (h : Fin (nodeCount n r)→ℤ) :
    (network (fun c => o c)).cost (indexedToll w o) h = ∑ e,edgePayment w o (h ∘ indexNode) e := by
  unfold Network.cost
  symm
  apply Fintype.sum_equiv indexEdge
  intro e
  simp only [indexedToll,Equiv.symm_apply_apply,edgePayment,Function.comp_def,diff_index]

theorem lifted_prices (o : Orders n r) (w : Fin n→Fin n→ℕ)
    (raw : ∀ S B, Target w S≤B ↔ ∃ h : Node n r→ℤ, AbstractFit o S h ∧ (∑ e, edgePayment w o h e)≤B) :
    (network (fun c => o c)).Prices w (indexedToll w o) := by
  intro S B
  rw [raw S B]
  constructor
  · rintro ⟨h,fit,due⟩
    let lift := h ∘ indexNode.symm
    have same : lift ∘ indexNode = h := by
      funext x
      simp [lift]
    refine ⟨lift,(indexed_fit o S lift).mpr (by rwa [same]),?_⟩
    rwa [indexed_cost,same]
  · rintro ⟨h,fit,due⟩
    exact ⟨h ∘ indexNode,(indexed_fit o S h).mp fit,by simpa only [indexed_cost] using due⟩

end PEqualNP.Outside.L_lib_2893.Upper

namespace PEqualNP.Outside.L_lib_2893.Upper

open Layout

theorem represents_upper {n r : ℕ} (enough : Nat.choose n (n/2)≤2^r) :
    Represents n r true := by
  obtain ⟨o,covers⟩ := Chains.chain_for_codes enough
  refine ⟨nodeCount n r,edgeCount n r,fun _ => card_bounds n r,network (fun c => o c),?_⟩
  intro w
  refine ⟨indexedToll w o,lifted_prices o w ?_⟩
  apply abstract_prices o covers
  · intro S h fit
    exact ⟨mode h,fun t => (read_shadow o h S fit.zero fit.ports fit.walls false t).trans (fit.ports _),
      read_order o h S fit.zero fit.ports fit.walls⟩
  · intro c S ordered
    obtain ⟨h,zero,ports,range,walls,shadows⟩ := reverse_height o c S ordered
    exact ⟨h,⟨zero,ports,range,walls⟩,shadows⟩

end PEqualNP.Outside.L_lib_2893.Upper

open PEqualNP.Outside.L_lib_2893 in
set_option maxHeartbeats 750000 in
theorem PEqualNP.Outside.L_lib_2893 : (∀ n r : Nat, let V := Fin n
  let represents := fun (bounded : Bool) =>
    ∃ N q : Nat, (bounded = true →
      N ≤ 16*(r+1)*(n+1)*(2^r+1) ∧ q ≤ 16*(r+1)*(n+1)*(2^r+1)) ∧
      ∃ (s : Fin N) (port : V → Fin N) (a b : Fin q → Fin N)
        (kind : Fin q → Fin 4) (group : Fin N → Fin (r+1)),
        Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
        (∀ i, group (port i) = 0) ∧
        let link := fun u v : Fin N =>
          ∃ e, kind e ≠ 0 ∧ ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
        (∀ u v, Relation.ReflTransGen link u v ↔ group u = group v) ∧
        ∀ w : V → V → Nat, ∃ toll : Fin q → Int → Nat,
          ∀ (S : Finset V) (B : Nat),
            (∑ i : V, ∑ j : V, if i < j ∧ i ∈ S ∧ j ∈ S then w i j else 0) ≤ B ↔
              ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
                h s = 0 ∧ (∀ i, h (port i) = (if i ∈ S then 2 else 0)) ∧
                (∀ v, f v 0 = 0 ∧ f v 12 = 0 ∧ (∀ t < 12, f v t ≠ f v (t+1)) ∧
                  (∑ t ∈ Finset.range 12, if ((f v t).val+1) % 3 = (f v (t+1)).val
                    then (1 : Int) else -1) = 6*h v) ∧
                (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧
                  let d := h (b e)-h (a e)
                  if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
                  else if kind e = 2 then d = 1 else d = 0) ∧
                (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ B
  (Nat.choose n (n / 2) ≤ 2^r → represents true) ∧
  (represents false → Nat.choose n (n / 2) ≤ 2^r)) := by
  intro n r V represents
  have normalize (bounded : Bool) : represents bounded ↔ Represents n r bounded := by
    unfold represents Represents
    constructor
    · rintro ⟨N,q,size,s,port,a,b,kind,group,injective,away,atSource,atPorts,connected,eval⟩
      let G : Network n r N q :=
        ⟨s,port,a,b,kind,group,injective,away,atSource,atPorts,connected⟩
      refine ⟨N,q,size,G,?_⟩
      intro w
      obtain ⟨toll,values⟩ := eval w
      exact ⟨toll,fun S B => (values S B).trans (G.draw_iff toll S B)⟩
    · rintro ⟨N,q,size,G,eval⟩
      refine ⟨N,q,size,G.source,G.port,G.tail,G.head,G.kind,G.group,
        G.inj,G.offSource,G.sourceGroup,G.portGroup,G.components,?_⟩
      intro w
      obtain ⟨toll,values⟩ := eval w
      exact ⟨toll,fun S B => (values S B).trans (G.draw_iff toll S B).symm⟩
  exact ⟨fun lower => (normalize true).mpr (Upper.represents_upper lower),
    fun host => represents_lower ((normalize false).mp host)⟩
