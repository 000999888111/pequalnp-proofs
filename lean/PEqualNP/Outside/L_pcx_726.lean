import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_726_aux

open PEqualNP.ProofComplexity PEqualNP.Search
namespace BoundedFamilies

abbrev V := Fin 5 × Fin 4
abbrev L := Literal V
abbrev C := Clause V
abbrev Val := V → Option Bool
def Holds (s : Val) (l : L) := s l.1 = some l.2
def Safe (s : Val) (c : C) : Prop :=
  (∃ l ∈ c, Holds s l) ∨
  ∃ a ∈ c, ∃ b ∈ c, a ≠ b ∧ s a.1 = none ∧ s b.1 = none
def Single (s : Val) (c : C) : Prop :=
  ∃ a ∈ c, s a.1 = none ∧ ∀ b ∈ c, b ≠ a → Holds s (negLit b)
def Ext (s t : Val) := ∀ v b, s v = some b → t v = some b
def BaseSafe (s : Val) := ∀ c ∈ PHP 5 4, Safe s c

theorem clash_holds {s : Val} {l : L} (a : Holds s l) (b : Holds s (negLit l)) : False := by
  simp only [Holds,negLit] at a b
  cases l.2 <;> simp_all

theorem unknown_of_neither {s : Val} {l : L} (a : ¬ Holds s l) (b : ¬ Holds s (negLit l)) :
    s l.1 = none := by
  simp only [Holds,negLit] at a b
  cases e : s l.1 with
  | none => rfl
  | some v => cases v <;> cases l.2 <;> simp_all

theorem safe_forces {s : Val} {G : Set C} {A : Set L}
    (gs : ∀ c ∈ G, Safe s c) (hs : ∀ l ∈ A, Holds s l) {l : L} (h : UPForces G A l) : Holds s l := by
  induction h with
  | hyp a => exact hs _ a
  | @unit d l hd hl others ih =>
    rcases gs d hd with ⟨v,hv,yes⟩ | ⟨a,ha,b,hb,ne,ua,ub⟩
    · by_cases eq : v = l
      · exact eq ▸ yes
      · exact (clash_holds yes (ih v hv eq)).elim
    · by_cases eq : a = l
      · have hit := ih b hb (by simpa [← eq] using Ne.symm ne)
        simp [Holds,negLit,ub] at hit
      · have hit := ih a ha eq
        simp [Holds,negLit,ua] at hit

theorem rup_not_dead {s : Val} {G : Set C} (gs : ∀ c ∈ G, Safe s c) {c : C} (r : IsRUP G c) :
    ¬ (∀ l ∈ c, Holds s (negLit l)) := by
  intro dead
  obtain ⟨d,hd,forces⟩ := r
  have prem : ∀ l ∈ negLit '' (↑c : Set L), Holds s l := by
    rintro l ⟨v,hv,rfl⟩
    exact dead v hv
  rcases gs d hd with ⟨v,hv,yes⟩ | ⟨v,hv,_,_,_,uv,_⟩
  · exact clash_holds yes (safe_forces gs prem (forces v hv))
  · have hit := safe_forces gs prem (forces v hv)
    simp [Holds,negLit,uv] at hit

abbrev Xt := V → Bool
def Ag (A : Set Xt) (s : Val) := ∀ l : L, Holds s l ↔ ∀ x∈A,x l.1=l.2
def Sat (x : Xt) (c : C) := ∃ l∈c, x l.1=l.2

theorem consensus {A : Set Xt} (ne : A.Nonempty) : ∃ s, Ag A s := by
  classical
  let s : Val := fun v => if ∀ x∈A, x v=true then some true else
    if ∀ x∈A, x v=false then some false else none
  refine ⟨s,?_⟩
  rintro ⟨v,b⟩
  have dis : (∀ x∈A, x v=true) → ¬(∀ x∈A, x v=false) := by
    obtain ⟨w,hw⟩ := ne
    intro t f
    have h := (t w hw).symm.trans (f w hw)
    cases h
  change (if ∀ x∈A,x v=true then some true else if ∀ x∈A,x v=false then some false else none) = some b ↔ ∀ x∈A,x v=b
  by_cases t : ∀ x∈A,x v=true
  · rw [if_pos t]
    have f := dis t
    cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption
  · rw [if_neg t]
    by_cases f : ∀ x∈A,x v=false
    · rw [if_pos f]
      cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption
    · rw [if_neg f]
      cases b <;> simp [t,f] <;> first | exact t | exact f <;> assumption

theorem commonSafe {A : Set Xt} (ne : A.Nonempty) {s : Val} (ag : Ag A s)
    {c : C} (allSat : ∀ x∈A, Sat x c) : Safe s c := by
  classical
  by_cases yes : ∃ l∈c, Holds s l
  · exact Or.inl yes
  obtain ⟨x,hx⟩ := ne
  obtain ⟨l,hl,matchX⟩ := allSat x hx
  have misses : ¬ ∀ y∈A, y l.1=l.2 := fun h => yes ⟨l,hl,(ag l).2 h⟩
  push_neg at misses
  obtain ⟨y,hy,notY⟩ := misses
  obtain ⟨m,hm,matchY⟩ := allSat y hy
  have free (k : L) (hk : k∈c) (z : Xt) (hz : z∈A) (v : z k.1=k.2) : s k.1=none := by
    apply unknown_of_neither (fun h => yes ⟨k,hk,h⟩)
    intro bad
    have e := (ag (negLit k)).1 bad z hz
    change z k.1 = !k.2 at e
    rw [v] at e
    cases b : k.2 <;> simp [b] at e
  refine Or.inr ⟨l,hl,m,hm,?_,free l hl x hx matchX,free m hm y hy matchY⟩
  rintro rfl
  exact notY matchY

theorem commonDead {A : Set Xt} {s : Val} (ag : Ag A s) {c : C}
    (miss : ∀ x∈A, ¬Sat x c) : ∀ l∈c, Holds s (negLit l) := by
  intro l hl
  apply (ag (negLit l)).2
  intro x hx
  have ne : x l.1 ≠ l.2 := fun e => miss x hx ⟨l,hl,e⟩
  change x l.1 = !l.2
  cases a : x l.1 <;> cases b : l.2 <;> simp_all

theorem violatedRaw {G : Set C} {prior : List C} {c : C}
    (step : IsRUP (G ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty) {s : Val} (ag : Ag A s)
    (survive : ∀ d∈prior, ∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ d∈G, ¬Safe s d := by
  classical
  by_contra! good
  apply rup_not_dead (s:=s) (G:=G ∪ {q | q∈prior}) ?_ step (commonDead ag miss)
  rintro d (raw|old)
  · exact good d raw
  · exact commonSafe ne ag (survive d old)

theorem commonCollision {A : Set Xt} {s : Val} (ag : Ag A s) (p q : Fin 5) (h : Fin 4)
    (neq : p ≠ q) (bad : ¬Safe s {((p,h),false),((q,h),false)}) :
    ((∀ x∈A, x (p,h)=true) ∧ ∃ x∈A, x (q,h)=true) ∨
    ((∀ x∈A, x (q,h)=true) ∧ ∃ x∈A, x (p,h)=true) := by
  classical
  have hp : ¬ Holds s ((p,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have hq : ¬ Holds s ((q,h),false) := fun a => bad (Or.inl ⟨_,by simp,a⟩)
  have sometimes (r : Fin 5) (hn : ¬ Holds s ((r,h),false)) : ∃ x∈A,x (r,h)=true := by
    by_contra! no
    apply hn
    apply (ag _).2
    intro x hx
    have u := no x hx
    cases b : x (r,h) <;> simp_all
  by_cases t : Holds s ((p,h),true)
  · exact Or.inl ⟨(ag _).1 t,sometimes q hq⟩
  by_cases u : Holds s ((q,h),true)
  · exact Or.inr ⟨(ag _).1 u,sometimes p hp⟩
  have fp := unknown_of_neither (l:=((p,h),false)) hp t
  have fq := unknown_of_neither (l:=((q,h),false)) hq u
  exact (bad (Or.inr ⟨_,by simp,_,by simp,by simp [neq],fp,fq⟩)).elim

theorem paidPivot {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (ne : A.Nonempty)
    (rows : ∀ x∈A,∀ p : Fin 5, ∃ h : Fin 4, x (p,h)=true)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ p q : Fin 5, p ≠ q ∧ ∃ h : Fin 4,
      (∀ x∈A,x (p,h)=true) ∧ ∃ x∈A,x (q,h)=true := by
  obtain ⟨s,ag⟩ := consensus ne
  obtain ⟨d,raw,bad⟩ := violatedRaw step ne ag survive miss
  rcases raw with ⟨p,rfl⟩|⟨p,q,h,neq,rfl⟩
  · exfalso
    apply bad
    apply commonSafe ne ag
    intro x hx
    obtain ⟨h,e⟩ := rows x hx p
    exact ⟨((p,h),true),Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩,e⟩
  · rcases commonCollision ag p q h neq bad with a|b
    · exact ⟨p,q,neq,h,a⟩
    · exact ⟨q,p,Ne.symm neq,h,b⟩
def Twin (x : Xt) (p : Fin 5) (h : Fin 4) : Prop :=
  ∃ q : Fin 5, q≠p ∧ x (q,h)=true
def Captured : List V → Xt → Prop
  | [],_ => False
  | (p,h)::rest,x => x (p,h)=true ∧ (Twin x p h ∨ Captured rest x)
def Chart : Finset (Fin 5) → Finset (Fin 4) → List V → Prop
  | _,_,[] => True
  | P,H,(p,h)::rest => p∈P ∧ h∈H ∧ Chart (P.erase p) (H.erase h) rest

theorem paidChartAux {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    (fuel : Nat) (P : Finset (Fin 5)) (H : Finset (Fin 4)) (A : Set Xt)
    (room : H.card≤fuel)
    (rows : ∀ x∈A,∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c)
    (openPorts : ∀ x∈A, ∀ p h, x (p,h)=true → Twin x p h → p∈P ∧ h∈H) :
    ∃ ch, Chart P H ch ∧ ∀ x∈A,Captured ch x := by
  classical
  induction fuel generalizing P H A with
  | zero =>
    by_cases ne : A.Nonempty
    · obtain ⟨p,q,pq,h,atP,x,hx,atQ⟩ := paidPivot step ne rows survive miss
      have ports := openPorts x hx p h (atP x hx) ⟨q,Ne.symm pq,atQ⟩
      have enough := Finset.card_pos.mpr ⟨h,ports.2⟩
      omega
    · exact ⟨[],trivial,fun x hx => False.elim (ne ⟨x,hx⟩)⟩
  | succ fuel ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨p,q,pq,h,atP,x,hx,atQ⟩ := paidPivot step ne rows survive miss
      have ports := openPorts x hx p h (atP x hx) ⟨q,Ne.symm pq,atQ⟩
      let B : Set Xt := {y | y∈A ∧ ¬Twin y p h}
      have used (y : Xt) (hy : y∈B) (a : Fin 5) (b : Fin 4)
          (hit : y (a,b)=true) (collision : Twin y a b) : b≠h := by
        rintro rfl
        obtain ⟨r,ra,yr⟩ := collision
        by_cases eq : a=p
        · exact hy.2 ⟨r,fun rp => ra (rp.trans eq.symm),yr⟩
        · exact hy.2 ⟨a,eq,hit⟩
      have newPorts (y : Xt) (hy : y∈B) (a : Fin 5) (b : Fin 4)
          (hit : y (a,b)=true) (collision : Twin y a b) :
          a∈P.erase p ∧ b∈H.erase h := by
        obtain ⟨ap,bh⟩ := openPorts y hy.1 a b hit collision
        have diff := used y hy a b hit collision
        have aDiff : a≠p := by
          intro ea
          have hitP : y (p,b)=true := ea ▸ hit
          exact diff (unique y hy.1 p b h hitP (atP y hy.1))
        exact ⟨Finset.mem_erase.mpr ⟨aDiff,ap⟩,Finset.mem_erase.mpr ⟨diff,bh⟩⟩
      have erased := Finset.card_erase_of_mem ports.2
      obtain ⟨tail,ok,bound⟩ := ih (P.erase p) (H.erase h) B (by omega)
        (fun y hy => rows y hy.1) (fun y hy => unique y hy.1)
        (fun d hd y hy => survive d hd y hy.1) (fun y hy => miss y hy.1) newPorts
      refine ⟨(p,h)::tail,⟨ports.1,ports.2,ok⟩,?_⟩
      intro y hy
      refine ⟨atP y hy,?_⟩
      by_cases cross : Twin y p h
      · exact Or.inl cross
      · exact Or.inr (bound y ⟨hy,cross⟩)
    · exact ⟨[],trivial,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

theorem paidChart {prior : List C} {c : C} (step : IsRUP (PHP 5 4 ∪ {q | q∈prior}) c)
    {A : Set Xt} (rows : ∀ x∈A,∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true)
    (unique : ∀ x∈A,∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k)
    (survive : ∀ d∈prior,∀ x∈A, Sat x d) (miss : ∀ x∈A, ¬Sat x c) :
    ∃ ch, Chart Finset.univ Finset.univ ch ∧ ∀ x∈A,Captured ch x :=
  paidChartAux step 4 _ _ A (by decide) rows unique survive miss (by simp)

def OneHot (x : Xt) : Prop :=
  (∀ p : Fin 5,∃ h : Fin 4,x (p,h)=true) ∧
  ∀ p : Fin 5,∀ h k : Fin 4,x (p,h)=true → x (p,k)=true → h=k

theorem chargedCharts {cs : List C} (run : IsRUPRun (PHP 5 4) cs) :
    ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → (∃ c∈cs,¬Sat x c) → ∃ ch∈bank,Captured ch x := by
  classical
  induction run with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @learn xs c older pay ih =>
    obtain ⟨bank,cost,legal,cover⟩ := ih
    let A : Set Xt := {x | OneHot x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,ok,owns⟩ := paidChart (A:=A) pay (fun x m => m.1.1)
      (fun x m => m.1.2) (fun d hd x m => m.2.1 d hd) (fun x m => m.2.2)
    refine ⟨ch::bank,by simp [cost],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|q
      · exact ok
      · exact legal _ q
    · intro x hot loss
      by_cases earlier : ∃ d∈xs, ¬Sat x d
      · obtain ⟨u,hu,caught⟩ := cover x hot earlier
        exact ⟨u,List.mem_cons_of_mem _ hu,caught⟩
      · have keep : ∀ d∈xs,Sat x d := by
          intro d hd
          by_contra bad
          exact earlier ⟨d,hd,bad⟩
        obtain ⟨d,mem,bad⟩ := loss
        rcases List.mem_cons.mp mem with rfl|h
        · exact ⟨ch,List.mem_cons_self,owns x ⟨hot,keep,bad⟩⟩
        · exact (bad (keep d h)).elim

theorem physicalCharts {cs : List C} (run : IsRUPRun (PHP 5 4) cs)
    (ending : (∅:C)∈cs) : ∃ bank : List (List V), bank.length=cs.length ∧
      (∀ ch∈bank,Chart Finset.univ Finset.univ ch) ∧
      ∀ x,OneHot x → ∃ ch∈bank,Captured ch x := by
  obtain ⟨bank,cost,legal,cov⟩ := chargedCharts run
  exact ⟨bank,cost,legal,fun x hot => cov x hot ⟨∅,ending,by simp [Sat]⟩⟩
def ShortAccount (cs : List C) : Prop := cs=[] ∨
  ∃ (first : C) (initial : List V) (later : List (List V)),
    Chart Finset.univ Finset.univ initial ∧
    (∀ x,OneHot x → ¬Sat x first → Captured initial x) ∧
    (∀ ch∈later,Chart Finset.univ Finset.univ ch) ∧
    later.length+1=cs.length ∧
    ∀ x, OneHot x → (∃ c∈cs,¬Sat x c) → ¬Sat x first ∨ ∃ ch∈later,Captured ch x

theorem firstAccount {cs : List C} (run : IsRUPRun (PHP 5 4) cs) : ShortAccount cs := by
  classical
  induction run with
  | nil => exact Or.inl rfl
  | @learn xs c old pay ih =>
    let A : Set Xt := {x | OneHot x ∧ (∀ d∈xs,Sat x d) ∧ ¬Sat x c}
    obtain ⟨ch,g,own⟩ := paidChart (A:=A) pay (fun x h => h.1.1)
      (fun x h => h.1.2) (fun d m x h => h.2.1 d m) (fun x h => h.2.2)
    right
    rcases ih with z|⟨f,first,rest,ok,missing,good,sz,cov⟩
    · subst xs
      refine ⟨c,ch,[],g,fun x h m => own x ⟨h,by simp,m⟩,by simp,by simp,?_⟩
      intro x _ loss
      obtain ⟨d,hd,bad⟩ := loss
      simpa using (show ¬Sat x c from (List.mem_singleton.mp hd) ▸ bad)
    · refine ⟨f,first,ch::rest,ok,missing,?_,by simpa using congrArg Nat.succ sz,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|ur
        · exact g
        · exact good _ ur
      · intro x hot loss
        by_cases older : ∃ d∈xs,¬Sat x d
        · rcases cov x hot older with h|⟨j,hj,v⟩
          · exact Or.inl h
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,v⟩
        · obtain ⟨d,hd,bd⟩ := loss
          rcases List.mem_cons.mp hd with rfl|hx
          · refine Or.inr ⟨ch,List.mem_cons_self,own x ⟨hot,?_,bd⟩⟩
            intro u hu
            exact Classical.byContradiction (fun bad => older ⟨u,hu,bad⟩)
          · exact False.elim (older ⟨d,hx,bd⟩)

end BoundedFamilies

namespace CountNine
open PEqualNP.ProofComplexity
variable {X V CH : Type} [DecidableEq X]
open Classical
open scoped Classical
def Sat (x : V → Bool) (c : Clause V) := ∃ l∈c, x l.1=l.2

theorem firstPrice (value : X → V → Bool) (U S : Finset X) (c : Clause V)
    (inside : ∀ i∈U, ¬Sat (value i) c → i∈S) (w : X) (uw : w∈U) (sw : w∉S)
    (price : ∀ j : V,(S.filter (fun i => value i j ≠ value w j)).card ≤ 25) :
    (U.filter (fun i => ¬Sat (value i) c)).card ≤ 25 := by
  classical
  have ok : Sat (value w) c := Classical.byContradiction (fun h => sw (inside w uw h))
  obtain ⟨l,hl,hv⟩ := ok
  apply le_trans (Finset.card_le_card (t:=S.filter (fun i => value i l.1 ≠ value w l.1)) ?_) (price l.1)
  intro i hi
  obtain ⟨ui,hc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨inside _ ui hc,fun e => hc ⟨l,hl,e.trans hv⟩⟩

def unions (f : CH → Finset X) : List CH → Finset X
  | [] => ∅
  | c::cs => f c ∪ unions f cs

theorem partOf (f : CH → Finset X) {c : CH} {cs : List CH} (mem : c∈cs) :
    f c ⊆ unions f cs := by
  induction cs with
  | nil => simp at mem
  | cons d ds ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih m) Finset.subset_union_right

theorem totalSmall (f : CH → Finset X) (k : Nat) (cs : List CH)
    (small : ∀ c∈cs,(f c).card≤k) : (unions f cs).card≤k*cs.length := by
  induction cs with
  | nil => simp [unions]
  | cons c cs ih =>
    have first := small c List.mem_cons_self
    have later := ih (fun v hv => small v (List.mem_cons_of_mem _ hv))
    have bound := Finset.card_union_le (f c) (unions f cs)
    simp only [unions,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem heads (imm : CH → Finset X) (col : CH → Fin 4) (cs : List CH)
    (per : ∀ c∈cs,(imm c).card ≤ 24)
    (overlap : ∀ c∈cs,∀ d∈cs,col c=col d → 6 ≤ (imm c ∩ imm d).card) :
    (unions imm cs).card ≤ 18*cs.length + 6*((cs.map col).toFinset.card) := by
  classical
  induction cs with
  | nil => simp [unions]
  | cons c cs ih =>
    have later := ih (fun d h => per d (List.mem_cons_of_mem _ h))
      (fun d h e k => overlap d (List.mem_cons_of_mem _ h) e (List.mem_cons_of_mem _ k))
    have ub := per c List.mem_cons_self
    have add := Finset.card_union_add_card_inter (imm c) (unions imm cs)
    simp only [unions,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.toFinset_cons]
    by_cases covered : col c ∈ (cs.map col).toFinset
    · rw [Finset.insert_eq_of_mem covered]
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp covered)
      have six := overlap c List.mem_cons_self d (List.mem_cons_of_mem _ hd) eq.symm
      have sub : imm c ∩ imm d ⊆ imm c ∩ unions imm cs := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨a,partOf imm hd b⟩
      have lt := Finset.card_le_card sub
      omega
    · rw [Finset.card_insert_of_notMem covered]
      omega

theorem enough (U A : Finset X) (cs : List CH) (imm extra : CH → Finset X) (col : CH → Fin 4)
    (cov : U ⊆ A ∪ (unions imm cs ∪ unions extra cs))
    (total : U.card=240) (first : A.card≤25)
    (small : ∀ c∈cs,(extra c).card≤9) (per : ∀ c∈cs,(imm c).card≤24)
    (overlap : ∀ c∈cs,∀ d∈cs,col c=col d → 6≤(imm c∩imm d).card) :
    8 ≤ cs.length := by
  have b := Finset.card_le_card cov
  have l := Finset.card_union_le A (unions imm cs ∪ unions extra cs)
  have r := Finset.card_union_le (unions imm cs) (unions extra cs)
  have e := totalSmall extra 9 cs small
  have h := heads imm col cs per overlap
  have cc : (cs.map col).toFinset.card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (cs.map col).toFinset
  omega
end CountNine
namespace NineBoard
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 4).all fun h => (List.finRange 5).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 5).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3)]
def outside : X := ![0,1,3,3,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem total : U.card=240 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem immediate : (imm (0,0)).card=24 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem collision : (imm (0,0) ∩ imm (1,0)).card=6 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem beyond : (S canonical \ imm (0,0)).card=9 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem witness : outside∈U ∧ outside∉S canonical := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def price (v : V) := ((S canonical).filter (fun x => bit x v ≠ bit outside v)).card
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price0_0 : price (0,0) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price0_1 : price (0,1) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price0_2 : price (0,2) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price0_3 : price (0,3) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price1_0 : price (1,0) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price1_1 : price (1,1) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price1_2 : price (1,2) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price1_3 : price (1,3) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price2_0 : price (2,0) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price2_1 : price (2,1) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price2_2 : price (2,2) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price2_3 : price (2,3) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price3_0 : price (3,0) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price3_1 : price (3,1) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price3_2 : price (3,2) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price3_3 : price (3,3) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price4_0 : price (4,0) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price4_1 : price (4,1) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price4_2 : price (4,2) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem price4_3 : price (4,3) ≤ 25 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem bound (v : V) : price v ≤ 25 := by
  obtain ⟨p,h⟩ := v
  fin_cases p <;> fin_cases h
  · exact price0_0
  · exact price0_1
  · exact price0_2
  · exact price0_3
  · exact price1_0
  · exact price1_1
  · exact price1_2
  · exact price1_3
  · exact price2_0
  · exact price2_1
  · exact price2_2
  · exact price2_3
  · exact price3_0
  · exact price3_1
  · exact price3_2
  · exact price3_3
  · exact price4_0
  · exact price4_1
  · exact price4_2
  · exact price4_3
end NineBoard
namespace NineAssembly
open PEqualNP.ProofComplexity
open NineBoard
open Classical
open scoped Classical

theorem hot (x : X) : BoundedFamilies.OneHot (bit x) := by
  constructor
  · intro p
    exact ⟨x p,by simp [bit]⟩
  · intro p h k e f
    unfold bit at e f
    exact (of_decide_eq_true e).symm.trans (of_decide_eq_true f)

theorem readChart (ch : List V) (x : X) :
    BoundedFamilies.Captured ch (bit x) ↔ caught ch x=true := by
  induction ch with
  | nil => simp [BoundedFamilies.Captured,caught]
  | cons v vs ih =>
    obtain ⟨p,h⟩ := v
    simp [BoundedFamilies.Captured,BoundedFamilies.Twin,caught,twin,ih]

def label (ch : List V) : V := ch.head?.getD (0,0)
def legal (ch : List V) := BoundedFamilies.Chart Finset.univ Finset.univ ch
theorem assembled {cs : List (Clause V)} (run : IsRUPRun (PHP 5 4) cs) (last : ∅∈cs)
    (total : U.card=240)
    (outside : ∀ ch, legal ch → ∃ w∈U, w∉S ch ∧
      ∀ j : V,((S ch).filter (fun x => bit x j ≠ bit w j)).card ≤ 25)
    (later : ∀ ch,legal ch → (S ch \ imm (label ch)).card≤9)
    (single : ∀ v, (imm v).card≤24)
    (overlap : ∀ v w : V,v.2=w.2 → 6≤(imm v ∩ imm w).card) : 9≤cs.length := by
  classical
  rcases BoundedFamilies.firstAccount run with eq|⟨c,ch,rest,g,m,gr,len,cov⟩
  · simp [eq] at last
  obtain ⟨w,wu,wo,prices⟩ := outside ch g
  let A := U.filter fun x => ¬CountNine.Sat (bit x) c
  have price : A.card≤25 := CountNine.firstPrice bit U (S ch) c (by
    intro x xu miss
    exact Finset.mem_filter.mpr ⟨xu,(readChart ch x).mp (m (bit x) (hot x) miss)⟩) w wu wo prices
  have paid := CountNine.enough U A rest (fun q => imm (label q))
    (fun q => S q \ imm (label q)) (fun q => (label q).2) (by
      intro x hx
      rcases cov (bit x) (hot x) ⟨∅,last,by simp [BoundedFamilies.Sat]⟩ with f|⟨q,hq,hit⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,f⟩)
      · apply Finset.mem_union_right
        by_cases inside : x∈imm (label q)
        · apply Finset.mem_union_left
          exact CountNine.partOf (fun q => imm (label q)) hq inside
        · apply Finset.mem_union_right
          apply CountNine.partOf (fun q => S q \ imm (label q)) hq
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hx,(readChart q x).mp hit⟩,inside⟩)
    total price (fun q h => later q (gr q h)) (fun q _ => single (label q))
    (fun q _ t _ eq => overlap _ _ eq)
  omega
end NineAssembly
namespace ChartSymmetry

theorem extendPerm {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup)
    (hb : b.Nodup) (hl : a.length = b.length) :
    ∃ e : Equiv.Perm α, a.map (fun v => e v) = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨Equiv.refl α,rfl⟩
    | cons _ _ => simp at hl
  | cons v vs ih =>
    cases b with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨av,vsok⟩ := List.nodup_cons.mp ha
      obtain ⟨bw,wsok⟩ := List.nodup_cons.mp hb
      obtain ⟨e,tail⟩ := ih ws vsok wsok (by simpa using hl)
      refine ⟨e.trans (Equiv.swap (e v) w),?_⟩
      simp only [List.map_cons, Equiv.trans_apply, Equiv.swap_apply_left, List.cons.injEq,true_and]
      rw [←tail]
      apply List.map_congr_left
      intro t ht
      apply Equiv.swap_apply_of_ne_of_ne
      · intro bad
        exact av (e.injective bad ▸ ht)
      · intro bad
        exact bw (tail ▸ List.mem_map.mpr ⟨t,ht,bad⟩)

abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def cell (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) : V := (r v.1,c v.2)
def board (r : Equiv.Perm P) (c : Equiv.Perm H) : Equiv.Perm X where
  toFun x := fun p => c (x (r.symm p))
  invFun x := fun p => c.symm (x (r p))
  left_inv x := by funext p; simp
  right_inv x := by funext p; simp
def valid (x : X) := Function.Surjective x
def flag (x : X) (v : V) := x v.1=v.2
def doubled (x : X) (v : V) := ∃ q : P, q≠v.1 ∧ x q=v.2
def selected : List V → X → Prop
  | [],_ => False
  | v::vs,x => flag x v ∧ (doubled x v ∨ selected vs x)

theorem flag_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) (v : V) :
    flag (board r c x) (cell r c v) ↔ flag x v := by simp [flag,board,cell]

theorem double_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) (v : V) :
    doubled (board r c x) (cell r c v) ↔ doubled x v := by
  constructor
  · rintro ⟨q,ne,eq⟩
    refine ⟨r.symm q,?_,?_⟩
    · intro h
      exact ne (by simpa [cell] using congrArg r h)
    · exact c.injective eq
  · rintro ⟨q,ne,eq⟩
    exact ⟨r q,fun h => ne (r.injective h),by simp [board,cell,eq]⟩

theorem selected_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (xs : List V) (x : X) :
    selected (xs.map (cell r c)) (board r c x) ↔ selected xs x := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,selected,flag_transport,double_transport,ih]

theorem valid_transport (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) :
    valid (board r c x) ↔ valid x := by
  constructor
  · intro h j
    obtain ⟨p,hp⟩ := h (c j)
    exact ⟨r.symm p,c.injective hp⟩
  · intro h j
    obtain ⟨p,hp⟩ := h (c.symm j)
    exact ⟨r p,by simp [board,hp]⟩
end ChartSymmetry
namespace NineNormalize
open NineBoard
open ChartSymmetry (cell board)

theorem paths {A : Finset P} {B : Finset H} {ch : List V}
    (ok : BoundedFamilies.Chart A B ch) :
    (ch.map Prod.fst).Nodup ∧ (ch.map Prod.snd).Nodup ∧
    (∀ v∈ch, v.1∈A ∧ v.2∈B) ∧ ch.length ≤ B.card := by
  induction ch generalizing A B with
  | nil => simp
  | cons v vs ih =>
    rcases v with ⟨p,h⟩
    obtain ⟨pp,hh,rest⟩ := ok
    obtain ⟨r,c,avail,len⟩ := ih rest
    have noP : p ∉ vs.map Prod.fst := by
      rintro m
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
      exact (Finset.mem_erase.mp (avail v hv).1).1 eq
    have noH : h ∉ vs.map Prod.snd := by
      rintro m
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
      exact (Finset.mem_erase.mp (avail v hv).2).1 eq
    refine ⟨List.nodup_cons.mpr ⟨noP,r⟩,List.nodup_cons.mpr ⟨noH,c⟩,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with eq|tail
      · subst v; exact ⟨pp,hh⟩
      · exact ⟨(Finset.mem_erase.mp (avail v tail).1).2,(Finset.mem_erase.mp (avail v tail).2).2⟩
    · have drop := Finset.card_erase_add_one hh
      simpa only [List.length_cons] using (show vs.length + 1 ≤ B.card by omega)

theorem joinMaps {a b : List V}
    (r : a.map Prod.fst = b.map Prod.fst) (c : a.map Prod.snd = b.map Prod.snd) :
    a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons v vs ih =>
    cases b with
    | nil => simp at r
    | cons w ws =>
      obtain ⟨rh,rt⟩ := List.cons.inj r
      obtain ⟨ch,ct⟩ := List.cons.inj c
      exact congrArg₂ List.cons (Prod.ext rh ch) (ih rt ct)

theorem prefixProps (k : Nat) (hk : k≤4) :
    ((canonical.take k).map Prod.fst).Nodup ∧ ((canonical.take k).map Prod.snd).Nodup ∧
    (canonical.take k).length = k := by
  interval_cases k <;> decide

theorem normalize (ch : List V) (ok : BoundedFamilies.Chart Finset.univ Finset.univ ch) :
    ∃ (r : Equiv.Perm P) (c : Equiv.Perm H), ch.map (cell r c) = canonical.take ch.length := by
  obtain ⟨rows,cols,_,le⟩ := paths ok
  have bound : ch.length≤4 := by simpa using le
  obtain ⟨rnod,cnod,clen⟩ := prefixProps ch.length bound
  obtain ⟨r,hr⟩ := ChartSymmetry.extendPerm _ _ rows rnod (by simpa only [List.length_map] using clen.symm)
  obtain ⟨c,hc⟩ := ChartSymmetry.extendPerm _ _ cols cnod (by simpa only [List.length_map] using clen.symm)
  refine ⟨r,c,joinMaps ?_ ?_⟩
  · simpa only [List.map_map,Function.comp_def,ChartSymmetry.cell] using hr
  · simpa only [List.map_map,Function.comp_def,ChartSymmetry.cell] using hc
theorem inU (x : X) : x ∈ U ↔ ChartSymmetry.valid x := by
  simp [U,onto,ChartSymmetry.valid, Function.Surjective]

theorem doubled (x : X) (v : V) : twin x v=true ↔ ChartSymmetry.doubled x v := by
  simp [twin,bit,ChartSymmetry.doubled]
theorem flag (x : X) (v : V) : bit x v=true ↔ ChartSymmetry.flag x v := by
  simp [bit,ChartSymmetry.flag]
theorem catches (xs : List V) (x : X) : caught xs x=true ↔ ChartSymmetry.selected xs x := by
  induction xs with
  | nil => simp [caught,ChartSymmetry.selected]
  | cons v vs ih => simp only [caught,Bool.and_eq_true,Bool.or_eq_true,flag,doubled,ih,ChartSymmetry.selected]
theorem transportU (r : Equiv.Perm P) (c : Equiv.Perm H) (x : X) :
    board r c x ∈ U ↔ x∈U := by rw [inU,inU,ChartSymmetry.valid_transport]
theorem transportS (r : Equiv.Perm P) (c : Equiv.Perm H) (ch : List V) (x : X) :
    board r c x ∈ S (ch.map (cell r c)) ↔ x∈S ch := by
  simp only [S,Finset.mem_filter,transportU,catches,ChartSymmetry.selected_transport]
theorem transportI (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) (x : X) :
    board r c x ∈ imm (cell r c v) ↔ x∈imm v := by
  simp only [imm,Finset.mem_filter,transportU,Bool.and_eq_true,flag,doubled,
    ChartSymmetry.flag_transport,ChartSymmetry.double_transport]
theorem transportBit (r : Equiv.Perm P) (c : Equiv.Perm H) (v : V) (x : X) :
    bit (board r c x) (cell r c v) = bit x v := by simp [bit,ChartSymmetry.board,ChartSymmetry.cell]
theorem takeMono (ss : List V) (k : Nat) (x : X)
    (m : ChartSymmetry.selected (ss.take k) x) : ChartSymmetry.selected ss x := by
  induction ss generalizing k with
  | nil => simpa using m
  | cons v vs ih =>
    cases k with
    | zero => exact False.elim m
    | succ k =>
      obtain ⟨f,h⟩ := m
      exact ⟨f,h.imp_right (ih k)⟩
theorem takeS (ss : List V) (k : Nat) : S (ss.take k) ⊆ S ss := by
  intro x hx
  obtain ⟨u,t⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨u,(catches _ _).mpr (takeMono _ _ _ ((catches _ _).mp t))⟩
theorem via {a b : Finset X} (e : Equiv.Perm X)
    (h : ∀x∈a,e x∈b) : a.card ≤ b.card := by
  have sub : a.map e.toEmbedding ⊆ b := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp m
    exact h x hx
  simpa using Finset.card_le_card sub
theorem normalizedCover (ch : List V) (r : Equiv.Perm P) (c : Equiv.Perm H)
    (eq : ch.map (cell r c)=canonical.take ch.length) {x:X} (m:x∈S ch) :
    board r c x ∈ S canonical := by
  have a := (transportS r c ch x).mpr m
  rw [eq] at a
  exact takeS _ _ a

theorem firstPriceAll (ch : List V) (ok : NineAssembly.legal ch) :
    ∃ w∈U,w∉S ch ∧ ∀j:V,((S ch).filter (fun x => bit x j ≠ bit w j)).card≤25 := by
  obtain ⟨r,c,eq⟩ := normalize ch ok
  let e := board r c
  let w := e.symm outside
  have ew : e w=outside := e.apply_symm_apply outside
  refine ⟨w,(transportU r c w).mp (ew.symm ▸ witness.1),?_,?_⟩
  · intro m
    exact witness.2 (ew ▸ normalizedCover ch r c eq m)
  · intro j
    apply le_trans _ (NineBoard.bound (cell r c j))
    apply via e
    intro x hx
    obtain ⟨hit,ne⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨normalizedCover ch r c eq hit,?_⟩
    have h : bit (e x) (cell r c j) ≠ bit (e w) (cell r c j) := by
      simpa only [e,transportBit] using ne
    rwa [ew] at h

theorem laterPriceAll (ch : List V) (ok : NineAssembly.legal ch) :
    (S ch \ imm (NineAssembly.label ch)).card≤9 := by
  cases ch with
  | nil =>
    have z : S [] = ∅ := by ext x; simp [S,caught]
    simp [z]
  | cons v vs =>
    obtain ⟨r,c,eq⟩ := normalize (v::vs) ok
    have head : cell r c v=(0,0) := by
      exact (List.cons.inj eq).1
    apply le_trans _ (le_of_eq beyond)
    apply via (board r c)
    intro x hx
    obtain ⟨hit,no⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨normalizedCover _ r c eq hit,?_⟩
    intro m
    exact no ((transportI r c v x).mp (head.symm ▸ m))

theorem singletonPrice (v : V) : (imm v).card=24 := by
  let r := Equiv.swap v.1 (0:P)
  let c := Equiv.swap v.2 (0:H)
  have eq : cell r c v=(0,0) := by simp [r,c,ChartSymmetry.cell]
  have eq' : cell r c (0,0)=v := by simp [r,c,ChartSymmetry.cell]
  apply Nat.le_antisymm
  · rw [←immediate]
    apply via (board r c)
    intro x hx
    exact eq ▸ (transportI r c v x).mpr hx
  · rw [←immediate]
    apply via (board r c)
    intro x hx
    exact eq' ▸ (transportI r c (0,0) x).mpr hx

theorem overlapPrice (v w : V) (h:v.2=w.2) : 6≤(imm v ∩ imm w).card := by
  by_cases same : v.1=w.1
  · have eq := Prod.ext same h
    simpa [eq,singletonPrice] using (show (6:Nat)≤24 by decide)
  have one : ([0,1] : List P).Nodup := by decide
  obtain ⟨r,perm⟩ := ChartSymmetry.extendPerm ([0,1] : List P) [v.1,w.1] one (by simp [same]) rfl
  have re : r 0=v.1 ∧ r 1=w.1 := by simpa using perm
  let c := Equiv.swap (0:H) v.2
  have a : cell r c (0,0)=v := by simp [ChartSymmetry.cell,c,re.1]
  have b : cell r c (1,0)=w := by simp [ChartSymmetry.cell,c,re.2,h]
  rw [←collision]
  apply via (board r c)
  intro x hx
  obtain ⟨a',b'⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨a ▸ (transportI r c (0,0) x).mpr a',b ▸ (transportI r c (1,0) x).mpr b'⟩

theorem lowerNine {cs : List (PEqualNP.ProofComplexity.Clause V)}
    (run : PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP 5 4) cs) (last : ∅∈cs) :
    9≤cs.length :=
  NineAssembly.assembled run last total firstPriceAll laterPriceAll
    (fun v => le_of_eq (singletonPrice v)) overlapPrice
end NineNormalize
end PEqualNP.Outside.L_pcx_726_aux

theorem PEqualNP.Outside.L_pcx_726 :
    ¬ (∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (4 + 1) 4) ρ ∧ (∅ : PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)) ∈ ρ ∧ ρ.length ≤ 7) := by
  rintro ⟨ρ, run, empty, budget⟩
  have floor := PEqualNP.Outside.L_pcx_726_aux.NineNormalize.lowerNine run empty
  omega
