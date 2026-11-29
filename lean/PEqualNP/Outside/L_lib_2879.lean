import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2879_aux

def step (a b : Fin 3) : Int := if (a.val+1)%3 = b.val then 1 else -1

def validTip (L : Nat) (bit : Bool) (h : Int) (f : Nat → Fin 3) :=
  f 0 = 0 ∧ f L = 0 ∧ (∀ j < L, f j ≠ f (j+1)) ∧
    (∑ j ∈ Finset.range L, step (f j) (f (j+1))) = 6*h ∧
    h%2 = (if bit then 1 else 0)

def walk (k : Nat) (neg : Bool) (j : Nat) : Fin 3 :=
  ⟨if j ≤ 6*k then (if neg then 2*j else j)%3 else (j-6*k)%2,
    by split <;> omega⟩

theorem walkLead {k : Nat} {neg : Bool} {j : Nat} (h : j ≤ 6*k) :
    (walk k neg j).val = (if neg then 2*j else j)%3 := by
  simp [walk,h]

theorem walkTail {k : Nat} {neg : Bool} {j : Nat} (h : 6*k ≤ j) :
    (walk k neg j).val = (j-6*k)%2 := by
  by_cases e : j = 6*k
  · subst j
    rw [walkLead (by omega)]
    cases neg <;> simp <;> omega
  · simp [walk,show ¬ j ≤ 6*k by omega]

theorem walkLeadEdge {k : Nat} {neg : Bool} {j : Nat} (h : j < 6*k) :
    walk k neg j ≠ walk k neg (j+1) := by
  intro e
  have v := congrArg Fin.val e
  rw [walkLead (by omega),walkLead (by omega)] at v
  cases neg <;> simp at v <;> omega

theorem walkTailEdge {k : Nat} {neg : Bool} {j : Nat} (h : 6*k ≤ j) :
    walk k neg j ≠ walk k neg (j+1) := by
  intro e
  have v := congrArg Fin.val e
  rw [walkTail h,walkTail (by omega)] at v
  omega

theorem walkStepLead {k : Nat} {neg : Bool} {j : Nat} (h : j < 6*k) :
    step (walk k neg j) (walk k neg (j+1)) = (if neg then -1 else 1) := by
  unfold step
  rw [walkLead (by omega),walkLead (by omega)]
  cases neg <;> simp <;> omega

theorem walkStepTail {k : Nat} {neg : Bool} {j : Nat} (h : 6*k ≤ j) :
    step (walk k neg j) (walk k neg (j+1)) = (if (j-6*k)%2=0 then 1 else -1) := by
  unfold step
  rw [walkTail h,walkTail (by omega)]
  split_ifs <;> omega

theorem sumLead (k : Nat) (neg : Bool) (l : Nat) (hl : l ≤ 6*k) :
    (∑ j ∈ Finset.range l, step (walk k neg j) (walk k neg (j+1))) =
      (l:Int)*(if neg then -1 else 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih (by omega),walkStepLead (by omega),Nat.cast_succ,add_mul,one_mul]

theorem sumTail (k : Nat) (neg : Bool) (d : Nat) :
    (∑ j ∈ Finset.range (6*k+d), step (walk k neg j) (walk k neg (j+1))) =
      ((6*k : Nat):Int)*(if neg then -1 else 1) + (if d%2=0 then 0 else 1) := by
  induction d with
  | zero => simpa using sumLead k neg (6*k) le_rfl
  | succ d ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,ih,walkStepTail (by omega),
      show 6*k+d-6*k = d by omega]
    split_ifs <;> omega

theorem realizeTip {L : Nat} (large : 12 ≤ L) (even : L%2=0)
    {bit : Bool} {h : Int} (lo : -2 ≤ h) (hi : h ≤ 2) (par : h%2 = (if bit then 1 else 0)) :
    ∃ f, validTip L bit h f := by
  let k := h.natAbs
  let neg := decide (h<0)
  have lk : 6*k ≤ L := by unfold k; omega
  refine ⟨walk k neg,?_,?_,?_,?_,par⟩
  · apply Fin.ext
    rw [walkLead (by omega)]
    cases neg <;> rfl
  · apply Fin.ext
    rw [walkTail lk]
    change (L-6*k)%2=0
    omega
  · intro j _
    by_cases h : j < 6*k
    · exact walkLeadEdge h
    · exact walkTailEdge (by omega)
  · have x := sumTail k neg (L-6*k)
    rw [show 6*k+(L-6*k) = L by omega,ite_eq_left (show (L-6*k)%2=0 by omega),add_zero] at x
    change (∑ j ∈ Finset.range L, step (walk k neg j) (walk k neg (j+1))) = 6*h
    rw [x]
    unfold k neg
    have vals : h = -2 ∨ h = -1 ∨ h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> decide

theorem tipSmall {L : Nat} (small : L < 12)
    {bit : Bool} {h : Int} {f : Nat → Fin 3} (v : validTip L bit h f) : -1 ≤ h ∧ h ≤ 1 := by
  have lo : -(L:Int) ≤ ∑ j ∈ Finset.range L, step (f j) (f (j+1)) := by
    calc
      _ = ∑ _j ∈ Finset.range L, (-1:Int) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by unfold step; split_ifs <;> decide)
  have hi : (∑ j ∈ Finset.range L, step (f j) (f (j+1))) ≤ (L:Int) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range L, (1:Int) :=
        Finset.sum_le_sum (fun j _ => by unfold step; split_ifs <;> decide)
      _ = _ := by simp
  rw [v.2.2.2.1] at lo hi
  omega

def cut {n m : Nat} (u v : Fin m → Fin n) (hard : Fin m → Bool) (w : Fin m → Nat)
    (pin : Fin n → Option Bool) (B : Nat) :=
  ∃ x : Fin n → Bool, (∀ i y, pin i = some y → x i = y) ∧
    (∀ e, hard e = true → x (u e) = true → x (v e) = true) ∧
    (∑ e : Fin m, if x (u e) = true ∧ x (v e) = false then w e else 0) ≤ B

def delta {N : Nat} (h : Fin N → Int) (a b : Option (Fin N)) : Int :=
  b.elim 0 h - a.elim 0 h

def realization {n N q : Nat} (L : Nat) (port : Fin n → Fin N) (bit : Fin N → Bool)
    (a b : Fin q → Option (Fin N)) (A : Fin q → Finset Int) (fee : Fin q → Int → Nat)
    (pin : Fin n → Option Bool) (B : Nat) :=
  ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
    (∀ i, validTip L (bit i) (h i) (f i)) ∧
    (∀ i y, pin i = some y → h (port i) = (if y then 1 else -1)) ∧
    (∀ e, mid e ≠ (a e).elim 0 (fun i => f i L) ∧
      mid e ≠ (b e).elim 0 (fun i => f i L) ∧ delta h (a e) (b e) ∈ A e) ∧
    (∑ e : Fin q, fee e (delta h (a e) (b e))) ≤ B

def represents (L : Nat) (bounded : Bool) (n m : Nat) (u v : Fin m → Fin n)
    (allowed : (Fin m → Bool) → (Fin m → Nat) → Prop) :=
  ∃ N q : Nat, (bounded = true → N ≤ n+m ∧ q ≤ n+2*m) ∧
    ∃ (port : Fin n → Fin N) (bit : Fin N → Bool) (a b : Fin q → Option (Fin N)),
      Function.Injective port ∧
      ∀ hard w, allowed hard w →
        ∃ (A : Fin q → Finset Int) (fee : Fin q → Int → Nat),
          (∀ j d, d ∈ A j → |d| = 1) ∧
          ∀ pin B, cut u v hard w pin B ↔ realization L port bit a b A fee pin B

def merge {α : Type} {n m : Nat} (l : Fin n → α) (r : Fin m → α) : Fin (n+m) → α :=
  Fin.addCases l r

@[simp] theorem mergeL {α : Type} {n m : Nat} (l : Fin n → α) (r : Fin m → α) (i : Fin n) :
    merge l r (Fin.castAdd m i) = l i := by simp [merge]

@[simp] theorem mergeR {α : Type} {n m : Nat} (l : Fin n → α) (r : Fin m → α) (i : Fin m) :
    merge l r (Fin.natAdd n i) = r i := by simp [merge]

theorem mergeAll {n m : Nat} (p : Fin (n+m) → Prop)
    (hl : ∀ i : Fin n, p (Fin.castAdd m i)) (hr : ∀ j : Fin m, p (Fin.natAdd n j)) :
    ∀ x, p x := Fin.addCases hl hr

theorem sumMerge {n m : Nat} (a : Fin (n+m) → Nat) :
    ∑ i, a i = (∑ i : Fin n, a (Fin.castAdd m i)) + (∑ j : Fin m, a (Fin.natAdd n j)) :=
  Fin.sum_univ_add a

abbrev Tips (n m : Nat) := Fin (n+m)
abbrev Walls (n m : Nat) := Fin (n+(m+m))

def port {n m : Nat} (i : Fin n) : Tips n m := Fin.castAdd m i
def auxTip {n m : Nat} (e : Fin m) : Tips n m := Fin.natAdd n e
def centerWall {n m : Nat} (i : Fin n) : Walls n m := Fin.castAdd (m+m) i
def inWall {n m : Nat} (e : Fin m) : Walls n m := Fin.natAdd n (Fin.castAdd m e)
def outWall {n m : Nat} (e : Fin m) : Walls n m := Fin.natAdd n (Fin.natAdd m e)

def wallMerge {α : Type} {n m : Nat} (c : Fin n → α) (a b : Fin m → α) : Walls n m → α :=
  merge c (merge a b)

@[simp] theorem wallCenter {α : Type} {n m : Nat} (c : Fin n → α) (a b : Fin m → α) (i : Fin n) :
    wallMerge c a b (centerWall i) = c i := by
  simp only [wallMerge,centerWall,mergeL]

@[simp] theorem wallIn {α : Type} {n m : Nat} (c : Fin n → α) (a b : Fin m → α) (e : Fin m) :
    wallMerge c a b (inWall e) = a e := by
  simp only [wallMerge,inWall,mergeR,mergeL]

@[simp] theorem wallOut {α : Type} {n m : Nat} (c : Fin n → α) (a b : Fin m → α) (e : Fin m) :
    wallMerge c a b (outWall e) = b e := by
  simp only [wallMerge,outWall,mergeR]

theorem wallsAll {n m : Nat} (p : Walls n m → Prop)
    (c : ∀ i, p (centerWall i)) (a : ∀ e, p (inWall e)) (b : ∀ e, p (outWall e)) :
    ∀ j, p j := mergeAll p c (mergeAll (fun j => p (Fin.natAdd n j)) a b)

def tipBit {n m : Nat} : Tips n m → Bool :=
  merge (fun _ => true) (fun _ => false)

def arcA {n m : Nat} (u : Fin m → Fin n) : Walls n m → Option (Tips n m) :=
  wallMerge (fun _ => none) (fun e => some (port (u e))) (fun e => some (auxTip e))

def arcB {n m : Nat} (v : Fin m → Fin n) : Walls n m → Option (Tips n m) :=
  wallMerge (fun i => some (port i)) (fun e => some (auxTip e)) (fun e => some (port (v e)))

def unit : Finset Int := {-1,1}

def sets {n m : Nat} (hard : Fin m → Bool) : Walls n m → Finset Int :=
  wallMerge (fun _ => unit) (fun e => if hard e then {1} else unit) (fun _ => unit)

def fees {n m : Nat} (w : Fin m → Nat) : Walls n m → Int → Nat :=
  wallMerge (fun _ _ => 0) (fun e d => if d = -1 then w e else 0) (fun _ _ => 0)

theorem feeSum {n m : Nat} (w : Fin m → Nat) (d : Walls n m → Int) :
    (∑ j, fees w j (d j)) = ∑ e, if d (inWall e) = -1 then w e else 0 := by
  rw [sumMerge (n:=n) (m:=m+m),sumMerge (n:=m) (m:=m)]
  change ((∑ i : Fin n, fees w (centerWall i) (d (centerWall i))) +
    ((∑ e : Fin m, fees w (inWall e) (d (inWall e))) +
      (∑ e : Fin m, fees w (outWall e) (d (outWall e))))) = _
  simp [fees]

theorem endColor {N L : Nat} {bit : Fin N → Bool} {h : Fin N → Int}
    {f : Fin N → Nat → Fin 3} (v : ∀ i, validTip L (bit i) (h i) (f i)) (p : Option (Fin N)) :
    p.elim (0 : Fin 3) (fun i => f i L) = 0 := by
  cases p with
  | none => rfl
  | some i => exact (v i).2.1

theorem soundLarge {L n m : Nat} (large : 12 ≤ L) (even : L%2=0)
    (u v : Fin m → Fin n) (hard : Fin m → Bool) (w : Fin m → Nat)
    (pin : Fin n → Option Bool) (B : Nat) (c : cut u v hard w pin B) :
    realization L port tipBit (arcA u) (arcB v) (sets hard) (fees w) pin B := by
  classical
  obtain ⟨x,xp,xh,xc⟩ := c
  let c₀ : Fin n → Int := fun i => if x i then 1 else -1
  let c₁ : Fin m → Int := fun e =>
    if x (u e) = true ∧ x (v e) = false then 0 else c₀ (u e)+1
  let h := merge c₀ c₁
  have east (i : Fin n) : h (port i) = c₀ i := by simp [h,port]
  have west (e : Fin m) : h (auxTip e) = c₁ e := by simp [h,auxTip]
  have c₁val (e : Fin m) : c₁ e = 0 ∨ c₁ e = 2 := by
    cases hx : x (u e) <;> cases hy : x (v e) <;> norm_num [c₁,c₀,hx,hy]
  have tips (i : Tips n m) : ∃ f, validTip L (tipBit i) (h i) f := by
    apply mergeAll (fun i => ∃ f, validTip L (tipBit i) (h i) f) ?_ ?_ i
    · intro j
      simp only [tipBit,h,mergeL]
      cases hx : x j
      · simpa [c₀,hx] using (realizeTip (bit:=true) (h := -1) large even (by decide) (by decide) (by decide))
      · simpa [c₀,hx] using (realizeTip (bit:=true) (h := 1) large even (by decide) (by decide) (by decide))
    · intro e
      simp only [tipBit,h,mergeR]
      rcases c₁val e with hc|hc <;> rw [hc] <;>
        exact realizeTip large even (by decide) (by decide) (by decide)
  choose f hf using tips
  let d := fun j => delta h (arcA u j) (arcB v j)
  have din (e : Fin m) : d (inWall e) =
      (if x (u e) = true ∧ x (v e) = false then -1 else 1) := by
    simp only [d,arcA,arcB,wallIn,delta,Option.elim_some,east,west]
    cases hx : x (u e) <;> cases hy : x (v e) <;> norm_num [c₁,c₀,hx,hy]
  have good : ∀ j, d j ∈ sets hard j := by
    apply wallsAll
    · intro i
      simp [d,sets,arcA,arcB,delta,east,c₀,unit]
    · intro e
      simp only [sets,wallIn]
      rw [din]
      by_cases hh : hard e = true
      · have nh : ¬ (x (u e) = true ∧ x (v e) = false) := by
          rintro ⟨a,b⟩
          simp [xh e hh a] at b
        simp [hh,nh]
      · by_cases cut : x (u e) = true ∧ x (v e) = false <;> simp [hh,cut,unit]
    · intro e
      simp only [sets,d,arcA,arcB,wallOut,delta,Option.elim_some,east,west]
      cases hx : x (u e) <;> cases hy : x (v e) <;> norm_num [c₁,c₀,hx,hy,unit]
  refine ⟨h,f,fun _ => 1,hf,?_,?_,?_⟩
  · intro i y hp
    rw [east]
    simp [c₀,xp i y hp]
  · intro j
    rw [endColor hf (arcA u j),endColor hf (arcB v j)]
    exact ⟨show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 0 by decide,good j⟩
  · change (∑ j, fees w j (d j)) ≤ B
    rw [feeSum]
    refine le_trans ?_ xc
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro e _
    rw [din]
    split_ifs <;> simp_all

theorem completeLarge {L n m : Nat} (u v : Fin m → Fin n) (hard : Fin m → Bool) (w : Fin m → Nat)
    (pin : Fin n → Option Bool) (B : Nat)
    (c : realization L port tipBit (arcA u) (arcB v) (sets hard) (fees w) pin B) :
    cut u v hard w pin B := by
  classical
  obtain ⟨h,f,mid,tips,hp,hw,hb⟩ := c
  let d := fun j => delta h (arcA u j) (arcB v j)
  have mem (j : Walls n m) : d j ∈ sets hard j := (hw j).2.2
  have atPort (i : Fin n) : h (port i) = -1 ∨ h (port i) = 1 := by
    simpa [d,sets,arcA,arcB,delta,unit] using mem (centerWall i)
  let x : Fin n → Bool := fun i => decide (h (port i) = 1)
  have code (i : Fin n) (y : Bool) : x i = y ↔ h (port i) = (if y then 1 else -1) := by
    cases y
    · simp [x]
      have h := atPort i
      omega
    · simp [x]
  have inSet (e : Fin m) :
      h (auxTip e)-h (port (u e)) ∈ (if hard e then {1} else unit) := by
    simpa [d,sets,arcA,arcB,delta] using mem (inWall e)
  have outSign (e : Fin m) : (h (port (v e))-h (auxTip e) = -1) ∨
      (h (port (v e))-h (auxTip e) = 1) := by
    simpa [d,sets,arcA,arcB,delta,unit] using mem (outWall e)
  have force (e : Fin m) (p : x (u e) = true) (q : x (v e) = false) :
      h (auxTip e)-h (port (u e)) = -1 := by
    have pu := (code (u e) true).mp p
    have pv := (code (v e) false).mp q
    have a : (h (auxTip e)-h (port (u e)) = -1) ∨ (h (auxTip e)-h (port (u e)) = 1) := by
      have h := inSet e
      by_cases hh : hard e = true <;> simp [hh,unit] at h <;> tauto
    have b := outSign e
    change h (port (u e)) = 1 at pu
    change h (port (v e)) = -1 at pv
    omega
  refine ⟨x,fun i y h => (code i y).mpr (hp i y h),?_,?_⟩
  · intro e hh p
    cases he : x (v e)
    · exfalso
      have hgood := inSet e
      simp [hh,force e p he] at hgood
    · rfl
  · change (∑ j, fees w j (d j)) ≤ B at hb
    rw [feeSum] at hb
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro e _
    by_cases h : x (u e) = true ∧ x (v e) = false
    · have eq : d (inWall e) = -1 := by
        simpa [d,arcA,arcB,delta] using force e h.1 h.2
      rw [ite_eq_left h,ite_eq_left eq] <;> exact le_rfl
    · rw [ite_eq_right h]
      exact Nat.zero_le _

theorem largeWorks {L : Nat} (large : 12 ≤ L) (even : L%2=0)
    (n m : Nat) (u v : Fin m → Fin n) :
    represents L true n m u v (fun _ _ => True) := by
  refine ⟨n+m,n+(m+m),fun _ => ⟨le_rfl,by omega⟩,port,tipBit,arcA u,arcB v,?_,?_⟩
  · intro i j h
    exact Fin.ext (congrArg (fun z : Tips n m => z.val) h)
  · intro hard w _
    refine ⟨sets hard,fees w,?_,fun pin B => ⟨soundLarge large even u v hard w pin B,
      completeLarge u v hard w pin B⟩⟩
    apply wallsAll
    · intro i d h
      simp [sets,unit] at h
      rcases h with rfl|rfl <;> decide
    · intro e d h
      by_cases he : hard e = true
      · have hd : d = 1 := by simpa [sets,he] using h
        subst d
        decide
      · have hd : d = -1 ∨ d = 1 := by simpa [sets,he,unit] using h
        rcases hd with rfl|rfl <;> decide
    · intro e d h
      simp [sets,unit] at h
      rcases h with rfl|rfl <;> decide

theorem individualFee {N q : Nat} (a b : Fin q → Option (Fin N)) (fee : Fin q → Int → Nat)
    (h : Fin N → Int) (zero : (∑ j : Fin q, fee j (delta h (a j) (b j))) ≤ 0) (e : Fin q) :
    fee e (delta h (a e) (b e)) = 0 := by
  have low : fee e (delta h (a e) (b e)) ≤ ∑ j : Fin q, fee j (delta h (a j) (b j)) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (fee j (delta h (a j) (b j)))) (Finset.mem_univ e)
  omega

theorem smallFails {L : Nat} (small : L < 12) :
    ¬ represents L false 2 1 (fun _ => 0) (fun _ => 1)
      (fun hard w => ∀ e, hard e = false ∧ w e = 1) := by
  classical
  intro rep
  obtain ⟨N,q,_,r,bit,a,b,inj,real⟩ := rep
  let hard : Fin 1 → Bool := fun _ => false
  let w : Fin 1 → Nat := fun _ => 1
  obtain ⟨A,fee,unitOnly,correct⟩ := real hard w (fun _ => ⟨rfl,rfl⟩)
  let pin₀ : Fin 2 → Option Bool := fun _ => some false
  let pin₁ : Fin 2 → Option Bool := fun _ => some true
  have c₀ : cut (fun _ => 0) (fun _ => 1) hard w pin₀ 0 := by
    refine ⟨fun _ => false,fun i y hp => Option.some.inj hp,?_,?_⟩
    · simp [hard]
    · simp
  have c₁ : cut (fun _ => 0) (fun _ => 1) hard w pin₁ 0 := by
    refine ⟨fun _ => true,fun i y hp => Option.some.inj hp,?_,?_⟩
    · simp
    · simp
  obtain ⟨h₀,f₀,mid₀,t₀,p₀,g₀,b₀⟩ := (correct pin₀ 0).mp c₀
  obtain ⟨h₁,f₁,mid₁,t₁,p₁,g₁,b₁⟩ := (correct pin₁ 0).mp c₁
  let p := r 0
  let h : Fin N → Int := fun j => if j = p then h₁ j else h₀ j
  let f : Fin N → Nat → Fin 3 := fun j => if j = p then f₁ j else f₀ j
  let E (h : Fin N → Int) (s : Option (Fin N)) := s.elim 0 h
  have ph : h₀ p = -1 := p₀ 0 false rfl
  have qh : h₁ p = 1 := p₁ 0 true rfl
  have pEq : E h (some p) = E h₁ (some p) := by simp [E,h]
  have rest {s : Option (Fin N)} (ne : s ≠ some p) : E h s = E h₀ s := by
    cases s with
    | none => rfl
    | some j =>
      have hj : j ≠ p := fun e => ne (congrArg some e)
      simp [E,h,hj]
  have height (s : Option (Fin N)) : -1 ≤ E h₀ s ∧ E h₀ s ≤ 1 := by
    cases s with
    | none =>
      change -1 ≤ (0:Int) ∧ (0:Int) ≤ 1
      decide
    | some j => exact tipSmall small (t₀ j)
  have sameZero {s : Option (Fin N)} (zero : E h₀ s = 0) : E h₁ s = 0 := by
    cases s with
    | none => rfl
    | some j =>
      change h₀ j = 0 at zero
      change h₁ j = 0
      have par₀ := (t₀ j).2.2.2.2
      have par₁ := (t₁ j).2.2.2.2
      have bd := tipSmall small (t₁ j)
      cases hb : bit j <;> simp [hb,zero] at par₀ par₁ <;> omega
  have splice (e : Fin q) : delta h (a e) (b e) = delta h₀ (a e) (b e) ∨
      delta h (a e) (b e) = delta h₁ (a e) (b e) := by
    have ud := unitOnly e _ (g₀ e).2.2
    change |E h₀ (b e)-E h₀ (a e)| = 1 at ud
    change E h (b e)-E h (a e) = E h₀ (b e)-E h₀ (a e) ∨
      E h (b e)-E h (a e) = E h₁ (b e)-E h₁ (a e)
    by_cases sa : a e = some p
    · have ha : E h₀ (a e) = -1 := by rw [sa]; exact ph
      rw [ha] at ud
      have bounds := height (b e)
      rw [abs_of_nonneg (by omega : 0 ≤ E h₀ (b e)-(-1))] at ud
      have bz : E h₀ (b e) = 0 := by omega
      have bn : b e ≠ some p := by
        intro he
        rw [he] at bz
        change h₀ p = 0 at bz
        omega
      right
      rw [sa,pEq,rest bn,bz,sameZero bz]
    · by_cases sb : b e = some p
      · have hb : E h₀ (b e) = -1 := by rw [sb]; exact ph
        rw [hb] at ud
        have bounds := height (a e)
        rw [abs_of_nonpos (by omega : -1-E h₀ (a e) ≤ 0)] at ud
        have az : E h₀ (a e) = 0 := by omega
        right
        rw [sb,pEq,rest sa,az,sameZero az]
      · exact Or.inl (by rw [rest sa,rest sb])
  let pinX : Fin 2 → Option Bool := fun i => some (decide (i=0))
  have pX₀ : pinX 0 = some true := by simp [pinX]
  have pX₁ : pinX 1 = some false := by decide
  have tip : ∀ i, validTip L (bit i) (h i) (f i) := by
    intro j
    by_cases e : j = p
    · simpa [h,f,e] using t₁ j
    · simpa [h,f,e] using t₀ j
  have pinned : ∀ i y, pinX i = some y → h (r i) = (if y then 1 else -1) := by
    intro i y hi
    fin_cases i
    · have hy : true = y := Option.some.inj (pX₀.symm.trans hi)
      subst y
      change h p = 1
      simpa [h] using qh
    · have hy : false = y := Option.some.inj (pX₁.symm.trans hi)
      subst y
      have ne : r 1 ≠ p := by
        intro eq
        exact (show (1:Fin 2) ≠ 0 by decide) (inj eq)
      change h (r 1) = -1
      have old : h₀ (r 1) = -1 := p₀ 1 false rfl
      simpa [h,ne] using old
  have allowedWall (e : Fin q) : delta h (a e) (b e) ∈ A e := by
    rcases splice e with h|h
    · exact h ▸ (g₀ e).2.2
    · exact h ▸ (g₁ e).2.2
  have zeroFee (e : Fin q) : fee e (delta h (a e) (b e)) = 0 := by
    rcases splice e with x|x
    · rw [x,individualFee a b fee h₀ b₀ e]
    · rw [x,individualFee a b fee h₁ b₁ e]
  have H : realization L r bit a b A fee pinX 0 := by
    refine ⟨h,f,fun _ => 1,tip,pinned,?_,?_⟩
    · intro e
      rw [endColor tip (a e),endColor tip (b e)]
      exact ⟨show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 0 by decide,allowedWall e⟩
    · simp [zeroFee]
  obtain ⟨x,hp,_,cost⟩ := (correct pinX 0).mpr H
  have xx₀ := hp 0 true pX₀
  have xx₁ := hp 1 false pX₁
  change (∑ e : Fin 1, if x 0 = true ∧ x 1 = false then w e else 0) ≤ 0 at cost
  simp [xx₀,xx₁,w] at cost

end PEqualNP.Outside.L_lib_2879_aux

theorem PEqualNP.Outside.L_lib_2879 : ∀ L : Nat, L % 2 = 0 →
  let represents := fun (bounded : Bool) (n m : Nat) (u v : Fin m → Fin n)
      (allowed : (Fin m → Bool) → (Fin m → Nat) → Prop) =>
    ∃ N q : Nat, (bounded = true → N ≤ n+m ∧ q ≤ n+2*m) ∧
      ∃ (port : Fin n → Fin N) (bit : Fin N → Bool) (a b : Fin q → Option (Fin N)),
        Function.Injective port ∧
        ∀ (hard : Fin m → Bool) (w : Fin m → Nat), allowed hard w →
          ∃ (A : Fin q → Finset Int) (fee : Fin q → Int → Nat),
            (∀ j d, d ∈ A j → |d| = 1) ∧
            ∀ (pin : Fin n → Option Bool) (B : Nat),
              (∃ x : Fin n → Bool, (∀ i y, pin i = some y → x i = y) ∧
                (∀ e, hard e = true → x (u e) = true → x (v e) = true) ∧
                (∑ e : Fin m, if x (u e) = true ∧ x (v e) = false then w e else 0) ≤ B) ↔
              ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
                let H := fun z : Option (Fin N) => z.elim (0 : Int) h
                let col := fun z : Option (Fin N) => z.elim (0 : Fin 3) (fun i => f i L)
                (∀ i, f i 0 = 0 ∧ f i L = 0 ∧ (∀ j < L, f i j ≠ f i (j+1)) ∧
                  (∑ j ∈ Finset.range L, if ((f i j).val+1) % 3 = (f i (j+1)).val
                    then (1 : Int) else -1) = 6*h i ∧
                  h i % 2 = (if bit i then 1 else 0)) ∧
                (∀ i y, pin i = some y → h (port i) = (if y then 1 else -1)) ∧
                (∀ e, mid e ≠ col (a e) ∧ mid e ≠ col (b e) ∧ H (b e)-H (a e) ∈ A e) ∧
                (∑ e : Fin q, fee e (H (b e)-H (a e))) ≤ B
  (12 ≤ L → ∀ n m u v, represents true n m u v (fun _ _ => True)) ∧
  (L < 12 → ¬ represents false 2 1 (fun _ => 0) (fun _ => 1)
    (fun hard w => ∀ e, hard e = false ∧ w e = 1)) := by
  intro L h
  exact ⟨fun large n m u v => PEqualNP.Outside.L_lib_2879_aux.largeWorks large h n m u v,
    fun small => PEqualNP.Outside.L_lib_2879_aux.smallFails small⟩
