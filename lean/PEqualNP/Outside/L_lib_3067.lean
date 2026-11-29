import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_3067_aux

def bottom (n i : Nat) := 1+i*(3*n+1)

def live (n holes x y : Nat) : Prop :=
  ∀ i < holes, ¬ (x=2 ∧ bottom n i < y ∧ y < bottom n i+3*n)

def step (a b : Fin 3) : Int := if (a.val+1)%3 = b.val then 1 else -1

def colVal (z : ℤ) : Fin 3 :=
  ⟨(z%3).toNat,by omega⟩

theorem stepCol (z d : ℤ) (hd : d=1 ∨ d= -1) :
    step (colVal z) (colVal (z+d)) = d ∧ colVal z ≠ colVal (z+d) := by
  have val (t : ℤ) : ((colVal t).val : ℤ) = t%3 := by
    change (↑(t%3).toNat : ℤ) = t%3
    omega
  unfold step
  split <;> rename_i hh
  · have eq : (((colVal z).val:ℤ)+1)%3 = ((colVal (z+d)).val:ℤ) := by exact_mod_cast hh
    simp only [val] at eq
    refine ⟨by omega,?_⟩
    intro e
    have eq' := congrArg (fun c : Fin 3 => (c.val:ℤ)) e
    simp only [val] at eq'
    omega
  · have ne : ¬ (((colVal z).val:ℤ)+1)%3 = ((colVal (z+d)).val:ℤ) := by exact_mod_cast hh
    simp only [val] at ne
    refine ⟨by omega,?_⟩
    intro e
    have eq' := congrArg (fun c : Fin 3 => (c.val:ℤ)) e
    simp only [val] at eq'
    omega

theorem stepMod {a b : Fin 3} (ne : a ≠ b) :
    step a b ≡ (b.val:ℤ)-(a.val:ℤ) [ZMOD 3] := by
  have na : a.val ≠ b.val := fun h => ne (Fin.ext h)
  unfold step Int.ModEq
  split <;> omega

theorem stepAnti {a b : Fin 3} (ne : a ≠ b) : step a b = -step b a := by
  have na : a.val ≠ b.val := fun h => ne (Fin.ext h)
  unfold step
  split <;> split <;> omega

abbrev Coloring := Nat → Nat → Fin 3

def RiseWith (steps : Fin 3 → Fin 3 → ℤ) (n : Nat) (c : Coloring) (y : Nat) : ℤ :=
  (∑ x ∈ Finset.range 2, (steps (c (1+x) y) (c (2+x) y) -
        steps (c (1+x) (y+3*n)) (c (2+x) (y+3*n)))) +
    (∑ j ∈ Finset.range (3*n),
      (steps (c 3 (y+j)) (c 3 (y+j+1)) - steps (c 1 (y+j)) (c 1 (y+j+1))))

def rise := RiseWith step

def GoodWith (steps : Fin 3 → Fin 3 → ℤ) (bot top : Nat → Fin 3)
    (n holes : Nat) (names : Nat → Nat) (c : Coloring) (t : Nat) : Prop :=
  let Y := bottom n holes
  (∀ x ≤ 4, ∀ y ≤ Y,
    (¬live n holes x y → c x y=0) ∧
    (live n holes x y → (x<4 → live n holes (x+1) y → c x y ≠ c (x+1) y) ∧
      (y<Y → live n holes x (y+1) → c x y ≠ c x (y+1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
    c x 0=top x ∧ c x Y=bot x ∧ ∀ i < holes,
      c x (bottom n i)=bot x ∧ c x (bottom n i+3*n)=top x) ∧
  ∀ i < holes,
    RiseWith steps n c (bottom n i) ≡ 6*((n:ℤ)-(names i:ℤ)+(t:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)]

def Good := GoodWith step (fun x => if x=0 ∨ x=4 then 1 else 0) (fun x => if x=0 ∨ x=4 then 0 else 1)

def Fits (n holes : Nat) (names : Nat → Nat) : Prop :=
  ∃ (f : Fin 5 → Fin (bottom n holes+1) → Fin 3) (t : Fin (2*n)),
    Good n holes names (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (bottom n holes+1) y)) t.val

theorem bottomSucc (n i : Nat) : bottom n (i+1) = bottom n i+3*n+1 := by unfold bottom; ring

theorem bottomMono (n : Nat) : StrictMono (bottom n) := by
  intro i j h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _

theorem bandY {n i holes : Nat} (hi : i<holes) : bottom n i+3*n < bottom n holes := by
  have h := (bottomMono n).monotone (show i+1≤holes by omega)
  rw [bottomSucc] at h
  omega

theorem liveSide {n holes x y : Nat} (hx : x≠2) : live n holes x y := by
  intro i hi h
  exact hx h.1

theorem liveBorders (n holes i : Nat) (_hi : i≤holes) (s : Nat) (hs : s=0 ∨ s=3*n) :
    live n holes 2 (bottom n i+s) := by
  intro j hj h
  rcases lt_trichotomy j i with lt | eq | gt
  · have h' := (bottomMono n).monotone (show j+1 ≤ i by omega)
    rw [bottomSucc] at h'
    omega
  · subst j
    omega
  · have h' := (bottomMono n).monotone (show i+1 ≤ j by omega)
    rw [bottomSucc] at h'
    omega

theorem riseSides {n holes : Nat} {names : Nat → Nat} {c : Coloring} {t : Nat}
    (ok : Good n holes names c t) {i : Nat} (hi : i<holes) :
    rise n c (bottom n i) =
      (∑ j ∈ Finset.range (3*n), step (c 3 (bottom n i+j)) (c 3 (bottom n i+j+1))) -
      (∑ j ∈ Finset.range (3*n), step (c 1 (bottom n i+j)) (c 1 (bottom n i+j+1))) := by
  let y := bottom n i
  have hY := bandY (n := n) hi
  have left := (ok.2.1 1 (by decide) (by decide)).2.2 i hi
  have right := (ok.2.1 3 (by decide) (by decide)).2.2 i hi
  norm_num at left right
  have p₁ := (ok.1 1 (by decide) y (by dsimp [y]; omega)).2
    (liveSide (by decide))
  have p₂ := (ok.1 1 (by decide) (y+3*n) (by dsimp [y]; omega)).2
    (liveSide (by decide))
  have pn₁ := p₁.1 (by decide) (liveBorders n holes i (by omega) 0 (Or.inl rfl))
  have pn₂ := p₂.1 (by decide) (liveBorders n holes i (by omega) (3*n) (Or.inr rfl))
  have eq₁ : c 3 y = c 1 y := right.1.trans left.1.symm
  have eq₂ : c 3 (y+3*n) = c 1 (y+3*n) := right.2.trans left.2.symm
  unfold rise RiseWith
  change (∑ x ∈ Finset.range 2, _) + _ = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change (step (c 1 y) (c 2 y) - step (c 1 (y+3*n)) (c 2 (y+3*n))) +
    (step (c 2 y) (c 3 y) - step (c 2 (y+3*n)) (c 3 (y+3*n))) + _ = _
  rw [eq₁,eq₂,stepAnti (show c 2 y ≠ c 1 y from Ne.symm pn₁),
    stepAnti (show c 2 (y+3*n) ≠ c 1 (y+3*n) from Ne.symm pn₂),Finset.sum_sub_distrib]
  ring

def SumPath (f : Nat → Fin 3) (h : Nat) : ℤ :=
  ∑ j ∈ Finset.range h, step (f j) (f (j+1))

theorem pathMod (f : Nat → Fin 3) (h : Nat) (ok : ∀ i<h, f i≠f (i+1)) :
    SumPath f h ≡ ((f h).val:ℤ)-((f 0).val:ℤ) [ZMOD 3] := by
  induction h with
  | zero => simp [SumPath]
  | succ h ih =>
    have e := (ih (fun i hi => ok i (by omega))).add (stepMod (ok h (by omega)))
    unfold SumPath at *
    rw [Finset.sum_range_succ]
    convert e using 1; ring

theorem pathCount (f : Nat → Fin 3) (h : Nat) :
    ∃ b : Nat, b≤h ∧ SumPath f h = (h:ℤ)-2*(b:ℤ) := by
  induction h with
  | zero => exact ⟨0,le_rfl,by simp [SumPath]⟩
  | succ h ih =>
    obtain ⟨b,hb,e⟩ := ih
    have x : step (f h) (f (h+1)) = 1 ∨ step (f h) (f (h+1)) = -1 := by
      unfold step
      split <;> simp
    unfold SumPath at *
    rw [Finset.sum_range_succ,e]
    rcases x with hs | hs
    · exact ⟨b,by omega,by omega⟩
    · exact ⟨b+1,by omega,by omega⟩

theorem stablePath (n : Nat) (f : Nat → Fin 3)
    (h₀ : f 0=0) (h₁ : f (3*n)=1) (ok : ∀ i<3*n, f i≠f (i+1)) :
    ∃ b<n, SumPath f (3*n) = 3*(n:ℤ)-2-6*(b:ℤ) := by
  obtain ⟨u,hu,eq⟩ := pathCount f (3*n)
  have hl := pathMod f (3*n) ok
  rw [eq,h₀,h₁] at hl
  change (((3*n:Nat):ℤ)-2*(u:ℤ))%3 = 1 at hl
  exact ⟨u/3, by omega, by omega⟩

theorem riseBound {n holes : Nat} {names : Nat → Nat} {c : Coloring} {t : Nat}
    (ok : Good n holes names c t) {i : Nat} (hi : i<holes) :
    ∃ a b : Nat, a<n ∧ b<n ∧ rise n c (bottom n i) = 6*((a:ℤ)-(b:ℤ)) := by
  let y := bottom n i
  have hY := bandY (n := n) hi
  have left := (ok.2.1 1 (by decide) (by decide)).2.2 i hi
  have right := (ok.2.1 3 (by decide) (by decide)).2.2 i hi
  norm_num at left right
  have ver (x : Nat) (hx : x≤4) (ne : x≠2) (j : Nat) (hj : j<3*n) :
      c x (y+j) ≠ c x (y+j+1) := by
    exact ((ok.1 x hx (y+j) (by dsimp [y]; omega)).2 (liveSide ne)).2
      (by dsimp [y]; omega) (liveSide ne)
  obtain ⟨a,ha,ae⟩ := stablePath n (fun j => c 1 (y+j)) (by simp [y,left.1]) left.2 (ver 1 (by decide) (by decide))
  obtain ⟨b,hb,be⟩ := stablePath n (fun j => c 3 (y+j)) (by simp [y,right.1]) right.2 (ver 3 (by decide) (by decide))
  refine ⟨a,b,ha,hb,?_⟩
  rw [riseSides ok hi]
  change SumPath (fun j => c 3 (y+j)) (3*n) - SumPath (fun j => c 1 (y+j)) (3*n) = _
  rw [ae,be]
  ring

theorem fitsOmit {n holes : Nat} {names : Nat → Nat} (fit : Fits n holes names) :
    ∃ t : Fin (2*n), ∀ i<holes, names i≠t.val := by
  obtain ⟨f,t,ok⟩ := fit
  refine ⟨t,fun i hi he => ?_⟩
  obtain ⟨a,b,ha,hb,eq⟩ := riseBound ok hi
  have h := ok.2.2 i hi
  change rise n _ (bottom n i) ≡ _ [ZMOD _] at h
  rw [eq,he] at h
  have e := h.dvd
  have pos : 0 < (n:ℤ)-(a:ℤ)+(b:ℤ) := by omega
  have up : (n:ℤ)-(a:ℤ)+(b:ℤ) < 2*(n:ℤ) := by omega
  change 6*((2*n:Nat):ℤ) ∣ 6*((n:ℤ)-(t.val:ℤ)+(t.val:ℤ))-6*((a:ℤ)-(b:ℤ)) at e
  have div : 2*(n:ℤ) ∣ (n:ℤ)-(a:ℤ)+(b:ℤ) := by
    apply (Int.dvd_of_mul_dvd_mul_left (by decide : (6:ℤ)≠0))
    convert e using 1 <;> push_cast <;> ring
  exact (not_le_of_gt up) (Int.le_of_dvd pos div)

def Lift (a j : Nat) : ℤ := (j:ℤ)-2*((min j (3*a+1):Nat):ℤ)

theorem liftStep (a j : Nat) :
    Lift a (j+1) = Lift a j + (if j<3*a+1 then -1 else 1) := by
  unfold Lift
  by_cases h : j<3*a+1
  · rw [ite_eq_left h,min_eq_left (by omega),min_eq_left (by omega)]
    omega
  · rw [ite_eq_right h,min_eq_right (by omega),min_eq_right (by omega)]
    omega

theorem liftFirst (a : Nat) : colVal (Lift a 0) = 0 := by
  apply Fin.ext
  simp [Lift,colVal]

theorem liftLast {n a : Nat} (ha : a<n) : Lift a (3*n) = 3*(n:ℤ)-6*(a:ℤ)-2 := by
  unfold Lift
  rw [min_eq_right (by omega)]
  omega

theorem liftColLast {n a : Nat} (ha : a<n) : colVal (Lift a (3*n)) = 1 := by
  rw [liftLast ha]
  apply Fin.ext
  simp only [colVal]
  change ((3*(n:ℤ)-6*(a:ℤ)-2)%3).toNat = 1
  omega

theorem blockNat (n i j : Nat) (hj : j<3*n+1) :
    (bottom n i+j-1)/(3*n+1) = i ∧ (bottom n i+j-1)%(3*n+1) = j := by
  have eq : bottom n i+j-1 = j+i*(3*n+1) := by unfold bottom; omega
  rw [eq,Nat.mul_comm i,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,zero_add]
  exact ⟨rfl,rfl⟩

def pairColor (n a j : Nat) (isInner : Bool) : Fin 3 :=
  colVal (Lift a j + if isInner then 0 else if j=3*n then -1 else 1)

theorem pairBottom {n a : Nat} (hn : 0<n) (side : Bool) :
    pairColor n a 0 side = if side then 0 else 1 := by
  cases side <;> (apply Fin.ext; simp [pairColor,Lift,colVal,show n≠0 by omega])

theorem pairTop {n a : Nat} (ha : a<n) (side : Bool) :
    pairColor n a (3*n) side = if side then 1 else 0 := by
  rw [pairColor,liftLast ha]
  cases side <;> apply Fin.ext <;> (simp only [colVal,ite_true,ite_false,Bool.false_eq_true]; omega)

theorem pairHoriz {n a j : Nat} : pairColor n a j false ≠ pairColor n a j true := by
  unfold pairColor
  by_cases h : j=3*n
  · simpa [h] using (stepCol (Lift a j) (-1) (Or.inr rfl)).2.symm
  · simpa [h] using (stepCol (Lift a j) 1 (Or.inl rfl)).2.symm

theorem pairVert {n a j : Nat} (ha : a<n) (hj : j<3*n) (side : Bool) :
    pairColor n a j side ≠ pairColor n a (j+1) side := by
  cases side
  · by_cases ht : j+1=3*n
    · have hp : ¬ j<3*a+1 := by omega
      have e : Lift a (j+1)+(-1) = Lift a j+1+(-1) := by rw [liftStep,ite_eq_right hp]
      rw [pairColor,pairColor]
      simp only [Bool.false_eq_true,ite_false,ite_eq_left ht,ite_eq_right (Nat.ne_of_lt hj),e]
      have h := (stepCol (Lift a j+1) (-1) (Or.inr rfl)).2
      simpa using h
    · by_cases hx : j<3*a+1
      · have e := (liftStep a j).trans (by rw [ite_eq_left hx])
        simp only [pairColor,Bool.false_eq_true,ite_false,ite_eq_right ht,ite_eq_right (Nat.ne_of_lt hj),e]
        convert (stepCol (Lift a j+1) (-1) (Or.inr rfl)).2 using 2; ring
      · have e := (liftStep a j).trans (by rw [ite_eq_right hx])
        simp only [pairColor,Bool.false_eq_true,ite_false,ite_eq_right ht,ite_eq_right (Nat.ne_of_lt hj),e]
        exact (stepCol (Lift a j+1) 1 (Or.inl rfl)).2
  · simp only [pairColor,ite_true,add_zero,liftStep a j]
    apply (stepCol (Lift a j) _ _).2
    split <;> simp

def Block (n : Nat) (a b : Nat → Nat) (x i j : Nat) : Fin 3 :=
  if x=2 then (if j=0 then 1 else 0)
  else pairColor n (if x≤1 then a i else b i) j (!(x==0 || x==4))

def Paint (n : Nat) (a b : Nat → Nat) (x y : Nat) : Fin 3 :=
  if y=0 then (if x=1 ∨ x=3 then 1 else 0)
  else Block n a b x ((y-1)/(3*n+1)) ((y-1)%(3*n+1))

theorem paintAt (n : Nat) (a b : Nat → Nat) (x i j : Nat) (hj : j<3*n+1) :
    Paint n a b x (bottom n i+j) = Block n a b x i j := by
  have ne : bottom n i+j≠0 := by unfold bottom; omega
  obtain ⟨hl,hu⟩ := blockNat n i j hj
  rw [Paint,ite_eq_right ne,hl,hu]

theorem pathLift (a h : Nat) :
    SumPath (fun j => colVal (Lift a j)) h = Lift a h := by
  induction h with
  | zero => simp [SumPath,Lift]
  | succ h ih =>
    unfold SumPath at *
    rw [Finset.sum_range_succ,ih]
    have eq : step (colVal (Lift a h)) (colVal (Lift a (h+1))) =
        (if h<3*a+1 then -1 else 1) := by
      rw [liftStep a h]
      refine (stepCol (Lift a h) _ ?_).1
      split <;> simp
    rw [eq]
    exact (liftStep a h).symm

theorem liveInterior {n holes i j : Nat} (hi : i<holes) (hj : 0<j) (hu : j<3*n) :
    ¬ live n holes 2 (bottom n i+j) := fun h => h i hi ⟨rfl,by omega,by omega⟩

theorem columnValues (n : Nat) (a b : Nat → Nat) (i j : Nat) :
    Block n a b 0 i j = pairColor n (a i) j false ∧
    Block n a b 1 i j = pairColor n (a i) j true ∧
    Block n a b 2 i j = (if j=0 then 1 else 0) ∧
    Block n a b 3 i j = pairColor n (b i) j true ∧
    Block n a b 4 i j = pairColor n (b i) j false := by simp [Block]

theorem rowBottom (n : Nat) (hn : 0<n) (a b : Nat → Nat) (i x : Nat) (hx : x≤4) :
    Block n a b x i 0 = if x=0 ∨ x=2 ∨ x=4 then 1 else 0 := by
  interval_cases x <;> simp [Block,pairBottom hn]

theorem rowTop (n : Nat) (a b : Nat → Nat) (i x : Nat) (hn : 0<n) (hx : x≤4)
    (ha : a i<n) (hb : b i<n) :
    Block n a b x i (3*n) = if x=1 ∨ x=3 then 1 else 0 := by
  interval_cases x <;> simp [Block,pairTop ha,pairTop hb,show n≠0 by omega]

theorem coordinates {n holes y : Nat} (hy : 0<y) (hY : y≤bottom n holes) :
    ∃ i ≤ holes, ∃ j≤3*n, y=bottom n i+j ∧ (i=holes → j=0) := by
  let d := 3*n+1
  let i := (y-1)/d
  let j := (y-1)%d
  have hj : j≤3*n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by dsimp [d]; omega))
  have eq : y=bottom n i+j := by
    have hs := Nat.mod_add_div (y-1) d
    change j+d*i=y-1 at hs
    unfold bottom
    rw [Nat.mul_comm i]
    change y=1+d*i+j
    omega
  have hi : i≤holes := by
    by_contra! h
    have e := bottomMono n h
    omega
  exact ⟨i,hi,j,hj,eq,fun hi => by rw [hi] at eq; omega⟩

theorem paintProper (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) :
    ∀ x ≤ 4, ∀ y ≤ bottom n holes,
      (¬live n holes x y → Paint n a b x y=0) ∧
      (live n holes x y → (x<4 → live n holes (x+1) y → Paint n a b x y ≠ Paint n a b (x+1) y) ∧
        (y<bottom n holes → live n holes x (y+1) → Paint n a b x y ≠ Paint n a b x (y+1))) := by
  intro x hx y hy
  by_cases h₀ : y=0
  · subst y
    have all : ∀ x, live n holes x 0 := by
      intro x i hi h
      omega
    refine ⟨fun h => (h (all x)).elim,fun _ => ⟨?_,?_⟩⟩
    · intro hx' _
      interval_cases x <;> simp [Paint]
    · intro _ _
      change (if 0=0 then _ else _) ≠ _
      have e : Paint n a b x 1 = Block n a b x 0 0 :=
        by simpa [bottom] using paintAt n a b x 0 0 (by omega)
      rw [e,rowBottom n hn a b 0 x hx]
      interval_cases x <;> simp
  · obtain ⟨i,hi,j,hj,rfl,hend⟩ := coordinates (by omega) hy
    have h₁ : Paint n a b x (bottom n i+j) = Block n a b x i j :=
      paintAt n a b x i j (by omega)
    have hx₁ : Paint n a b (x+1) (bottom n i+j) = Block n a b (x+1) i j :=
      paintAt n a b (x+1) i j (by omega)
    have this := columnValues n a b i j
    constructor
    · intro hd
      have xeq : x=2 := by by_contra h; exact hd (liveSide h)
      subst x
      have hj' : j≠0 := fun h => hd (liveBorders n holes i hi j (Or.inl h))
      rw [h₁,this.2.2.1,ite_eq_right hj']
    · intro hl
      constructor
      · intro hx' hl'
        rw [h₁,hx₁]
        by_cases hj₀ : j=0
        · subst j
          rw [rowBottom n hn a b i x hx,rowBottom n hn a b i (x+1) (by omega)]
          interval_cases x <;> decide
        by_cases hj₁ : j=3*n
        · have hi' : i<holes := by
            by_contra! h
            have hj' := hend (by omega)
            omega
          subst j
          rw [rowTop n a b i x hn hx (ha i hi') (hb i hi'),
            rowTop n a b i (x+1) hn (by omega) (ha i hi') (hb i hi')]
          interval_cases x <;> decide
        have hi' : i<holes := by by_contra! h; exact hj₀ (hend (by omega))
        have no := liveInterior (n := n) hi' (by omega : 0<j) (by omega : j<3*n)
        interval_cases x
        · exact pairHoriz
        · exact (no hl').elim
        · exact (no hl).elim
        · exact pairHoriz.symm
      · intro below liveNext
        have hi' : i<holes := by
          by_contra! h
          have eq : i=holes := by omega
          have jz := hend eq
          rw [eq,jz,Nat.add_zero] at below
          omega
        by_cases hj₁ : j=3*n
        · have eq : bottom n i+j+1 = bottom n (i+1)+0 := by rw [hj₁,bottomSucc,Nat.add_zero]
          rw [h₁,eq,paintAt n a b x (i+1) 0 (by omega),hj₁,
            rowTop n a b i x hn hx (ha i hi') (hb i hi'),rowBottom n hn a b (i+1) x hx]
          interval_cases x <;> decide
        have h₂ : Paint n a b x (bottom n i+j+1) = Block n a b x i (j+1) := by
          rw [Nat.add_assoc]
          exact paintAt n a b x i (j+1) (by omega)
        rw [h₁,h₂]
        have no : ¬ (x=2) := by
          intro e
          subst x
          by_cases h : j=0
          · have bad := liveInterior (n := n) hi' (j := j+1) (by omega) (by omega)
            exact bad (Nat.add_assoc (bottom n i) j 1 ▸ liveNext)
          · exact liveInterior (n := n) hi' (by omega : 0<j) (by omega : j<3*n) hl
        have aa := ha i hi'
        have bb := hb i hi'
        interval_cases x
        · exact pairVert aa (by omega) false
        · exact pairVert aa (by omega) true
        · exact (no rfl).elim
        · exact pairVert bb (by omega) true
        · exact pairVert bb (by omega) false

theorem residuePick (n : Nat) (hn : 0<n) {v t : Nat} (hv : v<2*n) (ht : t<2*n) (ne : v≠t) :
    ∃ a b : Nat, a<n ∧ b<n ∧
      6*((a:ℤ)-(b:ℤ)) ≡ 6*((n:ℤ)-(v:ℤ)+(t:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)] := by
  let N := 2*(n:ℤ)
  let u := (n:ℤ)-(v:ℤ)+(t:ℤ)
  let d := u%N
  have poss : - (n:ℤ) < u ∧ u < 3*(n:ℤ) := by dsimp [u]; omega
  have hN : 0<N := by dsimp [N]; omega
  have hd : 0≤d ∧ d<N :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hN⟩
  have he : u ≡ d [ZMOD N] := by simp only [Int.ModEq,d,Int.emod_emod]
  have mid : d ≠ (n:ℤ) := by
    intro eq
    rw [eq] at he
    have h := he.dvd
    have hlt : |(n:ℤ)-u| < N := by dsimp [u,N]; rw [abs_lt]; omega
    have hz : (n:ℤ)-u=0 := Int.eq_zero_of_abs_lt_dvd h hlt
    dsimp [u] at hz
    omega
  by_cases h : d < (n:ℤ)
  · refine ⟨d.toNat,0,by omega,hn,?_⟩
    have eq : (d.toNat:ℤ)-(0:Nat) = d := by omega
    rw [eq]
    simpa [N,u,Nat.cast_mul] using he.symm.mul_left' (c := 6)
  · refine ⟨0,(N-d).toNat,hn,by dsimp [N] at *; omega,?_⟩
    have eq : ((0:Nat):ℤ)-((N-d).toNat:ℤ) = d-N := by omega
    rw [eq]
    have hm : d-N ≡ d [ZMOD N] := by
      unfold Int.ModEq
      rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]
    simpa [N,u,Nat.cast_mul] using (hm.trans he.symm).mul_left' (c := 6)

theorem paintAnchors (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) :
    ∀ x ≤ 4, x ≠ 2 →
      let bot : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let top : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      Paint n a b x 0=top ∧ Paint n a b x (bottom n holes)=bot ∧
        ∀ i < holes, Paint n a b x (bottom n i)=bot ∧ Paint n a b x (bottom n i+3*n)=top := by
  intro x hx ne
  dsimp only
  have f₁ (i : Nat) : Paint n a b x (bottom n i) = if x=0 ∨ x=4 then 1 else 0 := by
    have e := paintAt n a b x i 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e,rowBottom n hn a b i x hx]
    simp [ne]
  have f₂ (i : Nat) (hi : i<holes) :
      Paint n a b x (bottom n i+3*n)=if x=0 ∨ x=4 then 0 else 1 := by
    rw [paintAt n a b x i (3*n) (by omega),rowTop n a b i x hn hx (ha i hi) (hb i hi)]
    interval_cases x <;> simp_all
  refine ⟨?_,f₁ holes,fun i hi => ⟨f₁ i,f₂ i hi⟩⟩
  interval_cases x <;> simp_all [Paint]

theorem paintRise (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) {i : Nat} (hi : i<holes) :
    rise n (Paint n a b) (bottom n i) = 6*((a i:ℤ)-(b i:ℤ)) := by
  let c := Paint n a b
  let y := bottom n i
  let h := 3*n
  have lv (x j : Nat) (ht : j≤3*n) : c x (y+j)=Block n a b x i j :=
    paintAt n a b x i j (by omega)
  have hl (j : Nat) (hj : j≤3*n) : c 1 (y+j) = colVal (Lift (a i) j) := by
    rw [lv 1 j hj]
    simp [Block,pairColor]
  have hr (j : Nat) (hj : j≤3*n) : c 3 (y+j) = colVal (Lift (b i) j) := by
    rw [lv 3 j hj]
    simp [Block,pairColor]
  have left : (∑ j ∈ Finset.range h, step (c 1 (y+j)) (c 1 (y+j+1))) = Lift (a i) h := by
    rw [← pathLift (a i) h]
    unfold SumPath
    apply Finset.sum_congr rfl
    intro j hj
    rw [hl j (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega),
      Nat.add_assoc,hl (j+1) (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega)]
  have right : (∑ j ∈ Finset.range h, step (c 3 (y+j)) (c 3 (y+j+1))) = Lift (b i) h := by
    rw [← pathLift (b i) h]
    unfold SumPath
    apply Finset.sum_congr rfl
    intro j hj
    rw [hr j (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega),
      Nat.add_assoc,hr (j+1) (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega)]
  have bot (x : Nat) (hx : x≤4) : c x y=if x=0 ∨ x=2 ∨ x=4 then 1 else 0 := by
    have e := lv x 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e,rowBottom n hn a b i x hx]
  have top (x : Nat) (hx : x≤4) : c x (y+h)=if x=1 ∨ x=3 then 1 else 0 := by
    rw [lv x h (by rfl),rowTop n a b i x hn hx (ha i hi) (hb i hi)]
  have cancel :
      (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
        step (c (1+x) (y+h)) (c (2+x) (y+h)))) = 0 := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    change (step (c 1 y) (c 2 y) - step (c 1 (y+h)) (c 2 (y+h))) +
      (step (c 2 y) (c 3 y) - step (c 2 (y+h)) (c 3 (y+h))) = 0
    rw [bot 1 (by decide),bot 2 (by decide),bot 3 (by decide),
      top 1 (by decide),top 2 (by decide),top 3 (by decide)]
    decide
  change rise n c y = _
  rw [rise,RiseWith,cancel,zero_add,Finset.sum_sub_distrib,left,right,liftLast (ha i hi),liftLast (hb i hi)]
  ring

theorem goodRestrict {n holes : Nat} {names : Nat → Nat} {t : Nat} {c f : Coloring}
    (eq : ∀ x≤4, ∀ y≤bottom n holes, f x y = c x y)
    (h : Good n holes names c t) : Good n holes names f t := by
  have rs (i : Nat) (hi : i<holes) : rise n f (bottom n i) = rise n c (bottom n i) := by
    have bound := bandY (n := n) hi
    unfold rise RiseWith
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      have h := Finset.mem_range.mp hx
      rw [eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega),
        eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega)]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega),
        eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hn,hs⟩ := h.1 x hx y hy
    refine ⟨fun g => (eq x hx y hy).trans (hn g),fun g => ⟨?_,?_⟩⟩
    · intro h₁ h₂
      rw [eq x hx y hy,eq (x+1) (by omega) y hy]
      exact (hs g).1 h₁ h₂
    · intro h₁ h₂
      rw [eq x hx y hy,eq x hx (y+1) (by omega)]
      exact (hs g).2 h₁ h₂
  · intro x hx he
    obtain ⟨h₁,h₂,hh⟩ := h.2.1 x hx he
    refine ⟨(eq x hx 0 (by omega)).trans h₁,(eq x hx _ le_rfl).trans h₂,?_⟩
    intro i hi
    have hp := bandY (n := n) hi
    exact ⟨(eq x hx _ (by omega)).trans (hh i hi).1,(eq x hx _ (by omega)).trans (hh i hi).2⟩
  · intro i hi
    change rise n f (bottom n i) ≡ _ [ZMOD _]
    rw [rs i hi]
    exact h.2.2 i hi

theorem omitFit {n holes : Nat} (hn : 0<n) (names : Nat → Nat)
    (hname : ∀ i<holes, names i<2*n)
    (hmiss : ∃ t : Fin (2*n), ∀ i<holes, names i≠t.val) : Fits n holes names := by
  classical
  obtain ⟨t,ht⟩ := hmiss
  have picks (i : Nat) : ∃ a b : Nat, i<holes →
      a<n ∧ b<n ∧
        6*((a:ℤ)-(b:ℤ)) ≡ 6*((n:ℤ)-(names i:ℤ)+(t.val:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)] := by
    by_cases h : i<holes
    · obtain ⟨a,b,ha,hb,e⟩ := residuePick n hn (hname i h) t.isLt (ht i h)
      exact ⟨a,b,fun _ => ⟨ha,hb,e⟩⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose a b good using picks
  have ha (i : Nat) (hi : i<holes) : a i<n := (good i hi).1
  have hb (i : Nat) (hi : i<holes) : b i<n := (good i hi).2.1
  let c := Paint n a b
  have gg : Good n holes names c t.val := by
    refine ⟨paintProper n holes hn a b ha hb,paintAnchors n holes hn a b ha hb,?_⟩
    intro i hi
    change rise n c (bottom n i) ≡ _ [ZMOD _]
    rw [paintRise n holes hn a b ha hb hi]
    exact (good i hi).2.2
  let f (x : Fin 5) (y : Fin (bottom n holes+1)) : Fin 3 := c x.val y.val
  refine ⟨f,t,goodRestrict ?_ gg⟩
  intro x hx y hy
  change c (x%5) (y%(bottom n holes+1)) = _
  rw [Nat.mod_eq_of_lt (by omega : x<5), Nat.mod_eq_of_lt (by omega : y<bottom n holes+1)]

abbrev Word (p : Nat) := Fin p → Fin p

def Target {p : Nat} (E : Fin p → Fin p → Prop) (x : Word p) : Prop :=
  ∀ i, x (x i)=i ∧ (x i=i ∨ E i (x i))

def WordFits {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : Prop :=
  Fits n (2*n) (fun i => (x (Fin.ofNat (2*n) i)).val)

noncomputable def PostedFits {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let steps := fun (a b : Fin 3) => if (a.val+1)%3 = b.val then (1:ℤ) else -1
  let bot := fun j : Nat => if j=0 ∨ j=4 then (1:Fin 3) else 0
  let top := fun j : Nat => if j=0 ∨ j=4 then (0:Fin 3) else 1
  ∃ (f : Fin 5 → Fin (bottom n (2*n)+1) → Fin 3) (t : Fin (2*n)),
    GoodWith steps bot top n (2*n) (fun i => (x (Fin.ofNat (2*n) i)).val)
      (fun a b => f (Fin.ofNat 5 a) (Fin.ofNat (bottom n (2*n)+1) b)) t.val

theorem iteInstances {A : Type} (P : Prop) (a b : Decidable P) (x y : A) :
    @ite _ P a x y = @ite _ P b x y :=
  congrArg (fun d => @ite _ P d x y) (Subsingleton.elim _ _)

theorem postedFitEq {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : PostedFits x = WordFits x := by
  unfold PostedFits WordFits Fits Good
  dsimp only
  apply congrArg Exists
  funext f
  apply congrArg Exists
  funext t
  congr 1
  · funext a b
    exact iteInstances _ _ _ _ _
  · funext j
    exact iteInstances _ _ _ _ _
  · funext j
    exact iteInstances _ _ _ _ _

theorem wordFitsIff {n : Nat} [NeZero (2*n)] (hn : 0<n) (x : Word (2*n)) :
    WordFits x ↔ ¬Function.Injective x := by
  have existsSym : (∃ t : Fin (2*n), ∀ i<2*n, (x (Fin.ofNat (2*n) i)).val≠t.val) ↔
      ¬Function.Surjective x := by
    classical
    constructor
    · rintro ⟨t,ht⟩ h
      obtain ⟨i,hi⟩ := h t
      have e : Fin.ofNat (2*n) i.val = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ht i.val i.isLt (by rw [e,hi])
    · intro h
      unfold Function.Surjective at h
      push Not at h
      obtain ⟨t,ht⟩ := h
      exact ⟨t,fun i _ e => ht _ (Fin.ext e)⟩
  rw [Finite.injective_iff_surjective,← existsSym]
  constructor
  · exact fitsOmit
  · apply omitFit hn
    exact fun _ _ => Fin.isLt _

def Run {p q : Nat} (pos : Nat → Fin p) (stepAt : Nat → Fin q → Fin p → Fin q)
    (start : Fin q) (x : Word p) (i : Nat) : Fin q :=
  (List.range i).foldl (fun u j => stepAt j u (x (pos j))) start

theorem prefixNext {p q : Nat} (pos : Nat → Fin p) (stepAt : Nat → Fin q → Fin p → Fin q)
    (start : Fin q) (x : Word p) (i : Nat) :
    Run pos stepAt start x (i+1) = stepAt i (Run pos stepAt start x i) (x (pos i)) := by
  rw [Run,Run,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem samePrefix {p q : Nat} (pos : Nat → Fin p) (stepAt : Nat → Fin q → Fin p → Fin q)
    (start : Fin q) {x y : Word p} {lo hi : Nat} (range : lo≤hi)
    (hx : Run pos stepAt start x lo = Run pos stepAt start y lo)
    (hs : ∀ (i : Nat), lo ≤ i → i < hi → x (pos i)=y (pos i)) :
    Run pos stepAt start x hi = Run pos stepAt start y hi := by
  induction hi,range using Nat.le_induction with
  | base => exact hx
  | succ k h ih =>
    rw [prefixNext,prefixNext,ih (fun i ha hb => hs i ha (by omega)),hs k h (by omega)]

def Reads {p : Nat} (q len : Nat) (pos : Nat → Fin p) (D : Word p → Prop) : Prop :=
  ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
    ∀ x, D x ↔ reject (Run pos stepAt start x len)

noncomputable def Listed {p : Nat} (len : Nat) (pos : Nat → Fin p) (bank : List (Fin p)) :
    List Nat := (List.range len).filter (fun j => decide (pos j ∈ bank))

theorem listedMap {p : Nat} (len : Nat) (pos : Nat → Fin p) (bank : List (Fin p)) :
    (Listed len pos bank).map pos =
      (((List.range len).map pos).filter (fun v => decide (v ∈ bank))) := by
  classical
  rw [List.filter_map]
  rfl

theorem normalizeFilter {p : Nat} (l bank : List (Fin p)) (d : DecidablePred (fun v => v∈bank)) :
    l.filter (fun v => @decide (v∈bank) (d v)) =
      l.filter (fun v => @decide (v∈bank) (List.instDecidableMemOfLawfulBEq _ _)) := by
  apply congrArg (fun f => l.filter f)
  funext v
  exact congrArg (fun a => @decide (v∈bank) a) (Subsingleton.elim _ _)

theorem uniquePosition {p : Nat} (bank : List (Fin p)) (nd : bank.Nodup)
    {len : Nat} {pos : Nat → Fin p} (follow : (Listed len pos bank).map pos=bank)
    {v : Fin p} (hv : v∈bank) :
    ∃ i < len, pos i=v ∧ (∀ j < len, pos j=v → j=i) ∧
      (v∈bank.drop 1 → ∃ j < i, pos j≠v ∧ pos j∈bank) := by
  let l := Listed len pos bank
  have mn : (l.map pos).Nodup := follow ▸ nd
  have hpair : l.Pairwise (· < ·) := by
    unfold l Listed
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have lmem (j : Nat) : j∈l ↔ j<len ∧ pos j∈bank := by
    simp [l,Listed]
  have mv : v∈l.map pos := follow.symm ▸ hv
  obtain ⟨i,il,ie⟩ := List.mem_map.mp mv
  have ij : i<len := (lmem i).mp il |>.1
  have uniqu (j : Nat) (hj : j<len) (he : pos j=v) : j=i := by
    have jl : j∈l := (lmem j).mpr ⟨hj,he.symm ▸ hv⟩
    obtain ⟨a,ha,ej⟩ := List.mem_iff_getElem.mp jl
    obtain ⟨b,hb,ei⟩ := List.mem_iff_getElem.mp il
    have ha' : a<(l.map pos).length := by simpa using ha
    have hb' : b<(l.map pos).length := by simpa using hb
    have ee : (l.map pos)[a]'ha' = (l.map pos)[b]'hb' := by
      simp only [List.getElem_map,ej,ei,he,ie]
    have ab : a=b := congrArg Fin.val
      ((List.nodup_iff_injective_get.mp mn) (show (l.map pos).get ⟨a,ha'⟩ = _ from ee))
    subst b
    exact ej.symm.trans ei
  refine ⟨i,ij,ie,uniqu,?_⟩
  intro later
  have lh : 0<l.length := List.length_pos_of_mem il
  let j := l[0]
  have jmem : j∈l := List.getElem_mem lh
  have jlt := ((lmem j).mp jmem).1
  have jnv : pos j ≠ v := by
    intro e
    have heads : bank[0]? = some v := by rw [← follow,List.getElem?_map,List.getElem?_eq_getElem lh]; simp [j,e]
    cases bank with
    | nil => simp at hv
    | cons h t =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at heads
      have ht : v∈t := by simpa using later
      exact (List.nodup_cons.mp nd).1 (heads ▸ ht)
  obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp il
  have kp : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    exact jnv (by change pos l[0] = v; rw [hget,ie])
  have hlt : l[0] < l[k] :=
    hpair.rel_get_of_lt (a := ⟨0,lh⟩) (b := ⟨k,hk⟩) kp
  rw [hget] at hlt
  exact ⟨j, hlt, jnv, ((lmem j).mp jmem).2⟩

def replaceAt {p : Nat} (x : Word p) (v a : Fin p) : Word p := Function.update x v a

theorem replaceHere {p : Nat} (x : Word p) (v a : Fin p) : replaceAt x v a v=a := by
  simp [replaceAt]

theorem replaceAway {p : Nat} (x : Word p) (v a u : Fin p) (ne : u≠v) :
    replaceAt x v a u=x u := by simp [replaceAt,ne]

noncomputable def Neighbors {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) : Finset (Fin p) :=
  letI : ∀ z : Prop, Decidable z := Classical.propDecidable
  Finset.univ.filter (E v)

theorem neighborMem {p : Nat} {E : Fin p → Fin p → Prop} {v u : Fin p} :
    u∈Neighbors E v ↔ E v u := by simp [Neighbors]

noncomputable def Syms {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) : Finset (Fin p) :=
  insert v (Neighbors E v)

theorem symSize {p : Nat} (E : Fin p → Fin p → Prop) (irr : ∀ v, ¬E v v)
    (v : Fin p) : (Syms E v).card=(Neighbors E v).card+1 := by
  exact Finset.card_insert_of_notMem (fun h => irr v (neighborMem.mp h))

theorem symSwap {p : Nat} (E : Fin p → Fin p → Prop) (sym : ∀ v w, E v w ↔ E w v)
    {v a : Fin p} (ha : a∈Syms E v) :
    Target E (Equiv.swap v a) ∧ (Equiv.swap v a) v=a := by
  constructor
  · intro j
    refine ⟨Equiv.swap_apply_self _ _ _,?_⟩
    by_cases h : j=v
    · subst j
      rw [Equiv.swap_apply_left]
      simpa only [Syms,Finset.mem_insert,neighborMem] using ha
    by_cases e : j=a
    · subst j
      rw [Equiv.swap_apply_right]
      exact Or.inr ((sym v a).mp ((Finset.mem_insert.mp ha).resolve_left h |> neighborMem.mp))
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne h e)
  · exact Equiv.swap_apply_left _ _

noncomputable def Single {p q : Nat} (f : Fin q → Fin p → Fin q) : Finset (Fin q × Fin q) :=
  letI : ∀ z : Prop, Decidable z := Classical.propDecidable
  Finset.univ.filter (fun z => ∃ a : Fin p, ∀ b, f z.1 b=z.2 ↔ b=a)

theorem singleMem {p q : Nat} {f : Fin q → Fin p → Fin q} {z : Fin q × Fin q} :
    z∈Single f ↔ ∃ a, ∀ b, f z.1 b=z.2 ↔ b=a := by simp [Single]

theorem sumRows {q : Nat} (ids : Finset (Fin q)) (S : Finset (Fin q × Fin q))
    (sub : ∀ a b, (a,b)∈S → a∈ids)
    (miss : ∀ a∈ids, ∃ b, (a,b)∉S) :
    S.card ≤ ids.card*(q-1) := by
  classical
  let R (a : Fin q) := (Finset.univ : Finset (Fin q)).filter (fun b => (a,b)∈S)
  have bound (a : Fin q) (ha : a∈ids) : (R a).card ≤ q-1 := by
    obtain ⟨b,hb⟩ := miss a ha
    have hm : b∉R a := fun h => hb (Finset.mem_filter.mp h).2
    have hlt : (R a).card < (Finset.univ : Finset (Fin q)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _,fun he => hm (he.symm ▸ Finset.mem_univ _)⟩)
    simp only [Finset.card_univ,Fintype.card_fin] at hlt
    omega
  let R' (a : Fin q) := (R a).image (fun b => (a,b))
  have sub' : S⊆ids.biUnion R' := by
    rintro ⟨a,b⟩ h
    exact Finset.mem_biUnion.mpr ⟨a,sub a b h,Finset.mem_image.mpr
      ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
  calc
    _ ≤ (ids.biUnion R').card := Finset.card_le_card sub'
    _ ≤ ∑ a ∈ ids, (R' a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ids, (q-1) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.card_image_le.trans (bound a ha)
    _ = _ := by simp

theorem repeated {p q : Nat} (hp : q<p) (f : Fin q → Fin p → Fin q)
    (a : Fin q) : ∃ b, (∃ x, f a x=b) ∧ (a,b)∉Single f := by
  classical
  have hn : ¬Function.Injective (f a) := by
    intro inj
    have he := Fintype.card_le_of_injective (f a) inj
    exact (not_le_of_gt hp) (by simpa using he)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  refine ⟨f a x,⟨x,rfl⟩,?_⟩
  intro h
  obtain ⟨t,ht⟩ := singleMem.mp h
  exact ne (((ht x).mp rfl).trans (((ht y).mp hxy.symm).symm))

theorem tableBound {p q : Nat} (hp : q<p)
    (f : Fin q → Fin p → Fin q) (S : Finset (Fin q × Fin q)) (hs : S⊆Single f) :
    S.card ≤ q*(q-1) := by
  have e := sumRows (Finset.univ : Finset (Fin q)) S
    (fun _ _ _ => Finset.mem_univ _) (fun a _ => by
      obtain ⟨b,_,h⟩ := repeated hp f a
      exact ⟨b,fun h' => h (hs h')⟩)
  simpa using e

theorem laterTable {p q : Nat} (hq : 3≤q) (hp : q<p)
    (f : Fin q → Fin p → Fin q) (S : Finset (Fin q × Fin q)) (hs : S⊆Single f)
    (dead : ∀ a b, (a,b)∈S → ∃ c, ∀ t, f c t≠b) :
    S.card ≤ (q-1)^2 := by
  classical
  let C := S.image Prod.snd
  have d (b : Fin q) (hb : b∈C) : ∃ c, ∀ t, f c t≠b := by
    obtain ⟨⟨a,b'⟩,he,hb'⟩ := Finset.mem_image.mp hb
    exact hb' ▸ dead a b' he
  by_cases h : C.card≤q-1
  · let T := S.image (fun z => (z.2,z.1))
    have tc : T.card=S.card := Finset.card_image_of_injective _ Prod.swap_injective
    have sub (a b : Fin q) (hc : (a,b)∈T) : a∈C := by
      obtain ⟨⟨u,v⟩,hm,e⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image.mpr ⟨(u,v),hm,congrArg Prod.fst e⟩
    have no (a : Fin q) (ha : a∈C) : ∃ b, (a,b)∉T := by
      obtain ⟨b,hb⟩ := d a ha
      refine ⟨b,fun h' => ?_⟩
      obtain ⟨⟨u,v⟩,hu,e⟩ := Finset.mem_image.mp h'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨j,hh⟩ := singleMem.mp (hs hu)
      exact hb j ((hh j).mpr rfl)
    have le := sumRows C T sub no
    rw [tc] at le
    rw [pow_two]
    exact le.trans (Nat.mul_le_mul_right _ h)
  · have eq : C=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    let m (b : Fin q) := (d b (eq.symm ▸ Finset.mem_univ b)).choose
    have mm (b : Fin q) (t : Fin p) : f (m b) t≠b :=
      (d b (eq.symm ▸ Finset.mem_univ b)).choose_spec t
    let U : Finset (Fin q × Fin q) := Finset.univ.image (fun b => (m b,b))
    have uc : U.card=q := by
      rw [Finset.card_image_of_injective _ (fun x y e => congrArg Prod.snd e)]
      simp
    have sd : Disjoint S U := by
      refine Finset.disjoint_left.mpr ?_
      intro z zs zu
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp zu
      obtain ⟨t,ht⟩ := singleMem.mp (hs zs)
      exact mm b t ((ht t).mpr rfl)
    have z := sumRows (Finset.univ : Finset (Fin q)) (S∪U) (fun _ _ _ => Finset.mem_univ _)
      (fun a _ => by
        obtain ⟨b,⟨t,ht⟩,hb⟩ := repeated hp f a
        refine ⟨b,fun hn => ?_⟩
        rcases Finset.mem_union.mp hn with hn | hn
        · exact hb (hs hn)
        · obtain ⟨j,_,e⟩ := Finset.mem_image.mp hn
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          exact mm j t ht)
    simp only [Finset.card_union_of_disjoint sd,uc,Finset.card_univ,Fintype.card_fin] at z
    have qpos : 0<q-1 := by omega
    have bal : q*(q-1)+1=(q-1)^2+q := by
      have e : q=q-1+1 := by omega
      calc
        _ = (q-1+1)*(q-1)+1 := by nth_rw 1 [e]
        _ = (q-1)^2+(q-1+1) := by ring
        _ = _ := by rw [← e]
    omega

theorem runLower {p q len : Nat} {pos : Nat → Fin p} (E : Fin p → Fin p → Prop)
    (irr : ∀ v, ¬E v v) (sym : ∀ v w, E v w ↔ E w v) (hq : 3≤q)
    (bank : List (Fin p)) (nd : bank.Nodup) (follow : (Listed len pos bank).map pos=bank)
    (D : Word p → Prop) (read : Reads q len pos D)
    (valid : ∀ x, Target E x → D x) (noDup : ∀ x, D x → Function.Injective x) :
    (∀ v∈bank, (Neighbors E v).card+1 ≤ q*(q-1)) ∧
      ∀ v∈bank.drop 1, (Neighbors E v).card+1 ≤ (q-1)^2 := by
  classical
  by_cases hp : p≤q
  · have c₁ : q≤q*(q-1) := by nlinarith [show 1≤q-1 by omega]
    have c₂ : q≤(q-1)^2 := by
      have h := Nat.mul_le_mul_right (q-1) (show 2≤q-1 by omega)
      rw [← pow_two, Nat.mul_comm 2] at h
      omega
    have c₀ (v : Fin p) : (Neighbors E v).card+1 ≤ p := by
      rw [← symSize E irr v]
      simpa using Finset.card_le_univ (Syms E v)
    exact ⟨fun v _ => (c₀ v).trans (hp.trans c₁),fun v _ => (c₀ v).trans (hp.trans c₂)⟩
  have hp := lt_of_not_ge hp
  obtain ⟨s,step,reject,spec⟩ := read
  have helper (v : Fin p) (hv : v∈bank) :
      (Neighbors E v).card+1 ≤ q*(q-1) ∧
        (v∈bank.drop 1 → (Neighbors E v).card+1 ≤ (q-1)^2) := by
    obtain ⟨i,hi,atV,uniq,earlier⟩ := uniquePosition bank nd follow hv
    let m (j : Fin p) : Word p := Equiv.swap v j
    let row (j : Fin p) := Run pos step s (m j) i
    let out (j : Fin p) := step i (row j) j
    have good (j : Fin p) (hj : j∈Syms E v) : D (m j) := valid _ (symSwap E sym hj).1
    have outEq (j : Fin p) : Run pos step s (m j) (i+1) = out j := by
      rw [prefixNext,atV]
      exact congrArg (step i (row j)) (Equiv.swap_apply_left _ _)
    have fixed {x y : Word p} (j : Fin p)
        (eq : ∀ u, u≠v → u≠j → x u=y u)
        (prior : ∀ a < len, pos a=j → a < i)
        (he : Run pos step s x (i+1) = Run pos step s y (i+1)) :
        Run pos step s x len = Run pos step s y len := by
      apply samePrefix pos step s (by omega) he
      intro t ht hb
      exact eq _ (fun h => by have := uniq t hb h; omega) (fun h => by have := prior t hb h; omega)
    have one (j : Fin p) (hj : j∈Syms E v) (a : Fin p) :
        step i (row j) a = out j ↔ a=j := by
      constructor
      · intro same
        by_contra ne
        let x := m j
        let y := replaceAt x v a
        have b : Run pos step s y i = row j := by
          apply samePrefix pos step s (lo := 0) (x := y) (y := x) (by omega) rfl
          intro k _ hki
          exact replaceAway _ _ _ _ (fun h => by have := uniq k (by omega) h; omega)
        have nb : Run pos step s y (i+1) = out j := by
          rw [prefixNext,b,atV]
          change step i (row j) (replaceAt x v a v) = _
          rw [replaceHere,same]
        have final := samePrefix pos step s (by omega : i+1≤len) (nb.trans (outEq j).symm)
          (fun k hk hkl => replaceAway _ _ _ _ (fun e => by have := uniq k hkl e; omega))
        have yd : D y := (spec y).mpr (final.symm ▸ (spec x).mp (good j hj))
        have inj := noDup y yd
        have ha : x v=j := Equiv.swap_apply_left _ _
        obtain ⟨u,eu⟩ := (Equiv.swap v j).surjective a
        have hne : u≠v := by
          intro e
          apply ne
          change x u=a at eu
          rwa [e,ha,eq_comm] at eu
        have eq : y v=y u := by
          change replaceAt x v a v = replaceAt x v a u
          rw [replaceHere,replaceAway _ _ _ _ hne]
          exact eu.symm
        exact hne (inj eq).symm
      · rintro rfl
        rfl
    let image (j : Fin p) := (row j,out j)
    let S := (Syms E v).image image
    have sz : S.card=(Neighbors E v).card+1 := by
      rw [← symSize E irr v]
      apply Finset.card_image_of_injOn
      intro a ha b hb eq
      have e₁ := congrArg Prod.fst eq
      have e₂ := congrArg Prod.snd eq
      change row a = row b at e₁
      change out a = out b at e₂
      exact (one b hb a).mp (by rw [← e₁,← e₂])
    have sub : S⊆Single (step i) := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact singleMem.mpr ⟨j,one j hj⟩
    have basic := tableBound hp (step i) S sub
    rw [sz] at basic
    refine ⟨basic,fun hv' => ?_⟩
    obtain ⟨j,hji,hjv,hjb⟩ := earlier hv'
    let u := pos j
    obtain ⟨_j,hlo,he,huniq,hr⟩ := uniquePosition bank nd follow hjb
    have only (k : Nat) (hk : k<len) (hk' : pos k=u) : k=j :=
      (huniq k hk hk').trans ((huniq j (by omega) rfl).symm)
    have third : ∃ w : Fin p, w≠u ∧ w≠v := by
      by_contra! h
      have sub : (Finset.univ : Finset (Fin p)) ⊆ {u,v} := by
        intro z _
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact em (z=u) |>.elim Or.inl (fun ne => Or.inr (h z ne))
      have ca := Finset.card_le_card sub
      have cb : ({u,v} : Finset (Fin p)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      simp only [Finset.card_univ,Fintype.card_fin] at ca
      omega
    obtain ⟨w,wu,wv⟩ := third
    have dead a b (hab : (a,b)∈S) : ∃ c, ∀ t, step i c t≠b := by
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hab
      have eb : out z=b := congrArg Prod.snd eq
      let x := m z
      let y := replaceAt x u (x w)
      refine ⟨Run pos step s y i,fun t ht => ?_⟩
      let yy := replaceAt y v t
      have st : Run pos step s yy i = Run pos step s y i := by
        apply samePrefix pos step s (lo := 0) (x := yy) (y := y) (by omega) rfl
        intro k _ hk
        exact replaceAway _ _ _ _ (fun h => by have := uniq k (by omega) h; omega)
      have endEq : Run pos step s yy (i+1) = Run pos step s x (i+1) := by
        rw [prefixNext,st,atV,outEq z,eb]
        change step i (Run pos step s y i) (replaceAt y v t v) = _
        rw [replaceHere,ht]
      have final := fixed u (x := yy) (y := x)
        (fun a av au => (replaceAway _ _ _ _ av).trans (replaceAway _ _ _ _ au))
        (fun k hk e => by rw [only k hk e]; exact hji) endEq
      have hD : D yy := (spec yy).mpr (final.symm ▸ (spec x).mp (good z hz))
      have ne : yy u=yy w := by
        change replaceAt y v t u = replaceAt y v t w
        rw [replaceAway _ _ _ _ hjv,replaceAway _ _ _ _ wv]
        change replaceAt x u (x w) u = replaceAt x u (x w) w
        rw [replaceHere,replaceAway _ _ _ _ wu]
      exact wu ((noDup _ hD) ne).symm
    have result := laterTable hq hp (step i) S sub dead
    rwa [sz] at result
  exact ⟨fun v hv => (helper v hv).1,fun v hv => (helper v (List.mem_of_mem_drop hv)).2 hv⟩

section Programs

variable {p q : Nat}

inductive Op (p q : Nat) where
  | changeState (f : Fin q → Fin q)
  | read (v : Fin p) (f : Fin q → Fin p → Fin q)

def applyOp (x : Word p) : Op p q → Fin q → Fin q
  | .changeState f => f
  | .read v f => fun s => f s (x v)

def Exec (x : Word p) (P : List (Op p q)) (s : Fin q) : Fin q :=
  P.foldl (fun u op => applyOp x op u) s

theorem execAppend (x : Word p) (P R : List (Op p q)) (s : Fin q) :
    Exec x (P++R) s=Exec x R (Exec x P s) := List.foldl_append

def Trace (P : List (Op p q)) : List (Fin p) :=
  P.filterMap (fun x => match x with | .changeState _ => none | .read v _ => some v)

theorem traceAppend (P R : List (Op p q)) : Trace (P++R)=Trace P++Trace R :=
  List.filterMap_append

theorem execTick (x : Word p) (f : Fin q → Fin q) (s : Fin q) :
    Exec x [.changeState f] s=f s := rfl

theorem execRead (x : Word p) (v : Fin p) (f : Fin q → Fin p → Fin q) (s : Fin q) :
    Exec x [.read v f] s=f s (x v) := rfl

theorem traceTick (f : Fin q → Fin q) : Trace [Op.changeState (p := p) f] = [] := rfl

theorem traceRead (v : Fin p) (f : Fin q → Fin p → Fin q) : Trace [Op.read v f] = [v] := rfl

abbrev ReadOp (p q : Nat) := Fin p × (Fin q → Fin p → Fin q)

def RunRead (x : Word p) (P : List (ReadOp p q)) (s : Fin q) : Fin q :=
  P.foldl (fun u t => t.2 u (x t.1)) s

def compile : List (Op p q) → List (ReadOp p q) × (Fin q → Fin q)
  | [] => ([],id)
  | .read v f :: xs =>
    let c := compile xs
    ((v,f)::c.1,c.2)
  | .changeState f :: xs =>
    let c := compile xs
    match c.1 with
    | [] => ([],c.2 ∘ f)
    | (v,g)::ys => ((v,fun s => g (f s))::ys,c.2)

theorem compileSound (P : List (Op p q)) :
    ((compile P).1.map Prod.fst = Trace P) ∧
      ∀ x s, (compile P).2 (RunRead x (compile P).1 s)=Exec x P s := by
  induction P with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons a xs ih =>
    cases a with
    | read v f =>
      refine ⟨?_,fun x s => ih.2 x (f s (x v))⟩
      change v::(compile xs).1.map Prod.fst = v::Trace xs
      rw [ih.1]
    | changeState f =>
      cases h : (compile xs).1 with
      | nil =>
        simp only [compile,h,Trace,List.filterMap_cons_none,List.map_nil]
        refine ⟨by simpa only [h,List.map_nil,Trace] using ih.1,fun x s => ?_⟩
        have hh := ih.2 x (f s)
        rw [h] at hh
        exact hh
      | cons a ys =>
        obtain ⟨v,g⟩ := a
        simp only [compile,h,Trace,List.filterMap_cons_none,List.map_cons]
        refine ⟨by simpa only [h,List.map_cons,Trace] using ih.1,fun x s => ?_⟩
        have hh := ih.2 x (f s)
        rw [h] at hh
        exact hh

theorem listIdx {A : Type} (P : List A) (d : A) :
    (List.range P.length).map (fun i => (P[i]?).getD d) = P := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hk]

theorem portable (P : List (Op p q)) (start : Fin q) (acc : Fin q → Prop)
    (d : Fin p) :
    ∃ (len : Nat) (pos : Nat → Fin p),
      (List.range len).map pos = Trace P ∧ len=(Trace P).length ∧
        Reads q len pos (fun x => acc (Exec x P start)) := by
  let R := (compile P).1
  let default : ReadOp p q := (d,fun s _ => s)
  let get (j : Nat) := (R[j]?).getD default
  let pos (j : Nat) := (get j).1
  have e : (List.range R.length).map get = R := listIdx R default
  have trace : (List.range R.length).map pos = Trace P := by
    change (List.range R.length).map (Prod.fst ∘ get) = _
    rw [← List.map_map,e,(compileSound P).1]
  refine ⟨R.length,pos,trace,?_,start,fun j => (get j).2,fun s => acc ((compile P).2 s),?_⟩
  · rw [← trace,List.length_map,List.length_range]
  · intro x
    have h : Run pos (fun j => (get j).2) start x R.length = RunRead x R start := by
      have h := List.foldl_map (f := get) (g := fun u (j : ReadOp p q) => j.2 u (x j.1))
        (l := List.range R.length) (init := start)
      rw [e] at h
      exact h.symm
    rw [h]
    change acc (Exec x P start) ↔ acc ((compile P).2 (RunRead x (compile P).1 start))
    rw [(compileSound P).2]

def check {q : Nat} (good : Prop) [Decidable good] (bad : Fin q) : Op p q :=
  .changeState (fun s => if good then s else bad)

def feed {A : Type} (l : List A) (birth : A → Fin p) (test : A → Fin q → Fin q)
    (key : A → Fin p → Prop) [∀ a y, Decidable (key a y)] : List (Op p q) :=
  l.map fun a => .read (birth a) (fun s y => if key a y then test a s else s)

theorem feedEval {A : Type} (l : List A) (x : Word p) (s : Fin q)
    (birth : A → Fin p) (test : A → Fin q → Fin q) (key : A → Fin p → Prop)
    [∀ a y, Decidable (key a y)] :
    Exec x (feed l birth test key) s =
      (l.filter (fun a => decide (key a (x (birth a))))).foldl (fun u a => test a u) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    by_cases h : key a (x (birth a))
    · simpa [feed,Exec,applyOp,h] using ih (test a s)
    · simpa [feed,Exec,applyOp,h] using ih s

theorem feedTrace {A : Type} (l : List A) (birth : A → Fin p) (test : A → Fin q → Fin q)
    (key : A → Fin p → Prop) [∀ a y, Decidable (key a y)] :
    Trace (feed l birth test key) = l.map birth := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change birth a :: Trace (feed l birth test key) = birth a :: l.map birth
    rw [ih]

end Programs

section BankCode

variable {p q : Nat}

def zeroQ (hq : 3≤q) : Fin q := ⟨0,by omega⟩
def oneQ (hq : 3≤q) : Fin q := ⟨1,by omega⟩
def twoQ (hq : 3≤q) : Fin q := ⟨2,by omega⟩

theorem qDistinct (hq : 3≤q) :
    oneQ hq ≠ zeroQ hq ∧ twoQ hq ≠ zeroQ hq ∧ twoQ hq ≠ oneQ hq := by
  simp [oneQ,twoQ,zeroQ]

def Groups (q : Nat) (first : Bool) : Nat := if first then q else q-1

def encode (hq : 3≤q) (first : Bool) (x : Fin (Groups q first)) : Fin q :=
  ⟨if first then x.val else x.val+1,by cases first <;> (have h := x.isLt; simp [Groups] at h ⊢; omega)⟩

theorem encodeInj (hq : 3≤q) (first : Bool) : Function.Injective (encode hq first) := by
  intro u v e
  apply Fin.ext
  have h := congrArg Fin.val e
  cases first <;> simp [encode] at h <;> exact h

theorem encodeNe (hq : 3≤q) (x : Fin (Groups q false)) : encode hq false x ≠ zeroQ hq := by
  simp [encode,zeroQ]

theorem encodeNeIf (hq : 3≤q) {first : Bool} (hf : first=false) (x : Fin (Groups q first)) :
    encode hq first x ≠ zeroQ hq := by
  subst first
  exact encodeNe hq x

theorem encodeUsable (hq : 3≤q) (first : Bool) (x : Fin (Groups q first)) :
    first ∨ encode hq first x ≠ zeroQ hq := by
  cases first
  · exact Or.inr (encodeNe hq x)
  · exact Or.inl rfl

abbrev Neigh {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) := ↥(Neighbors E v)
abbrev Symbol {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) := ↥(Syms E v)

def base {E : Fin p → Fin p → Prop} (v : Fin p) : Symbol E v :=
  ⟨v,Finset.mem_insert_self _ _⟩

def neighborSym {E : Fin p → Fin p → Prop} {v : Fin p} (u : Neigh E v) : Symbol E v :=
  ⟨u.val,Finset.mem_insert.mpr (Or.inr u.property)⟩

noncomputable def WalkList (E : Fin p → Fin p → Prop) (v : Fin p) : List (Neigh E v) :=
  (Finset.univ : Finset (Neigh E v)).toList

noncomputable def Claims {E : Fin p → Fin p → Prop} (v : Fin p) (x : Word p) : List (Neigh E v) :=
  (WalkList E v).filter (fun u => decide (x u.val=v))

noncomputable def LocalOK {E : Fin p → Fin p → Prop} (v : Fin p) (x : Word p) : Prop :=
  match Claims (E := E) v x with
  | [] => x v=v
  | [u] => x v=u.val
  | _::_::_ => False

noncomputable def bankBlock (E : Fin p → Fin p → Prop) (v : Fin p) (hq : 3≤q)
    (first : Bool) (g : Symbol E v ↪ Fin (Groups q first) × Fin (q-1)) : List (Op p q) :=
  let neutral := zeroQ hq
  let pass := oneQ hq
  let voted := twoQ hq
  let r (a : Symbol E v) := encode hq first (g a).1
  let c (a : Symbol E v) := encode hq false (g a).2
  let claim (_ : Neigh E v) (x : Fin p) := x=v
  let group (u : Neigh E v) (s : Fin q) := if first ∨ s≠neutral then r (neighborSym u) else neutral
  let verify (u : Neigh E v) (s : Fin q) := if s=c (neighborSym u) then c (base v) else neutral
  let tally (_ : Neigh E v) (s : Fin q) := if s=pass then voted else neutral
  let L := WalkList E v
  [.changeState (fun s => if first ∨ s≠neutral then r (base v) else neutral)] ++
  feed L Subtype.val group claim ++
  [.read v (fun s y => if hy : y∈Syms E v then
    if s=r ⟨y,hy⟩ then c ⟨y,hy⟩ else neutral else neutral)] ++
  feed L Subtype.val verify claim ++
  [.changeState (fun s => if s=c (base v) then pass else neutral)] ++
  feed L Subtype.val tally claim

theorem blockTrace (E : Fin p → Fin p → Prop) (v : Fin p) (hq : 3≤q)
    (first : Bool) (g : Symbol E v ↪ Fin (Groups q first) × Fin (q-1)) :
    Trace (bankBlock E v hq first g) =
      (WalkList E v).map Subtype.val ++ [v] ++ (WalkList E v).map Subtype.val ++ (WalkList E v).map Subtype.val := by
  simp only [bankBlock,traceAppend,traceTick,traceRead,feedTrace,List.nil_append,
    List.append_assoc]

theorem blockSound (E : Fin p → Fin p → Prop) (v : Fin p) (hq : 3≤q)
    (first : Bool) (g : Symbol E v ↪ Fin (Groups q first) × Fin (q-1)) (x : Word p) (s : Fin q) :
    Exec x (bankBlock E v hq first g) s ≠ zeroQ hq ↔
      (first ∨ s≠zeroQ hq) ∧ LocalOK (E := E) v x := by
  classical
  let L := WalkList E v
  let F := Claims (E := E) v x
  let bot := zeroQ hq
  let good := oneQ hq
  let seen := twoQ hq
  let r (a : Symbol E v) := encode hq first (g a).1
  let c (a : Symbol E v) := encode hq false (g a).2
  let z (a : Fin q) (y : Fin p) := if hy : y∈Syms E v then
    if a=r ⟨y,hy⟩ then c ⟨y,hy⟩ else bot else bot
  let enter := if first ∨ s≠bot then r (base v) else bot
  let group (u : Neigh E v) (a : Fin q) := if first ∨ a≠bot then r (neighborSym u) else bot
  let verify (u : Neigh E v) (a : Fin q) := if a=c (neighborSym u) then c (base v) else bot
  let finish (a : Fin q) := if a=c (base v) then good else bot
  let tally (a : Fin q) (_ : Neigh E v) := if a=good then seen else bot
  let result := F.foldl tally (finish (F.foldl (fun a u => verify u a)
    (z (F.foldl (fun a u => group u a) enter) (x v))))
  have e : Exec x (bankBlock E v hq first g) s = result := by
    unfold bankBlock
    simp only [execAppend,feedEval,execRead,execTick]
    rfl
  have ng : good≠bot := (qDistinct hq).1
  have ns : seen≠bot := (qDistinct hq).2.1
  have ngs : seen≠good := (qDistinct hq).2.2
  have nz (a : Symbol E v) : c a ≠ bot := encodeNe hq _
  have inject (a b : Symbol E v) (h₁ : r a=r b) (h₂ : c a=c b) : a=b :=
    g.injective (Prod.ext (encodeInj hq first h₁) (encodeInj hq false h₂))
  have fail (xs : List (Neigh E v)) : xs.foldl tally bot = bot := by
    induction xs with
    | nil => rfl
    | cons h t ih =>
      change t.foldl tally (tally bot h) = bot
      rw [show tally bot h=bot by simp [tally,Ne.symm ng]]
      exact ih
  have twoFail (a b : Neigh E v) (xs : List (Neigh E v)) (u : Fin q) :
      (a::b::xs).foldl tally u=bot := by
    change xs.foldl tally (tally (tally u a) b)=bot
    have h : tally (tally u a) b=bot := by
      by_cases up : u=good <;> simp [tally,up,ngs,Ne.symm ng]
    rw [h,fail]
  have detector (a : Symbol E v) (y : Fin p) :
      z (r a) y=c a ↔ y=a.val := by
    by_cases h : y∈Syms E v
    · let b : Symbol E v := ⟨y,h⟩
      simp only [z,dite_eq_left h]
      by_cases e : r a=r b
      · change (if r a=r b then c b else bot)=c a ↔ _
        rw [ite_eq_left e]
        constructor
        · intro hh
          exact congrArg Subtype.val (inject b a e.symm hh)
        · intro hh
          exact congrArg c (Subtype.ext hh)
      · change (if r a=r b then c b else bot)=c a ↔ _
        rw [ite_eq_right e]
        exact iff_of_false (Ne.symm (nz a)) (fun he => e (congrArg r (Subtype.ext he.symm)))
    · simp only [z,dite_eq_right h]
      exact iff_of_false (Ne.symm (nz a)) (fun he => h (he.symm ▸ a.property))
  have stopped (h : ¬ (first ∨ s≠bot)) : z bot (x v)=bot := by
    have hf : first=false := by cases first <;> simp_all
    unfold z r
    split
    · exact ite_eq_right (Ne.symm (encodeNeIf hq hf _))
    · rfl
  rw [e]
  change result ≠ bot ↔ (first ∨ s≠bot) ∧
    (match F with | [] => x v=v | [u] => x v=u.val | _::_::_ => False)
  cases he : F with
  | nil =>
    simp only [result,he,List.foldl_nil]
    by_cases h : first ∨ s≠bot
    · have h₁ : enter=r (base v) := ite_eq_left h
      rw [h₁]
      simp [finish,detector,base,h,ng]
    · have en : enter=bot := ite_eq_right h
      rw [en,stopped h]
      simp [finish,Ne.symm (nz _),h]
  | cons u us =>
    cases us with
    | nil =>
      simp only [result,he,List.foldl_cons,List.foldl_nil]
      by_cases h : first ∨ s≠bot
      · have openState : first ∨ r (base v)≠bot := encodeUsable hq first _
        have h₁ : group u enter = r (neighborSym u) := by
          rw [show enter=r (base v) from ite_eq_left h]
          exact ite_eq_left openState
        rw [h₁]
        by_cases ht : x v=u.val
        · have hs : z (r (neighborSym u)) (x v)=c (neighborSym u) :=
            (detector (neighborSym u) _).mpr ht
          have vfy : verify u (z (r (neighborSym u)) (x v))=c (base v) := ite_eq_left hs
          rw [vfy,show finish (c (base v))=good from ite_eq_left rfl,
            show tally good u=seen from ite_eq_left rfl]
          simp [h,ht,ns]
        · have hs : z (r (neighborSym u)) (x v)≠c (neighborSym u) :=
            fun eq => ht ((detector (neighborSym u) _).mp eq)
          simp only [verify,ite_eq_right hs,finish,ite_eq_right (Ne.symm (nz _)),
            tally,ite_eq_right (Ne.symm ng),ne_eq,not_true_eq_false,ht,and_false]
      · have no : ¬(first ∨ bot≠bot) := by
          intro z
          exact h (z.elim Or.inl (fun u => (u rfl).elim))
        have ge : group u enter=bot := by
          rw [show enter=bot from ite_eq_right h]
          exact ite_eq_right no
        rw [ge,stopped h]
        simp [verify,Ne.symm (nz _),finish,tally,Ne.symm ng,h]
    | cons w ws =>
      rw [show result=bot by unfold result; rw [he]; apply twoFail]
      simp

theorem listDegree {E : Fin p → Fin p → Prop} (v : Fin p) :
    (WalkList E v).length=(Neighbors E v).card := by
  simp [WalkList]

theorem claimSpec {E : Fin p → Fin p → Prop} (v : Fin p) (x : Word p) :
    (Claims (E := E) v x).Nodup ∧ ∀ u, u∈Claims (E := E) v x ↔ x u.val=v := by
  classical
  refine ⟨List.Nodup.filter _ (Finset.nodup_toList _),?_⟩
  simp [Claims,WalkList]

theorem localSpec {E : Fin p → Fin p → Prop} (irr : ∀ v, ¬E v v)
    (v : Fin p) (x : Word p) :
    LocalOK (E := E) v x ↔
      (x v=v ∨ E v (x v)) ∧ ∀ u, E v u → (x u=v ↔ x v=u) := by
  classical
  have cl := claimSpec (E := E) v x
  have ne (u : Neigh E v) : u.val≠v := by
    intro eq
    have h : E v u.val := neighborMem.mp u.property
    exact irr v (by rwa [eq] at h)
  unfold LocalOK
  cases e : Claims (E := E) v x with
  | nil =>
    have none (u : Neigh E v) : x u.val≠v := fun h =>
      List.not_mem_nil ((e ▸ cl.2 u).mpr h)
    constructor
    · intro he
      refine ⟨Or.inl he,fun u hu => iff_of_false (none ⟨u,neighborMem.mpr hu⟩) ?_⟩
      exact fun h => ne ⟨u,neighborMem.mpr hu⟩ (h.symm.trans he)
    · rintro ⟨he,hr⟩
      rcases he with he | he
      · exact he
      · have hh := (hr _ he).mpr rfl
        exact (none ⟨x v,neighborMem.mpr he⟩ hh).elim
  | cons u us =>
    have hu : x u.val=v := (cl.2 u).mp (e.symm ▸ List.mem_cons_self)
    cases us with
    | nil =>
      constructor
      · intro he
        refine ⟨Or.inr (he.symm ▸ neighborMem.mp u.property),fun a ha => ?_⟩
        let w : Neigh E v := ⟨a,neighborMem.mpr ha⟩
        change (x w.val=v ↔ x v=w.val)
        rw [← (cl.2 w),e,List.mem_singleton,he]
        exact ⟨fun h => (congrArg Subtype.val h).symm,fun h => Subtype.ext h.symm⟩
      · exact fun h => (h.2 _ (neighborMem.mp u.property)).mp hu
    | cons w ws =>
      have hw : x w.val=v := (cl.2 w).mp (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      refine iff_of_false id (fun h => ?_)
      have eq : u.val=w.val :=
        ((h.2 _ (neighborMem.mp u.property)).mp hu).symm.trans
          ((h.2 _ (neighborMem.mp w.property)).mp hw)
      have hnd := List.nodup_cons.mp (e ▸ cl.1)
      exact hnd.1 (Subtype.ext eq ▸ List.mem_cons_self)

end BankCode

section Build

variable {p q : Nat}

noncomputable def DegreeSum (E : Fin p → Fin p → Prop) (b : List (Fin p)) : Nat :=
  b.toFinset.sum (fun v => (Neighbors E v).card)

theorem bankBuild (E : Fin p → Fin p → Prop) (irr : ∀ v, ¬E v v)
    (bank xs : List (Fin p)) (nd : xs.Nodup) (hq : 3≤q) (first : Bool)
    (has : ∀ v∈xs, v∈bank) (sep : ∀ u∈bank, ∀ v∈bank, ¬E u v)
    (cap : ∀ v∈xs, (Neighbors E v).card+1 ≤ Groups q first*(q-1))
    (tail : ∀ v∈xs.drop 1, (Neighbors E v).card+1 ≤ (q-1)^2) :
    ∃ P : List (Op p q),
      (Trace P).filter (fun v => decide (v∈bank)) = xs ∧
      (Trace P).length = xs.length+3*DegreeSum E xs ∧
      ∀ x s, Exec x P s ≠ zeroQ hq ↔ (if xs.isEmpty then s≠zeroQ hq else first ∨ s≠zeroQ hq) ∧
        ∀ v∈xs, LocalOK (E := E) v x := by
  classical
  induction xs generalizing first with
  | nil => exact ⟨[],rfl,rfl,fun x s => by simp [Exec]⟩
  | cons v xs ih =>
    have vn : v∉xs := (List.nodup_cons.mp nd).1
    have hcard : Fintype.card (Symbol E v) ≤ Fintype.card (Fin (Groups q first) × Fin (q-1)) := by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,symSize E irr] using
        cap v List.mem_cons_self
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let b := bankBlock E v hq first g
    have ns (u : Neigh E v) : u.val∉bank := by
      intro hu
      exact sep v (has v List.mem_cons_self) u.val hu (neighborMem.mp u.property)
    have nd' := (List.nodup_cons.mp nd).2
    have cx (u : Fin p) (hu : u∈xs) : (Neighbors E u).card+1 ≤ Groups q false*(q-1) := by
      exact (by simpa [Groups,pow_two] using tail u (by simpa using hu))
    obtain ⟨X,hx,hxl,hxs⟩ := ih nd' false (fun u hu => has u (List.mem_cons_of_mem _ hu)) cx
      (fun u hu => tail u (by simpa using List.mem_of_mem_drop hu))
    have filtered : ((WalkList E v).map Subtype.val).filter (fun v => decide (v∈bank)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      simp [ns u]
    refine ⟨b++X,?_,?_,?_⟩
    · rw [traceAppend,List.filter_append,hx,blockTrace E v hq first g]
      simp only [List.filter_append,filtered,List.nil_append,List.append_nil]
      simp [has v List.mem_cons_self]
    · rw [traceAppend,List.length_append,hxl,blockTrace E v hq first g]
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,listDegree]
      have no : v∉xs.toFinset := by simpa using vn
      simp only [DegreeSum,List.toFinset_cons,Finset.sum_insert no]
      omega
    · intro x s
      rw [execAppend,hxs]
      have eq : (if xs.isEmpty then Exec x b s ≠ zeroQ hq else false ∨ Exec x b s ≠ zeroQ hq) ↔
          Exec x b s≠zeroQ hq := by split <;> simp
      rw [eq,blockSound E v hq first g x s]
      simp only [List.isEmpty_cons,List.mem_cons,forall_eq_or_imp]
      tauto

noncomputable def Outsiders (bank : List (Fin p)) : Finset (Fin p) :=
  Finset.univ.filter (fun v => v∉bank)

theorem outsideMem {bank : List (Fin p)} {v : Fin p} : v∈Outsiders bank ↔ v∉bank := by
  simp [Outsiders]

noncomputable def Edges (E : Fin p → Fin p → Prop) : Finset (Fin p × Fin p) :=
  letI : ∀ z : Prop, Decidable z := Classical.propDecidable
  Finset.univ.filter (fun e => e.1<e.2 ∧ E e.1 e.2)

theorem edgeMem {E : Fin p → Fin p → Prop} {e : Fin p × Fin p} :
    e∈Edges E ↔ e.1<e.2 ∧ E e.1 e.2 := by simp [Edges]

noncomputable def OutsideEdges (E : Fin p → Fin p → Prop) (bank : List (Fin p)) :
    Finset (Fin p × Fin p) := (Edges E).filter (fun e => e.1∉bank ∧ e.2∉bank)

theorem outsideEdgeMem {E : Fin p → Fin p → Prop} {bank : List (Fin p)} {e : Fin p × Fin p} :
    e∈OutsideEdges E bank ↔ e.1<e.2 ∧ E e.1 e.2 ∧ e.1∉bank ∧ e.2∉bank := by
  simp [OutsideEdges,edgeMem,and_assoc]

theorem siteCount (bank : List (Fin p)) (nd : bank.Nodup) :
    bank.length+(Outsiders bank).card=p := by
  have eq : Outsiders bank = Finset.univ \ bank.toFinset := by ext v; simp [outsideMem]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bank.toFinset)
  rw [← eq, List.toFinset_card_of_nodup nd,Finset.card_univ,Fintype.card_fin] at h
  exact (Nat.add_comm _ _).trans h

theorem edgeCount (E : Fin p → Fin p → Prop) (irr : ∀ v, ¬E v v)
    (sym : ∀ u v, E u v ↔ E v u)
    (bank : List (Fin p)) (sep : ∀ u∈bank, ∀ v∈bank, ¬E u v) :
    DegreeSum E bank+(OutsideEdges E bank).card ≤ (Edges E).card := by
  classical
  let I := bank.toFinset.sigma (fun v => Neighbors E v)
  let f (z : Σ _ : Fin p, Fin p) := if z.1<z.2 then (z.1,z.2) else (z.2,z.1)
  have ic : I.card=DegreeSum E bank := Finset.card_sigma _ _
  have desc {z : Σ _ : Fin p, Fin p} (hz : z∈I) :
      z.1∈bank ∧ E z.1 z.2 ∧ z.2∉bank ∧ z.1≠z.2 := by
    have h := Finset.mem_sigma.mp hz
    have ha := List.mem_toFinset.mp h.1
    have hb := neighborMem.mp h.2
    exact ⟨ha,hb,fun h => sep _ ha _ h hb,fun eq => irr _ (eq ▸ hb)⟩
  have inj : Set.InjOn f I := by
    intro a ha b hb eq
    have xa := desc ha
    have xb := desc hb
    unfold f at eq
    split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq
    · cases a; cases b; cases eq.1; cases eq.2; rfl
    · exact (xb.2.2.1 (eq.1 ▸ xa.1)).elim
    · exact (xa.2.2.1 (eq.1.symm ▸ xb.1)).elim
    · cases a; cases b; cases eq.1; cases eq.2; rfl
  have sub : I.image f ∪ OutsideEdges E bank ⊆ Edges E := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      have info := desc hz
      by_cases h : z.1<z.2
      · exact edgeMem.mpr (by simpa [f,h] using And.intro h info.2.1)
      · have d : z.2<z.1 := lt_of_le_of_ne (le_of_not_gt h) info.2.2.2.symm
        exact edgeMem.mpr (by simpa [f,h] using And.intro d ((sym _ _).mp info.2.1))
    · exact (Finset.mem_filter.mp ha).1
  have dj : Disjoint (I.image f) (OutsideEdges E bank) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have h := (desc hz).1
    have h' := (outsideEdgeMem.mp hb).2.2
    by_cases q : z.1<z.2
    · exact h'.1 (by simpa [f,q] using h)
    · exact h'.2 (by simpa [f,q] using h)
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injOn inj,ic] at h
  exact h

noncomputable def nameTest (E : Fin p → Fin p → Prop) (v : Fin p) (hq : 3≤q) : List (Op p q) :=
  letI : ∀ z : Prop, Decidable z := Classical.propDecidable
  [.read v (fun s y => if y=v ∨ E v y then s else zeroQ hq)]

def mutualTest (e : Fin p × Fin p) (hq : 3≤q) : List (Op p q) :=
  [.read e.1 (fun s y => if s=zeroQ hq then zeroQ hq else if y=e.2 then twoQ hq else oneQ hq),
   .read e.2 (fun s y => if s=zeroQ hq then zeroQ hq else
      if (s=twoQ hq ↔ y=e.1) then oneQ hq else zeroQ hq)]

theorem nameSound (E : Fin p → Fin p → Prop) (v : Fin p) (hq : 3≤q) (x : Word p) (s : Fin q) :
    Exec x (nameTest E v hq) s≠zeroQ hq ↔ s≠zeroQ hq ∧ (x v=v ∨ E v (x v)) := by
  classical
  unfold nameTest
  rw [execRead]
  by_cases h : x v=v ∨ E v (x v) <;> simp [h]

theorem mutualSound (e : Fin p × Fin p) (hq : 3≤q) (x : Word p) (s : Fin q) :
    Exec x (mutualTest e hq) s≠zeroQ hq ↔ s≠zeroQ hq ∧ (x e.1=e.2 ↔ x e.2=e.1) := by
  have ⟨one,two,ne⟩ := qDistinct hq
  change Exec x ([Op.read e.1 _] ++ [.read e.2 _]) s≠zeroQ hq ↔ _
  rw [execAppend,execRead,execRead]
  by_cases h : s=zeroQ hq <;> by_cases a : x e.1=e.2 <;> by_cases b : x e.2=e.1 <;>
    simp [h,a,b,one,two,Ne.symm ne]

theorem batchEval {A : Type} (L : List A) (f : A → List (Op p q)) (P : A → Word p → Prop)
    (bad : Fin q)
    (h : ∀ a x s, Exec x (f a) s ≠ bad ↔ s ≠ bad ∧ P a x) (x : Word p) (s : Fin q) :
    Exec x (L.flatMap f) s ≠ bad ↔ s ≠ bad ∧ ∀ a∈L, P a x := by
  induction L generalizing s with
  | nil => simp [Exec]
  | cons a xs ih =>
    simp only [List.flatMap_cons,execAppend,ih,h,List.mem_cons,forall_eq_or_imp,and_assoc]

theorem batchTrace {A : Type} (L : List A) (f : A → List (Op p q)) :
    Trace (L.flatMap f)=L.flatMap (fun x => Trace (f x)) := by
  induction L with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons,traceAppend,ih,List.flatMap_cons]

theorem batchCount {A : Type} (L : List A) (f : A → List (Op p q)) (n : Nat)
    (h : ∀ a∈L, (Trace (f a)).length=n) : (Trace (L.flatMap f)).length=n*L.length := by
  induction L with
  | nil => simp [Trace]
  | cons a xs ih =>
    rw [List.flatMap_cons,traceAppend,List.length_append, h a List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),List.length_cons]
    ring

theorem acceptance {E : Fin p → Fin p → Prop} (irr : ∀ v, ¬E v v)
    (sym : ∀ u v, E u v ↔ E v u) (bank : List (Fin p)) (x : Word p) :
    Target E x ↔
      (∀ v∈bank, LocalOK (E := E) v x) ∧
      (∀ u∈Outsiders bank, x u=u ∨ E u (x u)) ∧
      ∀ e∈OutsideEdges E bank, (x e.1=e.2 ↔ x e.2=e.1) := by
  classical
  constructor
  · intro h
    have recipro (u v : Fin p) : x u=v ↔ x v=u := by
      exact ⟨fun e => e ▸ (h u).1,fun e => e ▸ (h v).1⟩
    exact ⟨fun v _ => (localSpec irr v x).mpr ⟨(h v).2,fun u _ => recipro u v⟩,
      fun u _ => (h u).2,fun e _ => recipro e.1 e.2⟩
  · rintro ⟨b,u,v⟩ i
    have atSite (a : Fin p) (ha : a∈bank) := (localSpec irr a x).mp (b a ha)
    have hh : x i=i ∨ E i (x i) := by
      by_cases hi : i∈bank
      · exact (atSite i hi).1
      · exact u i (outsideMem.mpr hi)
    refine ⟨?_,hh⟩
    rcases hh with e | e
    · rw [e,e]
    · by_cases hi : i∈bank
      · exact ((atSite i hi).2 _ e).mpr rfl
      by_cases hj : x i∈bank
      · exact ((atSite (x i) hj).2 _ ((sym _ _).mp e)).mp rfl
      have ne : i≠x i := fun eq => irr i (by rwa [← eq] at e)
      rcases lt_or_gt_of_ne ne with l | l
      · exact (v (i,x i) (outsideEdgeMem.mpr ⟨l,e,hi,hj⟩)).mp rfl
      · exact (v (x i,i) (outsideEdgeMem.mpr ⟨l,(sym _ _).mp e,hj,hi⟩)).mpr rfl

theorem buildReads {p q : Nat} (d : Fin p) (E : Fin p → Fin p → Prop) (irr : ∀ v, ¬E v v)
    (sym : ∀ u v, E u v ↔ E v u) (bank : List (Fin p)) (nd : bank.Nodup) (hq : 3≤q)
    (sep : ∀ u∈bank, ∀ v∈bank, ¬E u v)
    (cap : (∀ v∈bank, (Neighbors E v).card+1 ≤ q*(q-1)) ∧
            ∀ v∈bank.drop 1, (Neighbors E v).card+1 ≤ (q-1)^2) :
    ∃ len ≤ p+3*(Edges E).card, ∃ pos : Nat → Fin p,
      (((List.range len).map pos).filter (fun v => decide (v∈bank))) = bank ∧
      Reads q len pos (Target E) := by
  classical
  obtain ⟨P,pt,pl,pe⟩ := bankBuild E irr bank bank nd hq true
    (fun _ h => h) sep (by simpa [Groups] using cap.1) cap.2
  let V := (Outsiders bank).toList
  let F := (OutsideEdges E bank).toList
  let A := V.flatMap (fun u => nameTest E u hq)
  let B := F.flatMap (fun e => mutualTest e hq)
  let T := P++A++B
  have pe' (x : Word p) : Exec x P (oneQ hq) ≠ zeroQ hq ↔ ∀ v∈bank, LocalOK (E := E) v x := by
    rw [pe]
    cases bank <;> simp [(qDistinct hq).1]
  have aok := batchEval V (fun u => nameTest E u hq) (fun u x => x u=u ∨ E u (x u))
    (zeroQ hq) (nameSound E · hq)
  have bok := batchEval F (fun e => mutualTest e hq) (fun e x => x e.1=e.2 ↔ x e.2=e.1)
    (zeroQ hq) (mutualSound · hq)
  obtain ⟨len,pos,trace,llen,reads⟩ := portable T (oneQ hq) (fun s => s≠zeroQ hq) d
  have Ac : (Trace A).length=(Outsiders bank).card := by
    simpa [V] using batchCount V (fun u => nameTest E u hq) 1 (fun u _ => rfl)
  have Bc : (Trace B).length=2*(OutsideEdges E bank).card := by
    simpa [F] using batchCount F (fun e => mutualTest e hq) 2 (fun e _ => rfl)
  have flA : (Trace A).filter (fun v => decide (v∈bank)) = [] := by
    rw [show A=V.flatMap (fun u => nameTest E u hq) from rfl,batchTrace]
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨u,hu,eq⟩ := List.mem_flatMap.mp ha
    change a∈[u] at eq
    have hu' := outsideMem.mp (Finset.mem_toList.mp hu)
    simp [List.mem_singleton.mp eq,hu']
  have flB : (Trace B).filter (fun v => decide (v∈bank)) = [] := by
    rw [show B=F.flatMap (fun e => mutualTest e hq) from rfl,batchTrace]
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨e,he,eq⟩ := List.mem_flatMap.mp ha
    change a∈[e.1,e.2] at eq
    have hx := (outsideEdgeMem.mp (Finset.mem_toList.mp he)).2.2
    rw [List.mem_cons,List.mem_singleton] at eq
    rcases eq with rfl | rfl <;> simp [hx.1,hx.2]
  refine ⟨len,?_,pos,?_,?_⟩
  · rw [llen,show T=P++A++B from rfl,traceAppend,traceAppend,List.length_append,List.length_append,pl,Ac,Bc]
    have hc := siteCount bank nd
    have he := edgeCount E irr sym bank sep
    omega
  · rw [trace,show T=P++A++B from rfl,traceAppend,traceAppend,List.filter_append,List.filter_append,pt,flA,flB]
    simp
  · obtain ⟨s,step,reject,hr⟩ := reads
    refine ⟨s,step,reject,fun x => ?_⟩
    refine ((acceptance irr sym bank x).trans ?_).trans (hr x)
    change _ ↔ Exec x T (oneQ hq) ≠ zeroQ hq
    rw [show T=P++A++B from rfl,execAppend,execAppend,bok,aok,pe']
    simp only [V,F,Finset.mem_toList]
    tauto

end Build

noncomputable def Works {n : Nat} [NeZero (2*n)] (E : Fin (2*n) → Fin (2*n) → Prop)
    (mode : Bool) (q len : Nat) (pos : Nat → Fin (2*n)) : Prop :=
  if mode then Reads q len pos (Target E)
  else ∃ D : Word (2*n) → Prop, Reads q len pos D ∧
    ∀ x, (Target E x → D x) ∧ (D x → ¬ WordFits x)

theorem coreResult {n q : Nat} [NeZero (2*n)] (hn : 0<n)
    (E : Fin (2*n) → Fin (2*n) → Prop) (irr : ∀ v, ¬E v v)
    (sym : ∀ u v, E u v ↔ E v u)
    (bank : List (Fin (2*n))) (nd : bank.Nodup) (hq : 3≤q) (mode : Bool) :
    let follows := fun len pos =>
      (((List.range len).map pos).filter (fun v => decide (v∈bank))) = bank
    let budget := (∀ v∈bank, (Neighbors E v).card+1 ≤ q*(q-1)) ∧
      ∀ v∈bank.drop 1, (Neighbors E v).card+1 ≤ (q-1)^2
    ((∃ len pos, follows len pos ∧ Works E mode q len pos) → budget) ∧
      ((∀ u∈bank, ∀ v∈bank, ¬ E u v) →
        (budget ↔ ∃ len pos, len≤2*n+3*(Edges E).card ∧ follows len pos ∧ Works E mode q len pos)) := by
  intro follows budget
  have inj (x : Word (2*n)) (hx : Target E x) : Function.Injective x := fun a b eq => by
    rw [← (hx a).1,← (hx b).1,eq]
  have noFit (x : Word (2*n)) (hx : Target E x) : ¬WordFits x := fun hf =>
    ((wordFitsIff hn x).mp hf) (inj x hx)
  have low : (∃ len pos, follows len pos ∧ Works E mode q len pos) → budget := by
    rintro ⟨len,pos,follow,work⟩
    have f : (Listed len pos bank).map pos=bank := (listedMap len pos bank).trans follow
    cases mode
    · obtain ⟨D,r,sep⟩ := work
      exact runLower E irr sym hq bank nd f D r (fun x => (sep x).1)
        (fun x hx => Classical.byContradiction fun h => (sep x).2 hx ((wordFitsIff hn x).mpr h))
    · exact runLower E irr sym hq bank nd f (Target E) work (fun _ x=>x) inj
  refine ⟨low,fun sep => ⟨?_,?_⟩⟩
  · intro cap
    obtain ⟨len,b,pos,f,r⟩ := buildReads ⟨0,by omega⟩ E irr sym bank nd hq sep cap
    refine ⟨len,pos,b,f,?_⟩
    cases mode
    · exact ⟨Target E,r,fun x => ⟨id,noFit x⟩⟩
    · exact r
  · rintro ⟨len,pos,b,f,w⟩
    exact low ⟨len,pos,f,w⟩

end PEqualNP.Outside.L_lib_3067_aux

open PEqualNP.Outside.L_lib_3067_aux in
theorem PEqualNP.Outside.L_lib_3067 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise := (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reads := fun (q len : Nat) (pos : Nat → V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range len).foldl
        (fun a j => stepAt j a (x (pos j))) start)
  ∀ E : V → V → Prop, (∀ i, ¬ E i i) → (∀ i j, E i j ↔ E j i) →
    let degree := fun v => ((Finset.univ : Finset V).filter (E v)).card
    let target := fun (x : Word) => ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
    let works := fun (exact : Bool) (q len : Nat) (pos : Nat → V) =>
      if exact then reads q len pos target
      else ∃ D : Word → Prop, reads q len pos D ∧
        ∀ x : Word, (target x → D x) ∧ (D x → ¬ F x)
    let edges := ((Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2 ∧ E e.1 e.2)).card
    ∀ (bank : List V) (q : Nat), bank.Nodup → 3 ≤ q →
      let follows := fun (len : Nat) (pos : Nat → V) =>
        (((List.range len).map pos).filter (fun v => decide (v ∈ bank))) = bank
      let budget := (∀ v ∈ bank, degree v + 1 ≤ q*(q-1)) ∧
        ∀ v ∈ bank.drop 1, degree v + 1 ≤ (q-1)^2
      ∀ exact : Bool,
        ((∃ (len : Nat) (pos : Nat → V), follows len pos ∧ works exact q len pos) → budget) ∧
        ((∀ v ∈ bank, ∀ w ∈ bank, ¬ E v w) →
          (budget ↔ ∃ (len : Nat) (pos : Nat → V), len ≤ p+3*edges ∧
            follows len pos ∧ works exact q len pos)) := by
  classical
  intro k
  dsimp only
  intro E irr sym
  intro bank q nd hq
  intro mode
  have : NeZero (2*(k+1)) := ⟨by omega⟩
  have h := coreResult (by omega) E irr sym bank nd hq mode
  have f (l : List (Fin (2*(k+1)))) :
      l.filter (fun v => @decide (v∈bank) (Classical.propDecidable _)) =
        l.filter (fun v => @decide (v∈bank) (List.instDecidableMemOfLawfulBEq _ _)) :=
    normalizeFilter l bank (fun _ => Classical.propDecidable _)
  cases mode
  · simp only [Works,Bool.false_eq_true,ite_false,← postedFitEq] at h
    simp only [Bool.false_eq_true,ite_false,f]
    simp only [Reads,Run,Target,PostedFits,GoodWith,RiseWith,live,bottom,Int.ModEq,Neighbors,Edges] at h
    exact h
  · simp only [Works,ite_true] at h
    simp only [ite_true,f]
    exact h
