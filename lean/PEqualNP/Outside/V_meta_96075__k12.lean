import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96075__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 128 - 1

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 128 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 128) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 128) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff, 0x0, 0xffffffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])]

def rootStock : List Nat :=
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff]), 0xffffffffffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 128) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 7 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_7 (n : Nat) (hn : n < 128) :
    (∑ i : Fin 7, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  revert n
  decide +kernel

abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro h; rfl
  | cons hab h ih =>
    intro hz
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢
    exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    intro hz
    simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢
    exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool}
    (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab h ih => exact .cons hab ih

def monoStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem related_step {a b : List Bool} {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (monoStep a g) (monoStep b g) := by
  have hr := related_reads h g.inputs
  apply related_append h
  apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl monoStep a) (gs.foldl monoStep b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))
      (related_step (hg g List.mem_cons_self) h)

theorem necessary_not (C : Circuit) (hfan : FanInTwo C)
    (hzero : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true)
    (hone : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  classical
  by_contra hn
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  have hi : List.Forall₂ BoolImp (List.ofFn (fun _ : Fin 7 => false))
      (List.ofFn (fun _ : Fin 7 => true)) := by decide +kernel
  have hr := related_get (related_fold C.gates hm hi) C.output
  change BoolImp (C.eval (List.ofFn (fun _ : Fin 7 => false)))
    (C.eval (List.ofFn (fun _ : Fin 7 => true))) at hr
  have ht := hr hzero
  rw [hone] at ht
  cases ht

theorem size_from_lowerBin_not (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (hz : target.testBit 0 = true) (ho : target.testBit 127 = false) :
    ∀ s : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      Nat.testBit target (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) s → k + 1 ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hzero : C.eval (List.ofFn (fun _ : Fin 7 => false)) = target.testBit 0 := hC _
  have hone : C.eval (List.ofFn (fun _ : Fin 7 => true)) = target.testBit 127 := hC _
  obtain ⟨g, hgm, hgop⟩ := necessary_not C hfan (hzero.trans hz) (hone.trans ho)
  have hshort : binaryCost C.gates < C.gates.length :=
    (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 7 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_7 k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h


def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7f7fffff, 0x777f77ff, 0x5f7f5fff, 0x575757ff])
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa0000, 0x0, 0xaa0000])
def m_303 : Nat := packedNum_0
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x220000, 0x0, 0x220000])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0000, 0x0, 0xa0000])
def s_303 : List Nat := [packedNum_1, packedNum_2, 0xaa000000000000]
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2a0000, 0x0, 0x20000])
def g_303 : Nat := packedNum_3
def bds_303 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_303 : KnownBin bds_303 := by intro b hb; simp [bds_303] at hb
theorem sub_303 : ∀ b ∈ bds_303, m_303 &&& b.1 = b.1 := by intro b hb; simp [bds_303] at hb
theorem gl_303 : ∀ b ∈ bds_303, canon b.1 g_303 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_303] at hb
set_option maxRecDepth 10000 in
def f_303 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_303 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_303 : dagCheckRootsF m_303 g_303 bds_303 (dagRefF 1 (dagTraceF m_303 s_303 3 f_303) l_303 0) s_303 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_303_0 : treeBlockF 0 1 (dagCheckNodeF m_303 g_303 bds_303 1 (dagTraceF m_303 s_303 3 f_303) l_303) = true := by decide +kernel
theorem nc_303 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_303 g_303 bds_303 1 (dagTraceF m_303 s_303 3 f_303) l_303) k = true := fun _ h1 h2 => treeBlockF_at nb_303_0 h1 h2
theorem lb_303 : LowerBin m_303 s_303 g_303 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_303 sub_303 gl_303 rc_303 nc_303

set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa0000, 0xaa0000])
def m_304 : Nat := packedNum_4
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x220000, 0x220000])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0000, 0xa0000])
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa0000])
def s_304 : List Nat := [packedNum_5, packedNum_6, packedNum_7]
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x2a0000, 0x20000])
def g_304 : Nat := packedNum_8
def bds_304 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_304 : KnownBin bds_304 := by intro b hb; simp [bds_304] at hb
theorem sub_304 : ∀ b ∈ bds_304, m_304 &&& b.1 = b.1 := by intro b hb; simp [bds_304] at hb
theorem gl_304 : ∀ b ∈ bds_304, canon b.1 g_304 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_304] at hb
set_option maxRecDepth 10000 in
def f_304 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_304 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_304 : dagCheckRootsF m_304 g_304 bds_304 (dagRefF 1 (dagTraceF m_304 s_304 3 f_304) l_304 0) s_304 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_304_0 : treeBlockF 0 1 (dagCheckNodeF m_304 g_304 bds_304 1 (dagTraceF m_304 s_304 3 f_304) l_304) = true := by decide +kernel
theorem nc_304 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_304 g_304 bds_304 1 (dagTraceF m_304 s_304 3 f_304) l_304) k = true := fun _ h1 h2 => treeBlockF_at nb_304_0 h1 h2
theorem lb_304 : LowerBin m_304 s_304 g_304 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_304 sub_304 gl_304 rc_304 nc_304

set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0xaa0000, 0xaa0000, 0xaa0000])
def m_475 : Nat := packedNum_9
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220000, 0x220000, 0x220000, 0x220000])
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0000, 0xa0000, 0xa0000, 0xa0000])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0x0, 0xaa0000])
def s_475 : List Nat := [packedNum_10, packedNum_11, packedNum_12, 0xaa000000aa0000]
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a0000, 0x2a0000, 0x2a0000, 0x20000])
def g_475 : Nat := packedNum_13
def bds_475 : List (Nat × List Nat × Nat × Nat) := [(m_303, s_303, 4, g_303)]
theorem kn_475 : KnownBin bds_475 := by
  intro b hb; simp only [bds_475, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_303

theorem sub_475 : ∀ b ∈ bds_475, m_475 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_475, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_475 : ∀ b ∈ bds_475, canon b.1 g_475 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_475, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_475 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_475 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_475 : dagCheckRootsF m_475 g_475 bds_475 (dagRefF 0 (dagTraceF m_475 s_475 4 f_475) l_475 0) s_475 4 = true := by decide +kernel
theorem nc_475 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_475 g_475 bds_475 0 (dagTraceF m_475 s_475 4 f_475) l_475) k = true := by omega
theorem lb_475 : LowerBin m_475 s_475 g_475 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_475 sub_475 gl_475 rc_475 nc_475

set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa, 0x0, 0xaa00aa])
def m_476 : Nat := packedNum_14
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x220022, 0x0, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a, 0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa, 0x0, 0xaa])
def s_476 : List Nat := [packedNum_15, packedNum_16, packedNum_17, 0xaa00aa00000000]
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2a00aa, 0x0, 0x200aa])
def g_476 : Nat := packedNum_18
def bds_476 : List (Nat × List Nat × Nat × Nat) := [(m_303, s_303, 4, g_303)]
theorem kn_476 : KnownBin bds_476 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_303

theorem sub_476 : ∀ b ∈ bds_476, m_476 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_476 : ∀ b ∈ bds_476, canon b.1 g_476 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_476 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_476 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_476 : dagCheckRootsF m_476 g_476 bds_476 (dagRefF 0 (dagTraceF m_476 s_476 4 f_476) l_476 0) s_476 4 = true := by decide +kernel
theorem nc_476 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_476 g_476 bds_476 0 (dagTraceF m_476 s_476 4 f_476) l_476) k = true := by omega
theorem lb_476 : LowerBin m_476 s_476 g_476 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_476 sub_476 gl_476 rc_476 nc_476

set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa00aa, 0xaa00aa])
def m_477 : Nat := packedNum_19
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa00aa])
def s_477 : List Nat := [packedNum_20, packedNum_21, packedNum_22, packedNum_23]
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x2a00aa, 0x200aa])
def g_477 : Nat := packedNum_24
def bds_477 : List (Nat × List Nat × Nat × Nat) := [(m_304, s_304, 4, g_304)]
theorem kn_477 : KnownBin bds_477 := by
  intro b hb; simp only [bds_477, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_304

theorem sub_477 : ∀ b ∈ bds_477, m_477 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_477, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_477 : ∀ b ∈ bds_477, canon b.1 g_477 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_477, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_477 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_477 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_477 : dagCheckRootsF m_477 g_477 bds_477 (dagRefF 0 (dagTraceF m_477 s_477 4 f_477) l_477 0) s_477 4 = true := by decide +kernel
theorem nc_477 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_477 g_477 bds_477 0 (dagTraceF m_477 s_477 4 f_477) l_477) k = true := by omega
theorem lb_477 : LowerBin m_477 s_477 g_477 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_477 sub_477 gl_477 rc_477 nc_477

set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa000000, 0xaa000000, 0xaa000000, 0xaa000000])
def m_527 : Nat := packedNum_25
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22000000, 0x22000000, 0x22000000, 0x22000000])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000000, 0xa000000, 0xa000000, 0xa000000])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa000000, 0x0, 0xaa000000])
def s_527 : List Nat := [packedNum_26, packedNum_27, packedNum_28, 0xaa000000aa000000]
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a000000, 0x22000000, 0xa000000, 0x2000000])
def g_527 : Nat := packedNum_29
def bds_527 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_527 : KnownBin bds_527 := by intro b hb; simp [bds_527] at hb
theorem sub_527 : ∀ b ∈ bds_527, m_527 &&& b.1 = b.1 := by intro b hb; simp [bds_527] at hb
theorem gl_527 : ∀ b ∈ bds_527, canon b.1 g_527 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_527] at hb
set_option maxRecDepth 10000 in
def f_527 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_527 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_527 : dagCheckRootsF m_527 g_527 bds_527 (dagRefF 1 (dagTraceF m_527 s_527 3 f_527) l_527 0) s_527 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_527_0 : treeBlockF 0 1 (dagCheckNodeF m_527 g_527 bds_527 1 (dagTraceF m_527 s_527 3 f_527) l_527) = true := by decide +kernel
theorem nc_527 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_527 g_527 bds_527 1 (dagTraceF m_527 s_527 3 f_527) l_527) k = true := fun _ h1 h2 => treeBlockF_at nb_527_0 h1 h2
theorem lb_527 : LowerBin m_527 s_527 g_527 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_527 sub_527 gl_527 rc_527 nc_527

set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa0000, 0x0, 0xaaaa0000])
def m_530 : Nat := packedNum_30
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22220000, 0x0, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0000, 0x0, 0xa0a0000])
def s_530 : List Nat := [packedNum_31, packedNum_32, packedNum_0, 0xaaaa000000000000]
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x222a0000, 0x0, 0x2020000])
def g_530 : Nat := packedNum_33
def bds_530 : List (Nat × List Nat × Nat × Nat) := [(m_303, s_303, 4, g_303)]
theorem kn_530 : KnownBin bds_530 := by
  intro b hb; simp only [bds_530, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_303

theorem sub_530 : ∀ b ∈ bds_530, m_530 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_530, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_530 : ∀ b ∈ bds_530, canon b.1 g_530 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_530, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_530 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_530 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_530 : dagCheckRootsF m_530 g_530 bds_530 (dagRefF 0 (dagTraceF m_530 s_530 4 f_530) l_530 0) s_530 4 = true := by decide +kernel
theorem nc_530 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_530 g_530 bds_530 0 (dagTraceF m_530 s_530 4 f_530) l_530) k = true := by omega
theorem lb_530 : LowerBin m_530 s_530 g_530 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_530 sub_530 gl_530 rc_530 nc_530

set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa0000, 0xaaaa0000])
def m_531 : Nat := packedNum_34
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa0000])
def s_531 : List Nat := [packedNum_35, packedNum_36, packedNum_4, packedNum_37]
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa2a0000, 0x2020000])
def g_531 : Nat := packedNum_38
def bds_531 : List (Nat × List Nat × Nat × Nat) := [(m_304, s_304, 4, g_304)]
theorem kn_531 : KnownBin bds_531 := by
  intro b hb; simp only [bds_531, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_304

theorem sub_531 : ∀ b ∈ bds_531, m_531 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_531, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_531 : ∀ b ∈ bds_531, canon b.1 g_531 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_531, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_531 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_531 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_531 : dagCheckRootsF m_531 g_531 bds_531 (dagRefF 0 (dagTraceF m_531 s_531 4 f_531) l_531 0) s_531 4 = true := by decide +kernel
theorem nc_531 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_531 g_531 bds_531 0 (dagTraceF m_531 s_531 4 f_531) l_531) k = true := by omega
theorem lb_531 : LowerBin m_531 s_531 g_531 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_531 sub_531 gl_531 rc_531 nc_531

set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
def m_579 : Nat := packedNum_39
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a, 0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa, 0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0x0, 0xaa00aa])
def s_579 : List Nat := [packedNum_40, packedNum_41, packedNum_42, packedNum_43, 0xaa00aa00aa00aa]
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a00aa, 0x2a00aa, 0x2a00aa, 0x200aa])
def g_579 : Nat := packedNum_44
def bds_579 : List (Nat × List Nat × Nat × Nat) := [(m_475, s_475, 5, g_475)]
theorem kn_579 : KnownBin bds_579 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_475

theorem sub_579 : ∀ b ∈ bds_579, m_579 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_579 : ∀ b ∈ bds_579, canon b.1 g_579 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_579 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_579 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_579 : dagCheckRootsF m_579 g_579 bds_579 (dagRefF 0 (dagTraceF m_579 s_579 5 f_579) l_579 0) s_579 5 = true := by decide +kernel
theorem nc_579 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_579 g_579 bds_579 0 (dagTraceF m_579 s_579 5 f_579) l_579) k = true := by omega
theorem lb_579 : LowerBin m_579 s_579 g_579 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_579 sub_579 gl_579 rc_579 nc_579

set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888, 0x88888888, 0x88888888])
def m_597 : Nat := packedNum_45
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808, 0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088, 0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888, 0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x0, 0x88888888])
def s_597 : List Nat := [packedNum_46, packedNum_47, packedNum_48, packedNum_49, 0x8888888888888888]
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8088888, 0x80088, 0x8080888, 0x88])
def g_597 : Nat := packedNum_50
def bds_597 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_597 : KnownBin bds_597 := by intro b hb; simp [bds_597] at hb
theorem sub_597 : ∀ b ∈ bds_597, m_597 &&& b.1 = b.1 := by intro b hb; simp [bds_597] at hb
theorem gl_597 : ∀ b ∈ bds_597, canon b.1 g_597 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_597] at hb
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x13010440, 0x40081704, 0xc2a580a9, 0x81f0206, 0x540208c, 0x27141705, 0x81ad0008, 0x20ac6b4, 0x20cc082f, 0xb090240, 0x83724, 0xcaa4c2a9, 0x83f020e, 0x340210c, 0x47340f0d, 0xc3a54008, 0x212ce95, 0x248c084f, 0x4ac09270, 0x61201402, 0x12144480, 0x92f4853, 0x82852090, 0x5c529514, 0x4024cd4a, 0x5c061701, 0x21000937, 0x901884c6, 0x418a4c62, 0xd8c58631, 0x93f024e, 0x140250c, 0x3474061d, 0x4744f1d1, 0x74531d14, 0x21400947, 0x52e085c8, 0xcc094f02, 0x23024028, 0x31248c0a, 0x2548c4a2, 0x378c9723, 0xc9a1000a, 0x28ee684, 0x290c0a3f, 0xa290240, 0x400a47a4, 0x2a85caa1, 0xa95caa54, 0xb5caad42, 0x4f0292ea, 0x702d0c0a, 0x2d2c0b4, 0xe30034, 0x4e30134c, 0x100b4fc0, 0x32848ca1, 0x2a48ca91, 0x3])
set_option maxRecDepth 10000 in
def f_597 : Nat → Nat × Nat := unpackForestF packedNum_51 7 11
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d0001, 0xac056029, 0x2d01584, 0x680b405a, 0x5e02d09, 0x101784bc, 0xc406203, 0x60310988, 0x1984cc06, 0x406a0350, 0x3509a80d, 0x84dc06e0, 0x7203901b, 0x1c80e40, 0xe4472039, 0x3d01e80, 0xe88f407a, 0x8204101, 0x10a08104, 0xd0c08604, 0x20490218, 0x24812409, 0x40920490, 0x491a4812, 0x813c09e0, 0x9e04f027, 0x27853c0, 0x440a2051, 0x511a881, 0xb815c0ae, 0xae05702, 0x902b855c, 0x1640b205, 0x60590ac8, 0x2d8d6c0b, 0x40c20610, 0x61030818, 0x81840c20, 0xc2061030, 0x3281844, 0x940ca065, 0x6903289, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c20170, 0x8c401f0e, 0xc6027120, 0x802f1e0a, 0x37220cc, 0x3f2e0eca, 0x73210cc0, 0x3e12ce04, 0x248d004f, 0x4ad11274, 0xcd412f46, 0xd81375a4, 0xc13f6e4e, 0x1477250d, 0x4f8652e0, 0x78a8ce21, 0x9e8ee623, 0x290e823f, 0x92ea247a, 0xee24fb6, 0xef347bad, 0x234fbed2, 0x84c04113, 0x580a9401, 0xc1415032, 0x1ad00585, 0x40907348, 0x900982c2, 0xd0b24c2a, 0xd83c340, 0xf15c3a54, 0x81848050, 0x4c4c5112, 0x85209139, 0x56951502, 0xc051625c, 0x10178185, 0x1904c62, 0x1a24c669, 0xb4586b14, 0x81874051, 0x3c784d1d, 0xc7c511e9, 0x82141f94, 0xc092105c, 0x49238288, 0x52492890, 0x25a5c949, 0x704c9a10, 0x828a4092, 0x5caa1429, 0xcae542b0, 0xb2d42c15, 0xd2d35c, 0x4d30838c, 0x131938c4, 0x33048ca1, 0x4248ce91, 0x3])
set_option maxRecDepth 10000 in
def l_597 : Nat → Nat → Option Nat := unpackLinksF packedNum_52 packedNum_53 13 6 11 7 7
set_option maxHeartbeats 0 in
theorem rc_597 : dagCheckRootsF m_597 g_597 bds_597 (dagRefF 105 (dagTraceF m_597 s_597 6 f_597) l_597 0) s_597 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_597_0 : treeBlockF 0 16 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_597_1 : treeBlockF 16 32 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_597_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_597_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_597_2 : treeBlockF 32 48 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join nj_597_1 (fun _ h1 h2 => treeBlockF_at nb_597_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_597_3 : treeBlockF 48 64 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join nj_597_2 (fun _ h1 h2 => treeBlockF_at nb_597_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_597_4 : treeBlockF 64 80 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join nj_597_3 (fun _ h1 h2 => treeBlockF_at nb_597_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_597_5 : treeBlockF 80 96 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join nj_597_4 (fun _ h1 h2 => treeBlockF_at nb_597_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_597_6 : treeBlockF 96 105 (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) = true := by decide +kernel
theorem nj_597_6 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := block_join nj_597_5 (fun _ h1 h2 => treeBlockF_at nb_597_6 h1 h2)
theorem nc_597 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_597 g_597 bds_597 105 (dagTraceF m_597 s_597 6 f_597) l_597) k = true := nj_597_6
theorem lb_597 : LowerBin m_597 s_597 g_597 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_597 sub_597 gl_597 rc_597 nc_597

set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0])
def m_598 : Nat := packedNum_54
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020, 0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0, 0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0, 0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def s_598 : List Nat := [packedNum_55, packedNum_56, packedNum_57, packedNum_58, 0xa0a0a0a0a0a0a0a0]
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a0a0, 0x202020a0, 0x2000a0, 0xa0])
def g_598 : Nat := packedNum_59
def bds_598 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_598 : KnownBin bds_598 := by intro b hb; simp [bds_598] at hb
theorem sub_598 : ∀ b ∈ bds_598, m_598 &&& b.1 = b.1 := by intro b hb; simp [bds_598] at hb
theorem gl_598 : ∀ b ∈ bds_598, canon b.1 g_598 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_598] at hb
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x13010440, 0x40081704, 0xc2a580a9, 0x81f0206, 0x8270208c, 0x24020ac0, 0x4180b060, 0x18130604, 0x2490082f, 0x95089282, 0xcc8a5c22, 0xb024020, 0x8372c0b, 0x94c32500, 0x4c32900c, 0x833140ca, 0x20eccc5, 0x210c083f, 0xb110240, 0xf1103444, 0x11044440, 0x8474413, 0x95c52540, 0x4f0212d4, 0x40248c08, 0x5c571715, 0x2d000927, 0x4ad8b486, 0xcc092f02, 0x1b014024, 0x9376c06, 0xa4c72900, 0x3f024edc, 0x40250c09, 0x7c4f1f13, 0x21400947, 0x52e085c8, 0xcc094f02, 0x23024028, 0x31248c0a, 0x2548c4a2, 0x378c9723, 0xc9a5000a, 0x28ee694, 0x290c0a3f, 0x4a291240, 0x400a47a4, 0x2a85caa1, 0xa95caa54, 0xb5caad42, 0x4f0292ea, 0x702d0c0a, 0x2d2c0b4, 0xe30034, 0x4e30134c, 0x100b4fc0, 0x32948ca5, 0x2a48ca91, 0x3])
set_option maxRecDepth 10000 in
def f_598 : Nat → Nat × Nat := unpackForestF packedNum_60 7 11
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d0001, 0xac056029, 0x2d01584, 0x680b405a, 0x45a02d01, 0x101880b4, 0x8c406203, 0xa0350188, 0x9a80d406, 0xc06e0350, 0x3d01b8cd, 0x80f407a0, 0x7a03d01e, 0x19e80f40, 0xc08603d, 0x4302181, 0x1850c086, 0x8a04502, 0x50a28114, 0x51c08e04, 0x20490238, 0xa4812409, 0xc0960490, 0x4d025852, 0x813409a0, 0x9e04d0a6, 0x27853c0, 0x440a2051, 0x511a881, 0xb815c0ae, 0xae05702, 0x902b855c, 0x1640b205, 0x60590ac8, 0x2d8d6c0b, 0x40c20610, 0x61030818, 0x81840c20, 0xc2061030, 0x3281844, 0x940ca065, 0x6903289, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c20170, 0x8c401f0e, 0xc5027120, 0x802f160a, 0x372a0cc, 0x3f3e0ecc, 0x74210d00, 0x5612d404, 0xa48d604f, 0x4ad81275, 0xcda12f66, 0xdc1376a4, 0xe13f764e, 0x1477a50d, 0x4f8652e0, 0x78a8ce21, 0x9e8ee623, 0x290e823f, 0x92ea247a, 0xee24fb6, 0xef347bad, 0x234fbed2, 0x84c04113, 0x580a9401, 0xc1809032, 0x1c110682, 0x2490784c, 0x95091282, 0x90a25c26, 0xb82c2c0, 0xd14c3250, 0x24c36900, 0x583b140e, 0xc44090f4, 0x480d1182, 0xc111283c, 0x541384c4, 0x51515c52, 0x1795c5c5, 0x934862d0, 0x8186c051, 0x4c72901b, 0xc7c4d1d2, 0x82141f93, 0xc092105c, 0x49238288, 0x52492890, 0x25a5c949, 0x714c9a50, 0x928a4492, 0x5caa1429, 0xcae542b0, 0xb2d42c15, 0xd2d35c, 0x4d30838c, 0x131938c4, 0x33148ca5, 0x4248ce91, 0x3])
set_option maxRecDepth 10000 in
def l_598 : Nat → Nat → Option Nat := unpackLinksF packedNum_61 packedNum_62 13 6 11 7 7
set_option maxHeartbeats 0 in
theorem rc_598 : dagCheckRootsF m_598 g_598 bds_598 (dagRefF 105 (dagTraceF m_598 s_598 6 f_598) l_598 0) s_598 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_598_0 : treeBlockF 0 16 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_598_1 : treeBlockF 16 32 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_598_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_598_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_598_2 : treeBlockF 32 48 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join nj_598_1 (fun _ h1 h2 => treeBlockF_at nb_598_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_598_3 : treeBlockF 48 64 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join nj_598_2 (fun _ h1 h2 => treeBlockF_at nb_598_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_598_4 : treeBlockF 64 80 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join nj_598_3 (fun _ h1 h2 => treeBlockF_at nb_598_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_598_5 : treeBlockF 80 96 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join nj_598_4 (fun _ h1 h2 => treeBlockF_at nb_598_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_598_6 : treeBlockF 96 105 (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) = true := by decide +kernel
theorem nj_598_6 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := block_join nj_598_5 (fun _ h1 h2 => treeBlockF_at nb_598_6 h1 h2)
theorem nc_598 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_598 g_598 bds_598 105 (dagTraceF m_598 s_598 6 f_598) l_598) k = true := nj_598_6
theorem lb_598 : LowerBin m_598 s_598 g_598 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_598 sub_598 gl_598 rc_598 nc_598

set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00, 0xaa00aa00, 0xaa00aa00])
def m_599 : Nat := packedNum_63
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200, 0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00, 0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00, 0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0x0, 0xaa00aa00])
def s_599 : List Nat := [packedNum_64, packedNum_65, packedNum_66, packedNum_67, 0xaa00aa00aa00aa00]
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a00aa00, 0x22002200, 0xa000a00, 0x2000200])
def g_599 : Nat := packedNum_68
def bds_599 : List (Nat × List Nat × Nat × Nat) := [(m_527, s_527, 4, g_527)]
theorem kn_599 : KnownBin bds_599 := by
  intro b hb; simp only [bds_599, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_527

theorem sub_599 : ∀ b ∈ bds_599, m_599 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_599, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_599 : ∀ b ∈ bds_599, canon b.1 g_599 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_599, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_599 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_599 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_599 : dagCheckRootsF m_599 g_599 bds_599 (dagRefF 0 (dagTraceF m_599 s_599 4 f_599) l_599 0) s_599 4 = true := by decide +kernel
theorem nc_599 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_599 g_599 bds_599 0 (dagTraceF m_599 s_599 4 f_599) l_599) k = true := by omega
theorem lb_599 : LowerBin m_599 s_599 g_599 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_599 sub_599 gl_599 rc_599 nc_599

set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaaa0000, 0xaaaa0000, 0xaaaa0000])
def m_600 : Nat := packedNum_69
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22220000, 0x22220000, 0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0000, 0xa0a0000, 0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0x0, 0xaaaa0000])
def s_600 : List Nat := [packedNum_70, packedNum_71, packedNum_9, packedNum_72, 0xaaaa0000aaaa0000]
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a2a0000, 0x222a0000, 0xa2a0000, 0x2020000])
def g_600 : Nat := packedNum_73
def bds_600 : List (Nat × List Nat × Nat × Nat) := [(m_303, s_303, 4, g_303), (m_304, s_304, 4, g_304), (m_475, s_475, 5, g_475), (m_527, s_527, 4, g_527), (m_530, s_530, 5, g_530), (m_531, s_531, 5, g_531)]
theorem kn_600 : KnownBin bds_600 := by
  intro b hb; simp only [bds_600, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_303
  · exact lb_304
  · exact lb_475
  · exact lb_527
  · exact lb_530
  · exact lb_531

theorem sub_600 : ∀ b ∈ bds_600, m_600 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_600, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_600 : ∀ b ∈ bds_600, canon b.1 g_600 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_600, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40b8001f, 0x40041180, 0x1930032, 0xc480082f, 0x200229c0, 0x8ab041, 0xa2801448, 0x18812300, 0xc0490809, 0x84500248, 0x928422c0, 0x20249c04, 0x92b0125, 0x6b82cd40, 0xf0125a16, 0x20dc092, 0x1281b07c, 0x406c2b0e, 0x1e6a03c5, 0xdab0d94d, 0xa436d686, 0x121341b8, 0xc1706e2b, 0x5a262b84, 0xc6e2f0dc, 0xb0bc020f, 0x9a961282, 0x4568e0ac, 0x5b522b47, 0xd58c49a1, 0xe2b6b456, 0xae2b15b5, 0x8e57168, 0x81c04e01, 0x70574e4a, 0x252384a0, 0x74e1a89c, 0x109e70d, 0x1a2a0145, 0x92845710, 0x80937406, 0xa4f91426, 0x56472808, 0x12498229, 0x548092d4, 0x2922a424, 0x88b15916, 0x795c4f0b, 0x179162d2, 0x50127e8b, 0x50af2a03, 0x6a4ac521, 0xb2c03454, 0xb417151a, 0x35e546b4, 0x7404a3aa, 0x5e29cbc1, 0x9a2b0138, 0xa2bcd357, 0xb20345e6, 0x253d79ae, 0x486708a0, 0x59d2533a, 0x7692ced1, 0xaeb3b556, 0xc028cd9d, 0x805c6f4a, 0x8edbd2f3, 0xe734ac02, 0xd4a239a5, 0x48c0290d, 0x73c14c77, 0x292ddd2, 0xa4e7b48c, 0xdf41a3d, 0x7f06802d, 0x1a540346, 0x6cfe0d60, 0x420247f0, 0x84921014, 0x3a842510, 0x2249a3f8, 0x9471124e, 0xa2bf9348, 0xb1ad3635, 0xf9367f26, 0x4a244923, 0x87f27522, 0xfd1b4a23, 0x474fe8e1, 0x73fb4d7f, 0xfed75fda, 0xc557f6bc, 0x5a75ae3f, 0x9f6b8ff1, 0x42900b47, 0xb9445428, 0x51250a22, 0x2176842e, 0x50a10bd4, 0x2a02e540, 0x82b95054, 0x2850952a, 0xb42572b5, 0x95ea12b, 0x572c4a85, 0x2a14a162, 0x852f50a5, 0x69d42d26, 0xa80b4ba1, 0x724d6e41, 0xb56b969d, 0x7ae62edc, 0x169f731, 0xa2e0045, 0x30])
set_option maxRecDepth 10000 in
def f_600 : Nat → Nat × Nat := unpackForestF packedNum_74 8 11
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe00c4001, 0x40100824, 0x44111004, 0x4611180, 0x482120, 0x3104c013, 0x15045401, 0x1680562, 0xa016805a, 0x5c216845, 0x6001800, 0x30600180, 0xe8078118, 0x1f807a21, 0x1f807e0, 0xe21f807e, 0x82220807, 0x8602180, 0xb4860218, 0x900a0221, 0x2908a402, 0x2a88a81, 0x2b84ae, 0xb002c00b, 0x4b0b2c00, 0xc80318, 0x304c8232, 0x3400ce13, 0x23900d0a, 0x803a00e4, 0xfe03a2ce, 0x90003f84, 0x1040400, 0x20504241, 0x43090a14, 0x4401100, 0xa440110, 0x24249011, 0x12824a01, 0x12c24b0, 0xc013004c, 0x520130c4, 0x5281481, 0xa252814a, 0x4e053814, 0x968053b5, 0x856c15a0, 0xc017005b, 0x5c097005, 0x5d81741, 0xa05d8976, 0x7c05e857, 0x18015f09, 0x89820608, 0x18586060, 0x62558806, 0x6d81b22, 0x656d81b6, 0xc007001b, 0x1c007001, 0x1c80701, 0x209c8072, 0x7301cc07, 0x7315cc0, 0x647581d6, 0xde27781d, 0x5e247881, 0x5ec07a8, 0xb89ee07b, 0x7c89f207, 0x47de5f60, 0x8c0228, 0x3008c023, 0x23048c02, 0x23808e0, 0xe123808e, 0x90024008, 0x9012400, 0x80920248, 0x50292124, 0xa5409502, 0x2700953, 0xd0a7029c, 0x9e867819, 0xa6027ce, 0x298])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40b8001f, 0x7e340dc0, 0x9b8472a0, 0x84dcfc27, 0x475327e8, 0xd98a7ae9, 0x2476dc8c, 0x25bb2437, 0xefcd0de9, 0xc34ba068, 0x11afda7d, 0xe050bc04, 0x24ab0394, 0x462188c0, 0x3072420d, 0x249283d2, 0x2521349c, 0x68552b0a, 0x194bc309, 0x9801920, 0x400c4801, 0x5120082, 0x60d82ca0, 0x3e0609c0, 0x2923042, 0x8a00811, 0x2a08c581, 0x82cd402d, 0x1016176b, 0x1386c1f0, 0x51d0ac36, 0x80a68794, 0x6b442d58, 0xb11c5222, 0x51168962, 0x128298bc, 0x4078a80e, 0x1f0683ed, 0x82e12134, 0x6c4e5709, 0xd8461b0, 0xa4d4ac2f, 0x381327a5, 0x8bd1d172, 0x26ac60d4, 0xaf19b5a3, 0x46b158d1, 0x6128368b, 0xd899221, 0x42c09c38, 0x7c1a0e03, 0xb8624d0, 0x70e83626, 0x70178e02, 0x15d152aa, 0x48ed281d, 0x3d6a2789, 0xdac92b55, 0xa07cd74c, 0xf036392, 0x2170e427, 0x161f0687, 0x8ac1f028, 0x80ac7011, 0xa6a01453, 0xa60d0464, 0x1b494168, 0x170a5a6a, 0x5422b84c, 0x14268784, 0x29c8c4f9, 0x2415646, 0x989092d2, 0x4564d8a4, 0x79462d27, 0x47280a51, 0x9a824930, 0x8c8e4f92, 0x2394c492, 0xe171289a, 0x15502b89, 0x5501a838, 0x626c260f, 0xaf231464, 0xcaed4954, 0xdb5a596a, 0x52171af2, 0x450488ac, 0x289a2c03, 0x2b8b4171, 0xa8481550, 0xbc174542, 0x94e4826c, 0x157caf2f, 0x6269ac2d, 0x9aab1b51, 0xbab6d653, 0x30138656, 0x44d1901a])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4d6708a9, 0x9549f0c8, 0xf2acbe51, 0x25342485, 0xaaed05a5, 0x5b496a68, 0xd5549a6b, 0xe6d6bad8, 0x80a32b13, 0x2b8c0511, 0xf37a5650, 0xe0171c52, 0x25e734ac, 0x19d4a23a, 0x7949cee9, 0xd233c14c, 0x68f8939e, 0xbf8347d0, 0x60da081a, 0x3d880750, 0x6309a180, 0x26d1e4d, 0x9ec993a9, 0x12a8d95c, 0xba3a9647, 0xd3a61a6c, 0xe9a6bb32, 0x722acdb5, 0x8b53d15a, 0x34d45d98, 0x2d2a01a, 0x82884049, 0xa2189242, 0x814990e4, 0x49a0f834, 0x71144e22, 0xc6b458b4, 0x809239a6, 0x24890510, 0x24894489, 0x50691c97, 0x9a450388, 0x9288e128, 0x89248604, 0xe21c1a4, 0x89226916, 0x41a4a13, 0x2691c4d2, 0xa4eb5c8d, 0x3ed72001, 0x83d2106b, 0x5684291a, 0xa50b84a1, 0xc2f5305d, 0x9ac25169, 0xd61526c2, 0xc57138aa, 0x5eaf2bb5, 0xacd28581, 0x54bd6894, 0xa14e341b, 0xd6cd2679, 0xdb5db769, 0x176ddaf4, 0xcb68bd33, 0x88a81305, 0x4a146572, 0xe54050a4, 0x54542a42, 0x50ab2b9, 0x72a02e51, 0xad4a0a05, 0x42e51850, 0xb962542a, 0x52050b22, 0xa542a82e, 0x5cb12b95, 0x6c8ae558, 0x307b720d, 0x26910453, 0xb744d4d8, 0xc34d5b27, 0xd56eda74, 0x2bc6ad6c, 0xda2acc45, 0x8bd7b176, 0xa0f834be, 0x4c171289, 0xb54502b8, 0x167da24e, 0x2909b801, 0x8a6e0945, 0xbac45554, 0x5e3456d2, 0x4d46dda3, 0x59b76ad3, 0x6f9ad5eb, 0xb8bd3517, 0xb])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := packedNum_76 + packedNum_77 * packedNum_78
set_option maxRecDepth 10000 in
def l_600 : Nat → Nat → Option Nat := unpackLinksF packedNum_75 packedNum_79 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_600 : dagCheckRootsF m_600 g_600 bds_600 (dagRefF 194 (dagTraceF m_600 s_600 7 f_600) l_600 0) s_600 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_600_0 : treeBlockF 0 16 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_600_1 : treeBlockF 16 32 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_600_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_600_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_2 : treeBlockF 32 48 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_1 (fun _ h1 h2 => treeBlockF_at nb_600_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_3 : treeBlockF 48 64 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_2 (fun _ h1 h2 => treeBlockF_at nb_600_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_4 : treeBlockF 64 80 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_3 (fun _ h1 h2 => treeBlockF_at nb_600_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_5 : treeBlockF 80 96 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_4 (fun _ h1 h2 => treeBlockF_at nb_600_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_6 : treeBlockF 96 112 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_5 (fun _ h1 h2 => treeBlockF_at nb_600_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_7 : treeBlockF 112 128 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_6 (fun _ h1 h2 => treeBlockF_at nb_600_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_8 : treeBlockF 128 144 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_7 (fun _ h1 h2 => treeBlockF_at nb_600_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_9 : treeBlockF 144 160 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_8 (fun _ h1 h2 => treeBlockF_at nb_600_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_10 : treeBlockF 160 176 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_9 (fun _ h1 h2 => treeBlockF_at nb_600_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_11 : treeBlockF 176 192 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_10 (fun _ h1 h2 => treeBlockF_at nb_600_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_600_12 : treeBlockF 192 194 (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) = true := by decide +kernel
theorem nj_600_12 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := block_join nj_600_11 (fun _ h1 h2 => treeBlockF_at nb_600_12 h1 h2)
theorem nc_600 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_600 g_600 bds_600 194 (dagTraceF m_600 s_600 7 f_600) l_600) k = true := nj_600_12
theorem lb_600 : LowerBin m_600 s_600 g_600 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_600 sub_600 gl_600 rc_600 nc_600

set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa])
def m_601 : Nat := packedNum_80
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa, 0x0, 0xaaaa])
def s_601 : List Nat := [packedNum_81, packedNum_82, packedNum_14, packedNum_83, 0xaaaaaaaa00000000]
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x222a22aa, 0x0, 0x20202aa])
def g_601 : Nat := packedNum_84
def bds_601 : List (Nat × List Nat × Nat × Nat) := [(m_476, s_476, 5, g_476)]
theorem kn_601 : KnownBin bds_601 := by
  intro b hb; simp only [bds_601, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_476

theorem sub_601 : ∀ b ∈ bds_601, m_601 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_601, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_601 : ∀ b ∈ bds_601, canon b.1 g_601 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_601, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_601 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_601 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_601 : dagCheckRootsF m_601 g_601 bds_601 (dagRefF 0 (dagTraceF m_601 s_601 5 f_601) l_601 0) s_601 5 = true := by decide +kernel
theorem nc_601 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_601 g_601 bds_601 0 (dagTraceF m_601 s_601 5 f_601) l_601) k = true := by omega
theorem lb_601 : LowerBin m_601 s_601 g_601 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_601 sub_601 gl_601 rc_601 nc_601

set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa, 0xaaaaaaaa])
def m_602 : Nat := packedNum_85
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa])
def s_602 : List Nat := [packedNum_86, packedNum_87, packedNum_19, packedNum_88, packedNum_89]
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa2a0aaa, 0x20202aa])
def g_602 : Nat := packedNum_90
def bds_602 : List (Nat × List Nat × Nat × Nat) := [(m_477, s_477, 5, g_477)]
theorem kn_602 : KnownBin bds_602 := by
  intro b hb; simp only [bds_602, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_477

theorem sub_602 : ∀ b ∈ bds_602, m_602 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_602, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_602 : ∀ b ∈ bds_602, canon b.1 g_602 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_602, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_602 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_602 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_602 : dagCheckRootsF m_602 g_602 bds_602 (dagRefF 0 (dagTraceF m_602 s_602 5 f_602) l_602 0) s_602 5 = true := by decide +kernel
theorem nc_602 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_602 g_602 bds_602 0 (dagTraceF m_602 s_602 5 f_602) l_602) k = true := by omega
theorem lb_602 : LowerBin m_602 s_602 g_602 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_602 sub_602 gl_602 rc_602 nc_602

set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa])
def m_624 : Nat := packedNum_91
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
def s_624 : List Nat := [packedNum_92, packedNum_93, packedNum_39, packedNum_94, packedNum_95, 0xaaaaaaaaaaaaaaaa]
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a2aaaaa, 0x222a22aa, 0xa2a0aaa, 0x20202aa])
def g_624 : Nat := packedNum_96
def bds_624 : List (Nat × List Nat × Nat × Nat) := [(m_475, s_475, 5, g_475), (m_476, s_476, 5, g_476), (m_477, s_477, 5, g_477), (m_579, s_579, 6, g_579), (m_597, s_597, 7, g_597), (m_598, s_598, 7, g_598), (m_599, s_599, 5, g_599), (m_600, s_600, 8, g_600), (m_601, s_601, 6, g_601), (m_602, s_602, 6, g_602)]
theorem kn_624 : KnownBin bds_624 := by
  intro b hb; simp only [bds_624, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_475
  · exact lb_476
  · exact lb_477
  · exact lb_579
  · exact lb_597
  · exact lb_598
  · exact lb_599
  · exact lb_600
  · exact lb_601
  · exact lb_602

theorem sub_624 : ∀ b ∈ bds_624, m_624 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_624, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_624 : ∀ b ∈ bds_624, canon b.1 g_624 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_624, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x80411001, 0x6c00e2b, 0x42d802, 0xe2b80413, 0xc0105601, 0x3598098c, 0x6026b501, 0xd8aa0106, 0x381b1b40, 0x807c00ab, 0xf0102f80, 0x40b8209, 0xa40a0560, 0x2a178150, 0x54054330, 0x196800c3, 0x35031180, 0xa932054, 0x5241527c, 0x54b302a, 0x8cc0a96a, 0x4458015, 0x5708c12, 0x252d80a, 0x2d04a96, 0xc1402e05, 0x5a8282c, 0xc0a13305, 0x84d41606, 0xe02819c2, 0x7a680bcb, 0xb0142ae1, 0xc92c0641, 0xc40a1660, 0x6a1b8350, 0x3e0d4990, 0x3528c1a9, 0xac86a528, 0x1ac550d4, 0x4903d2c0, 0x50b387c, 0x4d02007c, 0x285a840, 0xa5610c97, 0x8452b821, 0x12108696, 0xc2415605, 0x890c482c, 0x60512702, 0xc6cc2635, 0xb02893c4, 0x805d0512, 0x80500bc2, 0x40ae8a55, 0xc02815e1, 0xa117855a, 0x6115eb00, 0x598d8285, 0x360a1598, 0x2d96c16c, 0x5a05b8d8, 0x142b48a1, 0x4ae2856a, 0xc59e014, 0x1660512d, 0xc642d432, 0x13302896, 0xc3406d05, 0x4d80680d, 0xe1a0b68d, 0xd6c03416, 0x60d11886, 0x446c1beb, 0xb8688da3, 0xa2b70d11, 0xf80a2671, 0x289a875a, 0x6b1dcab0, 0x148b60a2, 0xa20f4110, 0x3d2441e8, 0x1ac7a490, 0x1fc22029, 0x4883f944, 0x8fe9207f, 0x270052b3, 0x8526842, 0x40d9089f, 0xc4402600, 0x2598890a, 0xa2252b11, 0x94cc44a5, 0xb1129a88, 0x81452202, 0x98908cc4, 0x42b51215, 0x8c440662, 0x2a554950, 0x56256369, 0x990bc441, 0x2b933198, 0x4e16c221, 0x5f0884ce, 0x222b393c, 0x4f85007c, 0x80207ca0, 0x15428c2b, 0xca44d852, 0xcb214619, 0xc53a7c29, 0x4598a32a, 0xa2aab315])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x32cc5556, 0x695d154a, 0x1a662ba3, 0x54b12dc5, 0x8eb39631, 0xf85a07c2, 0x20ccb42, 0x462dc120, 0xb90725c0, 0xa3972d58, 0x5c14b2e0, 0x1b0b82ae, 0x2fa3617c, 0x8ae5c15b, 0x16e098b8, 0x95630c2b, 0x8c32cc61, 0xd2d18695, 0x861a6630, 0x69a8c98d, 0x72dc1618, 0x70ac6645, 0x319c574b, 0x756633a3, 0x98cead46, 0x4c2316e1, 0xda6a3543, 0xa7154d32, 0x5634e369, 0xd90bc5b9, 0x2b9b3198, 0x6e06c2dd, 0x1f0b74ce, 0x378be1bc, 0xf85bd67, 0x20dce1, 0x45738d26, 0x4e36d472, 0xa2d1ccd3, 0xc71c5a39, 0x2da8e96c, 0x638e351d, 0x3ace7635, 0x81dc1f0e, 0x83b3ba3, 0x98f10ac0, 0xcab31e51, 0xd47a16c3, 0xe2198f2a, 0x673de369, 0xf90f878d, 0x1f9f25f0, 0x7e056004, 0x9a8fd07a, 0x3f5a91fa, 0x8cc7eb6a, 0x1f8534fd, 0x15740cb3, 0xfc2ce7e, 0x1ad20c1f, 0xc841353f, 0x8da9086c, 0x642c9a9f, 0xc8d485b5, 0x3a1c4d4f, 0x8473f2b, 0xb5110cc0, 0x4930a241, 0xb28936e4, 0x2219d128, 0x6845e3e2, 0x110d48bd, 0x2f234059, 0x88933468, 0x5711d028, 0x474b223c, 0x2d890568, 0xa3a9b11d, 0x16c4449f, 0x1112a692, 0x93224c53, 0xe9415c49, 0x41b1112a, 0xb4ab3c25, 0xd0288895, 0xea5a9b12, 0x8466444a, 0x7d308d49, 0x44b3a225, 0xa09a4644, 0x695c1358, 0x6b4d2be2, 0x39028889, 0xb6272591, 0x9ce784e4, 0x4d5116a2, 0x4f9b327c, 0x6b688b53, 0xa840d111, 0x364445b5, 0x1446d8a2, 0x6332899e, 0x8a406244, 0x1b94904, 0x65222ca9, 0xd0da88d6, 0x29a1b94, 0x696253c3, 0xb1518d8a, 0x34b62a35, 0xdca696d5, 0x9b1b94d2, 0x67536b72, 0x590f888d])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := packedNum_97 + packedNum_98 * packedNum_99
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xbe2b25c1, 0x88d6a564, 0x5ad5d28a, 0x425a23, 0x2ccb0026, 0x2c25a961, 0xa6a58533, 0x5600ccb0, 0xb32cc5b, 0xab406e58, 0x99d682d, 0xc5ac3e2c, 0x4d6b5d7, 0x22dc0916, 0x8575b89, 0x51712660, 0xc8ba2e40, 0x7eb917c5, 0xe251d712, 0x785deb82, 0x77af8bbd, 0xba2e252d, 0xbd97c5ec, 0x58d7baf8, 0x5fd3a2e2, 0x2cec016c, 0x3041f171, 0x96b60a3e, 0x185028b8, 0x4b6b0a9f, 0xec44555c, 0x2d2d712d, 0xc62dba2e, 0x16c2c5b7, 0xb31c4d57, 0x8b63639a, 0xd1716d6b, 0xc633b240, 0xe0ca07c5, 0x285f1942, 0x555c636b, 0x718decc1, 0x1300216d, 0xce25666c, 0x1599c4b4, 0x67caeb36, 0xd8cda57, 0xb439e1a1, 0x2466d2d, 0x1266d2, 0xc23b4c05, 0x6d456869, 0xe15da709, 0x469c2db4, 0x72acd626, 0xbb5cd15a, 0x301569e2, 0xa9b12b4d, 0xc5333625, 0xaed30186, 0x4c559b58, 0x666dc2eb, 0xb96a8db9, 0xb336f199, 0xdbd6a6de, 0x1b5a62cc, 0x6fa2ab7c, 0x4ccdf46d, 0xb845b9a6, 0x56770a2a, 0xdc52f8d3, 0xd260024d, 0x4e445771, 0x4d35c76b, 0xa72a3539, 0xd6cce3c5, 0x539ada9c, 0x835671e3, 0xf1c7acee, 0x4a383a45, 0xac0093b7, 0xad599d52, 0x6a75c363, 0xd52cceb5, 0x36bb5155, 0xead6776a, 0x9f1dd2f8, 0x49fbba, 0x494f0166, 0x3c2d29e1, 0xc55785b1, 0x5e06b4f0, 0x9b33cc0d, 0xaf036a79, 0x2d59e906, 0x57822d3d, 0xacef603, 0x980251de, 0x81647bc2, 0x5df10b8f, 0xccb63de1, 0xb6f9e787, 0xec091ef0, 0x5d7d8b63, 0xf92ccf78, 0xb33f25a9, 0xf785f7e6, 0x905ef2cc, 0x7f9b73fc, 0x2ceff459, 0x4051f1ef, 0x96a80ab4, 0x6052bcf7, 0xc1abded4])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x703b6681, 0xed6def6a, 0xb82c9a3d, 0xd6c8f7b6, 0x341adb20, 0x80627beb, 0xb2112d90, 0x46b64231, 0xdb0806c8, 0x201ba100, 0x6e840b6c, 0x108dd081, 0xb3c215ba, 0xe0707be, 0x5f21c0f9, 0x7beb5438, 0xad710045, 0x80252def, 0x16a88c0a, 0xa244cd12, 0xc36c4659, 0xd11a6689, 0x255e292d, 0xc8ac3180, 0xc2e91604, 0x3c5c1b22, 0x817c8ac3, 0xae308f91, 0xcc124561, 0xdb1997c8, 0x6d1962b0, 0x4b8ac37c, 0x396e915b, 0xbe472df2, 0x15b618e6, 0xd5a3d06b, 0x8adb1c7a, 0x26915b6b, 0x45715641, 0x12490cb1, 0xa432dd22, 0xe33c8717, 0x9240708a, 0x5f2480f, 0x58ae36c9, 0xb8df2605, 0xa80256e2, 0x815a93c0, 0x764f2ad2, 0x5a3ca41, 0xbb2a36a0, 0xa95aa556, 0x35005a5c, 0x5927b2c0, 0x354b2daa, 0x2c037966, 0xf65826b, 0x979b54bc, 0x6cd2c137, 0xcc41b658, 0x367988b6, 0x2586d52c, 0x81accc0d, 0xb3313499, 0x119a6626, 0xa9adb6cb, 0xd26b2c46, 0x6802d5e6, 0xb5b9be3, 0xf67106a0, 0xc9ad4e44, 0x6b388379, 0xec0f6712, 0x379d9ad4, 0x716ad389, 0xaecf4176, 0x38b579e8, 0x18c018af, 0x9fc1a4fc, 0xd93f974, 0xd0258281, 0x1709f833, 0x2842f942, 0x2be5091f, 0x93f06ba1, 0x2192890a, 0xca243a51, 0xe0db4497, 0x7d1c5967, 0xf1639f83, 0xd2912693, 0x4c305229, 0xcf4996ca, 0x2c1c27e2, 0x7ca583e5, 0x96af94b4, 0xaa4fc5ae, 0x4d964a6c, 0x9f29b2e9, 0x9f8b6d36, 0x2df50065, 0xcfcd867e, 0x935a8c1a, 0x27e6c751, 0xdb654d1d, 0x93f367a9, 0x35f2a98f, 0x49f9b5d5, 0xc0715603, 0xc5584d2a, 0x6354ab09, 0xf2ac6c95, 0xf9b7d591, 0x15a2649])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := packedNum_101 + packedNum_102 * packedNum_103
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := 0x0 + packedNum_99 * packedNum_103
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := packedNum_100 + packedNum_104 * packedNum_105
set_option maxRecDepth 10000 in
def f_624 : Nat → Nat × Nat := unpackForestF packedNum_106 10 11
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb20001, 0x3e081a14, 0x10008020, 0x40822001, 0x8608c004, 0x260011, 0x6098004c, 0x2900130, 0xa480520, 0x31041880, 0xcd706408, 0x40025140, 0x20a8005, 0x2b0215, 0xae0857, 0x2c00160, 0xb000580, 0x2c001600, 0xb4085808, 0xd8416c00, 0xa005d002, 0x17450b, 0x620031, 0x18810c4, 0x6300318, 0x19400c61, 0x65083280, 0x9c00ce00, 0x10033941, 0x400e2007, 0x38801c, 0xe20071, 0x438841c4, 0xe800730, 0x3b001d02, 0xec287600, 0xd821ec00, 0x8007c003, 0x1f040f, 0x800040, 0x2004100, 0x8400420, 0x210c1080, 0x90044800, 0x44012200, 0x20048822, 0xc0124089, 0x498824, 0x12e2097, 0x4d8026c, 0x136009b0, 0x4d8026c0, 0x3e009b10, 0x30027c71, 0xc10a6005, 0x2a0c14, 0xb4045a, 0x22d4016a, 0xb6005a8, 0x2e8016c2, 0xba005d00, 0xe8117400, 0xf005d882, 0x8017e38b, 0x10630431, 0x19800c8, 0x6600330, 0x19820cc0, 0x68003400, 0xa000d000, 0xb0634061, 0x600d9086, 0xc36c71b, 0xe80071, 0x3a011d0, 0xe904748, 0x3a851d40, 0xef007780, 0xc001de08, 0x500780a3, 0x401ea00f, 0x7a883d, 0x31f200f9, 0x7e003e4, 0x20000fc1, 0x82804005, 0xc390504, 0x88043442, 0x21911008, 0x450022, 0x114148a, 0x4641232])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11a148d0, 0x47c023e0, 0x23008f88, 0x8c524601, 0x90094024, 0x86252492, 0x9c044c, 0x274013a, 0x89d024e8, 0x27a013b0, 0x9e804f40, 0x7c393d04, 0x28051402, 0xc014504a, 0x2518028, 0x14700a3, 0x51c128e, 0x14814a40, 0x534029a0, 0x4d00a680, 0x4c129a31, 0x400aa005, 0x402a8095, 0xaa8a55, 0x32b4115a, 0xaf80570, 0x2c6015f1, 0xb20e58c1, 0xd6296b00, 0x8805c012, 0x6017108b, 0x865cc02e, 0x17600b9, 0x5d822ec, 0x17810bc0, 0x5f002f80, 0x7f0cbe06, 0x8130401, 0x300c1806, 0x40306118, 0xc28861, 0x93120189, 0xc90c624, 0x33001980, 0xcc006600, 0x30119800, 0xd0066803, 0xa019a0cc, 0x80674233, 0x199f00cf, 0x688033e, 0x1a208d10, 0x69013480, 0xc218d2ba, 0x20039001, 0x800e4007, 0x8039011c, 0x8e50072, 0x39801ca, 0x4e608730, 0x3a201d00, 0xe9007441, 0xa409d200, 0xb0074c33, 0x401d610e, 0x8076813b, 0x1db14ed, 0x878003c0, 0x9e400f00, 0x79483c80, 0xed00f680, 0xc083da19, 0xa04fc047, 0x403f611f, 0xfe8c7f, 0x4060a03, 0x90202810, 0x40e02050, 0x38281c0, 0x12020805, 0x70082454, 0xc020e010, 0x2838841, 0x217010b, 0x285c042e, 0xa20010b9, 0x88404400, 0x25011088, 0x94044a02, 0x50112808, 0x8144a0a2, 0x1138a89])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := packedNum_107 + packedNum_108 * packedNum_109
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4580a2c, 0x5168c8b4, 0x4681a330, 0x1e888dc6, 0x82024101, 0x10090414, 0x80242092, 0x80910348, 0x32470123, 0x2934048e, 0x24e11268, 0x94804a40, 0x6a0d2930, 0xb404da02, 0xd0136809, 0x404da226, 0x138809c, 0x14e21a71, 0x53a809d0, 0x4ec12750, 0x3c809e01, 0xfc027915, 0xf089f804, 0x40a82013, 0x80a0c850, 0x128b0945, 0xa3c051a, 0x28f0d478, 0xa4805240, 0x92054900, 0x4c552602, 0x8054c00a, 0x45532029, 0x94f02a6, 0x35422a9f, 0x15482a98, 0x55412aa0, 0x5606ab00, 0x5e0aaf01, 0x880ac015, 0x432b1255, 0xb00257, 0x2c20161, 0xb081584, 0x2c309618, 0xb14158a0, 0xcd01630e, 0x34059a02, 0xe016682b, 0x59c32c, 0x16a02b5, 0x5aa0ad5, 0x56b00b58, 0x5b602d61, 0x6d80b6c0, 0xc002db15, 0x10eb8025, 0x22ae9017, 0x80bb815d, 0x2ef0977, 0x4bc405e2, 0x2f301788, 0xbcc35e60, 0xf6117b00, 0xe805f402, 0xd097d06b, 0x5fe0af, 0xd8000c0, 0x6060300, 0x18188c0c, 0x60e03070, 0x880cc1c9, 0x2c031601, 0xb00c5806, 0x203160d8, 0x84c64063, 0x31b018c, 0xc6c2636, 0x31d058e8, 0xcd8263cc, 0x39019c02, 0xf806722b, 0xe119f00c, 0x81684033, 0x1a190d0, 0x696034b, 0x9a584d2c, 0x6a6034d1, 0xa980d4c0, 0xaa035309, 0xa86d5406, 0x1b5801a])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d6c06b, 0xb5b01ad, 0x4d7006b6, 0x35e01ae0, 0xd7896bc0, 0x6b01b388, 0xac06d603, 0xb01b580d, 0xc06d6036, 0x5b582da, 0x56da0b6c, 0x1b982db8, 0x6e803740, 0xbc82dd05, 0xf82b7a09, 0x200e0436, 0x8138401c, 0x4e18070, 0xeb8801c3, 0xe944710, 0x3a905d48, 0xea857540, 0xaf01d780, 0xcc075e23, 0x421d982e, 0x377803b, 0x1df8aef, 0x78803c4, 0x1e204f10, 0x78c03c60, 0xe382f181, 0x9043c801, 0x880f4017, 0x203d101e, 0x2f4457a, 0x3d701eb, 0x2f5c67ae, 0x3de0dee8, 0xf9c47c23, 0xeb09f580, 0xb427da03, 0x1f782f, 0x107e003f, 0x2000efc, 0x80e0407, 0x6038101c, 0x81804071, 0x6010300, 0x20040c12, 0x80104008, 0x80410120, 0x1050082, 0xc14020a, 0x50540828, 0x417020a8, 0x64082e1, 0x29160ca1, 0xb8085c04, 0xe1e17010, 0x4086a042, 0x121a810d, 0x8720435, 0x21c810e4, 0x8b224398, 0x2f051741, 0xc0046002, 0x30518068, 0x468023, 0x91a008d, 0x46c0234, 0x31b018d8, 0xc6e22368, 0x1dc38ec0, 0x7e063d09, 0x408fe14, 0x11a40812, 0x4090e148, 0x2448122, 0x9122489, 0x64681234, 0x91c0c8d0, 0x4b8323c8, 0x3614980e, 0xe8127409, 0xc0c9d064, 0x8727c093, 0x4a2024f, 0x12887944, 0x4a902548, 0x2a409520, 0xa9025481, 0xa829520c, 0x256012])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := packedNum_111 + packedNum_112 * packedNum_109
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := 0x0 + packedNum_109 * packedNum_109
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := packedNum_110 + packedNum_113 * packedNum_114
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x82605c01, 0x1f21c0d, 0xcb606651, 0x1d9c40d, 0xe7d83f3c, 0xe12d1008, 0xb5c02bab, 0x5266cd05, 0xdb8c4dda, 0xf93f7509, 0x2dee28ee, 0xa8abc445, 0x8f2715b8, 0xaed2e536, 0x5b9b9abc, 0x7d8af383, 0x26004112, 0x4056018, 0x59c0c0cc, 0xe2b81f, 0x2d80206c, 0xf15c05, 0x56602633, 0x40bad405, 0xa3281b15, 0x80746d02, 0xe1300308, 0x40242a00, 0xa0e80686, 0xe0201f00, 0x927c044b, 0xd0040680, 0x502b00a0, 0xb4120570, 0x5c19c270, 0x660c4ab8, 0x3f2ce1a1, 0x210845a8, 0x2524311d, 0x93c4b49c, 0x13d2b09c, 0x4b430a57, 0xcc96c63, 0x26719d33, 0xc764d43a, 0x62d8f09a, 0xe3f46b1e, 0xa14883ac, 0x60582f02, 0xb0d40b86, 0xf0384c81, 0xf1490749, 0xa81f2cc0, 0x86330405, 0xc00c3540, 0x32d001a8, 0x540662a0, 0x222c00c0, 0xb6046090, 0x13258094, 0x5982805c, 0xa8b5052, 0x4d415a66, 0x581b02d, 0x2680bcbe, 0x320d818, 0xc2306696, 0x41484a05, 0xc1b8350c, 0xe0dc9906, 0x928c1c13, 0xc8745283, 0xe4550eca, 0x80180881, 0xf89207a5, 0xd02007c0, 0x36158414, 0x2e0a82d0, 0x444ac219, 0xae08c968, 0xe056114, 0x598482ac, 0xdd33092, 0x2cc0e856, 0x98d5838, 0x5d135b3, 0x4510bc28, 0xaf0a657, 0x41c96615, 0xd178442d, 0x6162b08a, 0xead02d56, 0x50bf5a45, 0x9560182b, 0x8055ac02, 0x48360af5, 0xd82a96c1])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaf5b0598, 0x6c16c360, 0x5d8d82e1, 0x360b35b0, 0x1296c0c8, 0x9e0564b0, 0x982a8c5, 0x2cc2b155, 0x8ca5a864, 0x2660cd2a, 0x464d41d, 0x9b203c19, 0x40f84615, 0x1b42b09, 0xd1a4370d, 0xc2dc3596, 0x28dd1886, 0x846c16a3, 0xb8718da3, 0xceb70e51, 0xc0353601, 0xd41b06d6, 0x6c1b4b60, 0x6fad82ec, 0x3e0df580, 0x1797c100, 0x5f0734d0, 0x802b0eb, 0xca1685a, 0xee55830, 0x965194ad, 0x414ca39, 0xdba0769d, 0x83d0441c, 0x89107b28, 0x41f5240f, 0x2883f84, 0x41029108, 0x8542092, 0xc03c2c81, 0x693a1089, 0xf832a781, 0x44150864, 0x642149a0, 0x230881ea, 0x1307c550, 0x47856220, 0x558940cc, 0x26d2b930, 0xace4ea67, 0x1121589f, 0xa56228b3, 0x88c4b445, 0x93511a99, 0x82cd6823, 0x5145d8d, 0x622caa92, 0x2acc48c6, 0x61275a89, 0xa846170b, 0x94962aa4, 0x4a3291a5, 0x2c4bc6d2, 0x32178890, 0x66254331, 0x900a84d4, 0xb6116190, 0x45024270, 0x1d0960c8, 0x278be11a, 0xe848854, 0x1401f092, 0xa7c268aa, 0x45c0c850, 0xc2b91005, 0xc5306728, 0xa598a92a, 0x72c13315, 0x902859d6, 0x21485508, 0x2a6c22cb, 0xd0a72c85, 0xa13e11a5, 0xaa520452, 0x545988b0, 0x6a2aeb31, 0x5b0d8565, 0x3294e154, 0x57455234, 0x1b4ab8ca, 0x2280a95f, 0x2dc55146, 0x165154b1, 0x1642d03e, 0xab2e857, 0x93216a5f, 0x82d8642c, 0x4098b704])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := packedNum_116 + packedNum_117 * packedNum_118
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x632c1618, 0x20cc6685, 0xb9b0558d, 0xea6736d2, 0x18e0ace6, 0xeca39701, 0xae5e14b2, 0x8056cbd2, 0x393062b9, 0xba6ac5c8, 0x36172150, 0x5fc6c2f8, 0x158ba088, 0x310ab186, 0x4ac62966, 0x18e968c6, 0x26a32133, 0xbe0d865, 0x22b9931b, 0xa6315533, 0xf198ce2b, 0xa342b319, 0x308c68d6, 0x6990594d, 0xb455354b, 0xb4d08ca6, 0x51aa1af1, 0x286a0443, 0x86058b80, 0x663642f1, 0xda8cc698, 0x2a174050, 0x62024350, 0x1b0c60c8, 0x314121b8, 0xf864074, 0x1be5f0de, 0x8242f80a, 0xcc05860, 0x83219e15, 0x86807435, 0x4550e10f, 0xa38d261b, 0x88b472b6, 0x39d71a8e, 0x24573b6b, 0x68e669a7, 0xa5b31cf1, 0xd47536a3, 0xd8d58e78, 0x7c3a9ad1, 0xe4498770, 0x3c1df1c0, 0x788563aa, 0x59cf60cc, 0x3ca331f1, 0xad479d66, 0x9e85b0f5, 0xc6d3ce32, 0xf20a87b, 0x43e1e61d, 0xc7d17c3e, 0x64f4fc0a, 0x7408a689, 0x52ce8215, 0x520ed690, 0x6c6a429b, 0xb50face8, 0xf41e83a0, 0xa47f26a3, 0xda8ff6, 0x56406332, 0x32cc7e8, 0x9e20c1f1, 0x8194c0e0, 0xd990826a, 0x3f82b212, 0x6ac85935, 0xa001590c, 0x8544389a, 0xc1402c80, 0xd04805, 0x45181f26, 0x80f8d806, 0x7444331f, 0x90d48b06, 0xfa384cd1, 0x295348c9, 0x5c4f2aa9, 0xb0ada525, 0xbe9795d4, 0x6659d322, 0x514e0b5a, 0x406a69eb, 0xada0ed65, 0xa1b6b505, 0x599478cc, 0x562b3a99])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xad6ae56a, 0x83e1955e, 0xa6144836, 0x8fe4d289, 0x62ca28db, 0x8bc7c45, 0x405918ad, 0x446c2f23, 0xf2c88e81, 0x62425b11, 0xf15c4893, 0x5120ad08, 0x741e23c0, 0xd87e84c0, 0x2a091242, 0x6c498a60, 0x274c8299, 0x36250571, 0x939504a8, 0x1b0542b8, 0x4af3c04d, 0x2a896814, 0x116590a4, 0x1444b936, 0x42502a94, 0x89914a07, 0xa9213e48, 0x85188b28, 0xa4c2330a, 0x602898c6, 0x40a85901, 0xb8144b8b, 0x501f0e80, 0xd2320725, 0xe89b5704, 0x635e05aa, 0x144debe2, 0x358a00c0, 0xa032051, 0x9ad64068, 0x9139028, 0x4e8b2036, 0x4c89d96c, 0x2799e044, 0x954166b4, 0x93e26a2c, 0xc2627ed9, 0x8a10343f, 0x130fe07, 0xc511b220, 0x6cf0a2b6, 0xd0420594, 0xd0322680, 0x890107c6, 0x28372901, 0xb29a1555, 0x920914b8, 0x6e53436a, 0x502c4a70, 0xb60b4595, 0xaa16d54c, 0x1b9552dc, 0x55eb72ad, 0xd8a7860, 0xb85b14f, 0x56c54636, 0x1512c0a9, 0x43e2a458, 0x8ad17056, 0xf1f15b2f, 0x855eb422, 0x80caa956, 0x6aba5151, 0xe1694c4a, 0x95466d29, 0x66342af1, 0xe88a8741, 0xaf9d14ba, 0x66580132, 0x2724cb28, 0x33ace598, 0xb6a6b5a9, 0x5a9612cc, 0x58d332c4, 0x8d8b226a, 0xac65945d, 0x6e598b6, 0x42b2cab4, 0x4122d25b, 0x8b187458, 0x24916b0f, 0xc0acba05, 0xd0a8b657, 0xa2dc0905, 0x79245881, 0x5c2a268b, 0x980f85c0, 0x8e888462])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := packedNum_120 + packedNum_121 * packedNum_118
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := 0x0 + packedNum_118 * packedNum_118
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := packedNum_119 + packedNum_122 * packedNum_123
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xce129160, 0x3f5c499a, 0x7628eba9, 0xb1af452d, 0x339655f8, 0x5ad812ce, 0x61cb6b08, 0x696c496f, 0xb1ad858a, 0x369641b1, 0x5916d685, 0xe33a9919, 0xecbc6d64, 0x4051998d, 0xc5ccba2e, 0x7ae0ba17, 0xc0b55d17, 0xcd7c5e2b, 0xf17b2e8b, 0xf6be2f85, 0xa82ec6c5, 0xd65f05d2, 0x6c5fd3a0, 0x820f8c01, 0xb62fe581, 0xc1c7c1b0, 0x5030af8, 0x29cb230a, 0x4f846974, 0xb0055186, 0x1d0bc0a, 0x91208c54, 0x4aaad212, 0xa3615623, 0x3175888a, 0x81b0ba2f, 0xb6e8c317, 0xb318df18, 0x713544c2, 0xd18f6acc, 0x503e3240, 0xf8ca9706, 0xad1b1962, 0x6c462be2, 0x1708aa8c, 0xaaafa525, 0xbc95d660, 0x171568ac, 0x450220bb, 0x4cab474, 0x33c1599b, 0x257464ab, 0x9a34b6d0, 0x12b23415, 0xcea5a67, 0x855459ad, 0x467caeb3, 0x10d8ce06, 0xa3459e1a, 0x20241642, 0x55a6028d, 0xd00c3600, 0xce8e0576, 0x6c559710, 0x666f4b33, 0xc4acee0a, 0x25b4e11d, 0xd50576a4, 0x559ab0b6, 0x6be2bb5a, 0xad08f15c, 0xb58991a8, 0x3456b024, 0x9ae2a8d7, 0x83323a15, 0x48f9565c, 0x6599b12b, 0x66c8b52e, 0x58aed9a6, 0xea3e155b, 0xc1666dc2, 0x99ba8ccd, 0xf2b53775, 0xa8dcb546, 0xe6195b92, 0x556f836a, 0xbb8cadfc, 0xa3811b5, 0xd98156b4, 0x5b9b828c, 0x70e2ab84, 0x288d7014, 0x35e051b9, 0x1546d40c, 0x1bf2c8dd, 0x4be3765d, 0x8e1a6471, 0x2d69c749])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa7322d39, 0x1acee7c6, 0x6b9115dd, 0x5c6a729a, 0xa9cd6cce, 0x41ab39cd, 0xb4e735a7, 0xa45f1cb8, 0x70721263, 0xce8f0e9c, 0xb33aa559, 0xee567764, 0x5a9d6acc, 0x75c363b1, 0x8caed455, 0x3b71b5d6, 0x174768b2, 0x1dd2f8eb, 0xc1ebbc9f, 0xe8104d12, 0xa19d230a, 0xa780b32e, 0x86d4f2b5, 0x3bd7169e, 0xc02d7b6b, 0x290307a1, 0x89a53c29, 0xaaf1b627, 0xcc0d5e48, 0x66784b33, 0xe906af3b, 0x1abd4d59, 0xf11667b0, 0x5de42c8, 0x26c0d862, 0x7e6d833, 0xbde14d04, 0x5713c2a, 0x5f50b6f9, 0x2fbf017, 0x6bb0677f, 0xa599a00d, 0xa804b3bf, 0x66a30216, 0xcc12d4e0, 0x535b795a, 0x9a0c6d70, 0x6eb3c1f5, 0xd70fd6a8, 0xa01b221a, 0x5c7c0b20, 0xf00a0f88, 0xb60a2171, 0x19c6c7cc, 0x91f4cf0, 0x2402a3ec, 0x2d845864, 0x3e2151f7, 0x1a0c80b, 0x88b0aa4e, 0x4b30a215, 0xcfd16a7e, 0x15a9fbac, 0x8144322f, 0x908afb86, 0xbf21343, 0xa497f92, 0x65ff6dcf, 0xa3e4011, 0xab01d688, 0xf4174440, 0x35814af3, 0xfe2cd038, 0x9a410d99, 0x6b6482c, 0x18a0e6d9, 0x16832c20, 0xdb0a06c, 0xc2c1ba15, 0x16e85cb6, 0xa198dd0c, 0xc364355b, 0x90896c16, 0x75b2128d, 0x8443042, 0x30c10906, 0xe4381c21, 0xf17c8743, 0xa2028f90, 0x4eb44355, 0x9b100458, 0x441a5780, 0x6580cb2b, 0x598d10d4, 0x3a4005d0, 0x1181586b, 0x1ad7a0cf, 0x898b3346])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := packedNum_125 + packedNum_126 * packedNum_118
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2cd14266, 0x4485a97b, 0x86589533, 0x6270dabd, 0x4b744a05, 0xe1a0158a, 0xa06c3f02, 0x32c00e93, 0x507e6e83, 0x5a6611d0, 0x58635a82, 0x9c670cb1, 0xc835c5e1, 0xdf1a86d8, 0x824ca370, 0x467809f3, 0x128efe9, 0xa5c5052a, 0x1e3618e1, 0xda63f6c7, 0x901b5bd0, 0x8cb21455, 0xc8f19e0f, 0xc6f92e36, 0x22c09926, 0x4920d01f, 0x9169740d, 0xa1822e0d, 0xc1a43645, 0x18f91817, 0x20835f23, 0xb0648cc1, 0xf08d0e84, 0xb8324685, 0x34200168, 0xbe0c89e0, 0x654181f1, 0x690cc468, 0x36c6d194, 0x1b0144de, 0x1e0690e8, 0x7849e468, 0x6e8f114c, 0x474df239, 0x8358eebe, 0x23e6ad1e, 0x49a3c653, 0xa1e01590, 0x8114b203, 0xe70c9926, 0x32c4f213, 0xf48a5ba4, 0x212491a2, 0xf2480e12, 0x28be4921, 0xf90cc6c9, 0x251b203a, 0x555b024c, 0x370bb260, 0xa4c04515, 0xcc568ed, 0x5105d8b9, 0x91a323fe, 0x2b0cc74, 0x8840964f, 0x85b4e02b, 0xa512acb6, 0x42b40895, 0xcb785a4e, 0x5693a2a, 0xd4e82aca, 0x46d52905, 0xecad5aa5, 0xc817955a, 0xde5806a3, 0x1c1ecb80, 0x6ac50674, 0xc04de5d2, 0x457949ec, 0xeb29ae49, 0xb347059d, 0x32367985, 0x19a656d5, 0x9b2354d5, 0x26a3d016, 0xcb24f47c, 0xb667b0a6, 0xa5a6d4c5, 0xc0acb71a, 0xa3e0351e, 0x2d9a5e07, 0x597db547, 0x20dac586, 0x6c725966, 0x303498cb, 0xd26706b3, 0xa49acd04, 0x8b35b6d9])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xda4d65b0, 0x6d9a9a54, 0x7e02f37c, 0x1bce20d4, 0x8503d9d0, 0x134e508a, 0x50c2ba1a, 0x26f3a935, 0xbd04f678, 0xb56830ab, 0xa7c6af3c, 0x22b4cad6, 0xd3645a95, 0x24d47f02, 0x69c89e90, 0x36b4a235, 0xa9000567, 0xb03d2041, 0x590e09b3, 0xddad41ad, 0xab36c5a9, 0xf4175440, 0x5d834aac, 0xf0273d9, 0xd90605c, 0x5981f27c, 0xdce0066, 0x3e01d9da, 0x8a8783f, 0xcfc18d47, 0x86753032, 0x6880d741, 0xc37d1a1b, 0xee2133a3, 0x84edd126, 0x57b49fbb, 0x2c72115, 0x3c1e5969, 0xd16ba54b, 0xbe9f2db4, 0x89b0d425, 0xcf52b63a, 0xcada6a86, 0x6faadb5c, 0x7f06959b, 0xaa29a1f2, 0x40174520, 0x1b149089, 0xa08b0502, 0xd940060, 0x5085c14e, 0x47ca14be, 0x287af943, 0xc3650418, 0x94485453, 0x61d28a0c, 0xca30be51, 0x10c82e16, 0xf02204a8, 0x70362d00, 0x94fa0747, 0x38335161, 0xdb471655, 0xb61b0862, 0x74528220, 0x8c0f0a70, 0xbe5224d2, 0x21a6485c, 0x552924e9, 0xa4c30488, 0xe14a16c, 0x52e1f296, 0x16ca48b0, 0x2988f90c, 0xcb05335f, 0x90896ca4, 0x85929b2a, 0xca74ba53, 0xb0d94f27, 0x8d285905, 0x8190480, 0xb6a00ca5, 0x489b10c1, 0xcaef13a7, 0x3059a9d2, 0x54170b64, 0x182e9229, 0x1ad3c5e2, 0x52135a8c, 0xdb2a68e9, 0xa99b054e, 0xaf954c7c, 0x5580d2aa, 0x134ab41c, 0x2af27157, 0x5b2560d5, 0x95947cac, 0x8992a76c, 0xac9bc56])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := packedNum_128 + packedNum_129 * packedNum_118
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := packedNum_127 + packedNum_130 * packedNum_123
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := 0x0 + packedNum_123 * packedNum_123
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := packedNum_124 + packedNum_131 * packedNum_132
set_option maxRecDepth 10000 in
def l_624 : Nat → Nat → Option Nat := unpackLinksF packedNum_115 packedNum_133 17 6 11 10 7
set_option maxHeartbeats 0 in
theorem rc_624 : dagCheckRootsF m_624 g_624 bds_624 (dagRefF 693 (dagTraceF m_624 s_624 9 f_624) l_624 0) s_624 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_624_0 : treeBlockF 0 16 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_624_1 : treeBlockF 16 32 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_624_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_624_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_2 : treeBlockF 32 48 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_1 (fun _ h1 h2 => treeBlockF_at nb_624_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_3 : treeBlockF 48 64 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_2 (fun _ h1 h2 => treeBlockF_at nb_624_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_4 : treeBlockF 64 80 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_3 (fun _ h1 h2 => treeBlockF_at nb_624_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_5 : treeBlockF 80 96 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_4 (fun _ h1 h2 => treeBlockF_at nb_624_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_6 : treeBlockF 96 112 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_5 (fun _ h1 h2 => treeBlockF_at nb_624_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_7 : treeBlockF 112 128 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_6 (fun _ h1 h2 => treeBlockF_at nb_624_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_8 : treeBlockF 128 144 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_7 (fun _ h1 h2 => treeBlockF_at nb_624_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_9 : treeBlockF 144 160 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_8 (fun _ h1 h2 => treeBlockF_at nb_624_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_10 : treeBlockF 160 176 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_9 (fun _ h1 h2 => treeBlockF_at nb_624_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_11 : treeBlockF 176 192 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_10 (fun _ h1 h2 => treeBlockF_at nb_624_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_12 : treeBlockF 192 208 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_11 (fun _ h1 h2 => treeBlockF_at nb_624_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_13 : treeBlockF 208 224 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_12 (fun _ h1 h2 => treeBlockF_at nb_624_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_14 : treeBlockF 224 240 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_13 (fun _ h1 h2 => treeBlockF_at nb_624_14 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_15 : treeBlockF 240 256 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_14 (fun _ h1 h2 => treeBlockF_at nb_624_15 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_16 : treeBlockF 256 272 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_15 (fun _ h1 h2 => treeBlockF_at nb_624_16 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_17 : treeBlockF 272 288 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_16 (fun _ h1 h2 => treeBlockF_at nb_624_17 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_18 : treeBlockF 288 304 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_17 (fun _ h1 h2 => treeBlockF_at nb_624_18 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_19 : treeBlockF 304 320 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_18 (fun _ h1 h2 => treeBlockF_at nb_624_19 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_20 : treeBlockF 320 336 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_19 (fun _ h1 h2 => treeBlockF_at nb_624_20 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_21 : treeBlockF 336 352 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_20 (fun _ h1 h2 => treeBlockF_at nb_624_21 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_22 : treeBlockF 352 368 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_21 (fun _ h1 h2 => treeBlockF_at nb_624_22 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_23 : treeBlockF 368 384 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_22 (fun _ h1 h2 => treeBlockF_at nb_624_23 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_24 : treeBlockF 384 400 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_23 (fun _ h1 h2 => treeBlockF_at nb_624_24 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_25 : treeBlockF 400 416 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_24 (fun _ h1 h2 => treeBlockF_at nb_624_25 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_26 : treeBlockF 416 432 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_25 (fun _ h1 h2 => treeBlockF_at nb_624_26 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_27 : treeBlockF 432 448 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_26 (fun _ h1 h2 => treeBlockF_at nb_624_27 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_28 : treeBlockF 448 464 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_27 (fun _ h1 h2 => treeBlockF_at nb_624_28 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_29 : treeBlockF 464 480 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_28 (fun _ h1 h2 => treeBlockF_at nb_624_29 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_30 : treeBlockF 480 496 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_29 (fun _ h1 h2 => treeBlockF_at nb_624_30 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_31 : treeBlockF 496 512 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_30 (fun _ h1 h2 => treeBlockF_at nb_624_31 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_32 : treeBlockF 512 528 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_31 (fun _ h1 h2 => treeBlockF_at nb_624_32 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_33 : treeBlockF 528 544 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_32 (fun _ h1 h2 => treeBlockF_at nb_624_33 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_34 : treeBlockF 544 560 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_33 (fun _ h1 h2 => treeBlockF_at nb_624_34 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_35 : treeBlockF 560 576 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_34 (fun _ h1 h2 => treeBlockF_at nb_624_35 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_36 : treeBlockF 576 592 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_35 (fun _ h1 h2 => treeBlockF_at nb_624_36 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_37 : treeBlockF 592 608 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_36 (fun _ h1 h2 => treeBlockF_at nb_624_37 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_38 : treeBlockF 608 624 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_38 : ∀ k, 0 ≤ k → k < 624 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_37 (fun _ h1 h2 => treeBlockF_at nb_624_38 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_39 : treeBlockF 624 640 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_39 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_38 (fun _ h1 h2 => treeBlockF_at nb_624_39 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_40 : treeBlockF 640 656 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_40 : ∀ k, 0 ≤ k → k < 656 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_39 (fun _ h1 h2 => treeBlockF_at nb_624_40 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_41 : treeBlockF 656 672 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_41 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_40 (fun _ h1 h2 => treeBlockF_at nb_624_41 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_42 : treeBlockF 672 688 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_42 : ∀ k, 0 ≤ k → k < 688 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_41 (fun _ h1 h2 => treeBlockF_at nb_624_42 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_624_43 : treeBlockF 688 693 (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) = true := by decide +kernel
theorem nj_624_43 : ∀ k, 0 ≤ k → k < 693 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := block_join nj_624_42 (fun _ h1 h2 => treeBlockF_at nb_624_43 h1 h2)
theorem nc_624 : ∀ k, 0 ≤ k → k < 693 → (dagCheckNodeF m_624 g_624 bds_624 693 (dagTraceF m_624 s_624 9 f_624) l_624) k = true := nj_624_43
theorem lb_624 : LowerBin m_624 s_624 g_624 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_624 sub_624 gl_624 rc_624 nc_624

set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
def m_631 : Nat := packedNum_134
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
def s_631 : List Nat := [packedNum_135, packedNum_136, packedNum_137, packedNum_138, packedNum_139, packedNum_140, 0xffffffffffffffff]
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7f7fffff, 0x777f77ff, 0x5f7f5fff, 0x575757ff])
def g_631 : Nat := packedNum_141
def bds_631 : List (Nat × List Nat × Nat × Nat) := [(m_624, s_624, 10, g_624)]
theorem kn_631 : KnownBin bds_631 := by
  intro b hb; simp only [bds_631, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_624

theorem sub_631 : ∀ b ∈ bds_631, m_631 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_631, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_631 : ∀ b ∈ bds_631, canon b.1 g_631 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_631, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_631 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_631 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_631 : dagCheckRootsF m_631 g_631 bds_631 (dagRefF 0 (dagTraceF m_631 s_631 10 f_631) l_631 0) s_631 10 = true := by decide +kernel
theorem nc_631 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_631 g_631 bds_631 0 (dagTraceF m_631 s_631 10 f_631) l_631) k = true := by omega
theorem lb_631 : LowerBin m_631 s_631 g_631 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_631 sub_631 gl_631 rc_631 nc_631

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_631

def wg : List Gate := [⟨.and, [6, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [16, 15]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_96075__k12
theorem PEqualNP.Outside.V_meta_96075__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096350262352232628511520987669331967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096350262352232628511520987669331967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_96075__k12.witness, PEqualNP.Outside.V_meta_96075__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_96075__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_96075__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_96075__k12.targetTable 11 PEqualNP.Outside.V_meta_96075__k12.root_lb (by decide +kernel) (by decide +kernel)
