import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87013

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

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

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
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
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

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

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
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
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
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
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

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

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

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

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec
      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
      true (knownClosesTopF bounds st))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hkt : knownClosesTopF bounds st = false := by
    cases h : knownClosesTopF bounds st
    · rfl
    · have hk1 := knownClosesTopF_imp hgoals h
      have hk0 := knownCloses_sound hknown hsub nd hk hlive
      rw [hk0] at hk1; exact Bool.noConfusion hk1
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hkt, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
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
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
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
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x808080808080808
def s_0 : List Nat := [0x8000800080008, 0x80800000808, 0x8080808]
def g_0 : Nat := 0x800080808
def ep_0 : Nat := 0x8080000000008000008000000000800080000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x808080808080808 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x808080808080808 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0x88008800880088
def s_1 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_1 : Nat := 0x800080088
def ep_1 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x88008800880088 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0x222200002222
def s_2 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_2 : Nat := 0x200000222
def ep_2 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x222200002222 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0x888800008888
def s_3 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_3 : Nat := 0x800000888
def ep_3 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x888800008888 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xa0a00000a0a0000
def s_4 : List Nat := [0x202000002020000, 0xa0000000a0000, 0xa0a0000]
def g_4 : Nat := 0x20000020a0000
def ep_4 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a00000a0a0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a00000a0a0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xc0c00000c0c0
def s_5 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_5 : Nat := 0x40000040c0
def ep_5 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_5 : ep_5 = edgePack 0xc0c00000c0c0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xcc000000cc00
def s_6 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_6 : Nat := 0x40000004c00
def ep_6 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_6 : ep_6 = edgePack 0xcc000000cc00 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x88888888
def s_7 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_7 : Nat := 0x80888
def ep_7 : Nat := 0x8800000000000080080000000000008080000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x88888888 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x88888888 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x4444444400000000
def s_8 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_8 : Nat := 0x4044400000000
def ep_8 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x4444444400000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xc0c0c0c00000000
def s_9 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_9 : Nat := 0x4040c00000000
def ep_9 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c00000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00000000
def s_10 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_10 : Nat := 0x4004c00000000
def ep_10 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_10 : ep_10 = edgePack 0xcc00cc00000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccc00000000
def s_11 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_11 : Nat := 0x44c00000000
def ep_11 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_11 : ep_11 = edgePack 0xcccc00000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x2222222222222222
def s_12 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_12 : Nat := 0x2000202020222
def ep_12 : Nat := 0x200022000000000000000200002000200000020000200020202020000000000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x2222222222222222 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x4444444444444444
def s_13 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_13 : Nat := 0x4044400044444
def ep_13 : Nat := 0x400000000440000044400004004000040000000404000004000000000000000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x4444444444444444 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_13 : ∀ b ∈ bds_13, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x8888888888888888
def s_14 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_14 : Nat := 0x800080888
def ep_14 : Nat := 0x8088000000008000008800000000800080080000000080008080000000000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x8888888888888888 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_7
theorem sub_14 : ∀ b ∈ bds_14, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_14_1 (Nat.sub p 32)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 43 bds_14 (dagTraceF m_14 s_14 6 f_14) (cur_14 0) s_14 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 43 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 43 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := nj_14_1
theorem lb_14 : LowerBin m_14 s_14 g_14 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xa0a0a0a0a0a0a0a
def s_15 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_15 : Nat := 0x2000a020a0a0a
def ep_15 : Nat := 0x2080a0000000008000008000002000a00080000000000000000000000020000020000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xa0a0a0a0a0a0a0a g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_15 : ∀ b ∈ bds_15, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xc0c0c0c0c0c0c0c
def s_16 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_16 : Nat := 0x4040c000c0c0c
def ep_16 : Nat := 0x808000000040800000c0000040008000c0000000000000000000000000000000000000004040000000000
theorem epk_16 : ep_16 = edgePack 0xc0c0c0c0c0c0c0c g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_9, s_9, 4, g_9)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_9
theorem sub_16 : ∀ b ∈ bds_16, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xc0c0c0c0c0c0c0c0
def s_17 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_17 : Nat := 0x40000040c0
def ep_17 : Nat := 0x408000000040000040c00000004000000080000000000000000000000000000000000000004000004000
theorem epk_17 : ep_17 = edgePack 0xc0c0c0c0c0c0c0c0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcc00cc00cc00cc
def s_18 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_18 : Nat := 0x4004c000c00cc
def ep_18 : Nat := 0x8008000000048000000c0000000000000000000040008000c000000000000000000000004004000000000
theorem epk_18 : ep_18 = edgePack 0xcc00cc00cc00cc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_10, s_10, 4, g_10)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_10
theorem sub_18 : ∀ b ∈ bds_18, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcc00cc00cc00cc00
def s_19 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_19 : Nat := 0x40000004c00
def ep_19 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_19 : ep_19 = edgePack 0xcc00cc00cc00cc00 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x333300003333
def s_20 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_20 : Nat := 0x111300001333
def ep_20 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_20 : ep_20 = edgePack 0x333300003333 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc0000cccc
def s_21 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_21 : Nat := 0x44c00004ccc
def ep_21 : Nat := 0x488000000000000000000000004800000080000004080000080000000000000000000000044000004000
theorem epk_21 : ep_21 = edgePack 0xcccc0000cccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_11, s_11, 4, g_11)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_5
  · exact lb_6
  · exact lb_11
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_21_1 (Nat.sub p 32)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 43 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 43 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f00000f0f0
def s_22 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_22 : Nat := 0x1050000050f0
def ep_22 : Nat := 0x40a0000000000000000000000040000000a0000000000000000000001000000000000000105000005000
theorem epk_22 : ep_22 = edgePack 0xf0f00000f0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccc
def s_23 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_23 : Nat := 0xc4ccc
def ep_23 : Nat := 0x4cc000000000000c008000000000000c080000000000000000000000000000004000
theorem epk_23 : ep_23 = edgePack 0xcccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccc00000000
def s_24 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_24 : Nat := 0x4044c00000000
def ep_24 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_24 : ep_24 = edgePack 0xcccccccc00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_10, s_10, 4, g_10), (m_11, s_11, 4, g_11)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_10
  · exact lb_11
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_24_1 (Nat.sub p 32)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 43 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 43 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 43 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 43 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 43 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 43 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0x2000a020a0aaa
def ep_25 : Nat := 0x2080aa000000008000008a00002000a000800a00002000a020a0a0000020000020000000000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 7, g_14), (m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_12
  · exact lb_15
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 7 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0x4044c000c4ccc
def ep_26 : Nat := 0x848800000044800004cc000040048000c008000040408000c080000000000000000000004044000004000
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 7, g_14), (m_21, s_21, 7, g_21), (m_24, s_24, 7, g_24), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5), (m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10), (m_11, s_11, 4, g_11), (m_3, s_3, 4, g_3)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_21
  · exact lb_24
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_13
  · exact lb_16
  · exact lb_23
  · exact lb_0
  · exact lb_5
  · exact lb_1
  · exact lb_6
  · exact lb_8
  · exact lb_9
  · exact lb_7
  · exact lb_10
  · exact lb_11
  · exact lb_3
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xda8bb5035c3e5d7be37636694cd145a2813e1e4ebc31b79b2da659092d925b00b0196002a865482a319460288150049724ef0156219c4147c0298001 0x1b19003a4c0169200ba4400e9000ec6c00f1801d36c00eda004b6400ed800886c00f16c03c5700ed6c03b5a00ed5c06b5600ed3c03b4e00ed341e25b07095c03a4f00e92c03a4700e90c03a3f00e8f403a3b0168e403a370128d403a3300e8c407c5b01f15c09b5b026d5c07b4f01ed2c07b4701ed0c0795b01a5680795701a5580794701e5180794501e4fc0593e01e4ec0493a01e4dc0493601e4cc0593201e4b40885601e1380781601f16c06c5a01f15c06c5601ed6c07b5701ed3c07b4e01ed3409a5b02695c07a4f01293407a4b01692407a4701291407a4301690407a3f01e8ec07a3701e8cc0985601e0f803c5b00f15c0fb5b03ed5c03b4f00ed2c03b4700ed0c0395b00e5680395701a5580394f00e5380394d00e4fc0593e00e4ec0393a00e4dc0493600e4cc0393200e4b40381601a99003a4c01692009a4400e90010b6c016d801626c0169a006a640169800886c05d16c15457016d6c05b57016d3c05b4b016d1c05b4301696c05a5a01695c06a5601693c03a4e01692c05a4a01691c07a4601690c03a420168fc05a3e0168f40bc5b02f15c04b5b012d5c04b4f012d2c04b47012d0c0495b0125680495701a5580494f00e5380494b0125280494701e5180494300e508049370124d8049350124b4088560120f80481602f16c0bc57012d6c06b5a012d5c04b56012d3c03b4e012d2c07b4a012d1c04b46012d0c03b4201296c04a5701293c04a4b01291c04a430128fc04a3e0128f40b8560120b80fc5b03f15c05b5b016d5c05b4f016d2c05b47016d0c0595b0165680595701a5580594f00e5380594b0165280594701e5180594300e5080593f0164f80593d0164b40581600f17806b4e00ed2406b4200ed040ab4004297406a5501a5080685e0221741185c01a1540685201e0e8078360220a80b8260171780eb5d01ad5406a4e01692406a420169040ca4001a5080685e0221741185c01a154068520220e8098360120a804826038db006b6401ad500ca600220e01183402b1800c26c01a99006a540220a01182402090006c6802918006c5401c8c0048480121100835000ed4005a5000f18005b6001cd1003a6800e98006a540184a00882804609008b5f01ad6c08b5901ad5c08b5302ad441034502297c06a5b02296406a5702294c0ca5103c9140d23f02c8ec092370148cc089520221140883f0220ec0883a0220dc098360220cc0882f0220ac0882a02209c0b82602208c03c5b02b15c03b5b022d6808b5703ed580fa5b03e95c03a4f02a92c0aa4700e90c03a3f0228ec0ca390228dc03a330228c40893a02216c0885700e13c0884d02212c0784a02211c078460221140883b01e0e80882f0220ac0882702208c0fc5b03f15c05b5b032d5c0cb4f016d2c0cb47016d0c05a5b02296808a5703e95808a4f02a93805a4b02291c05a430229080892a02216c0885702213c0884b02211c088430160fc0883d0220ec0483a0220dc048360220d40882b0120a83b45b0e915c3935b0e0d5c3734f0d8d2c353470c8d0c0895b0985680f95707c5581194f06c5380894b06852811947064518089430605081193f0504f80893b04c4e8119370484d8089330444c80405600c1380203efb4d2fcf347f2492fab247e908ff9723be208df5b233d1c52f3913bbb84cedd12ba3848d6504753c0fcd40372f00bc3c02700407c0001f 15 32767 6 63 11 2047 22 4194303
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xea4db3872705d5eab3f387a32fbd2567caa999328238b33506600bc417802b105504a02940027044d049a010ca162e271444287060e001c002a38015 0x8b5f06b5b06b5708b534d34506a5b05a5908a4904a3f08a3b09a3a04a3708a3608a330495f0895e0695b059590895308952059514c150049450493f0b93b049370b9330685b088534b0494a03b460330482b08829088233f0210481b0b8130bc5b0bc5704b5b04b5704b4f04b4b04b4704b4304a5b04a5704a4f04a4b04a4704a430595b0595a059570b9560594f0594b05947059430b85b0c84b0c8430483b04839048330c8310482b048230581b05813ba45bb54570bb5bb435a04b57ab35604b4faa34ea834ba634a04b47a2346a03439f3420ba5b04a5704a4f9d24b04a479c2439915b9314b7a1430493b1313970133551310492b511233e0563d03e3d02e0ad650ac650ab4d0cb4910b450ab410395e0795a07956039520394e0a94d0394c0994a0894908948099460f945099440394208941039401713e0b93a0b9360f9320385e0384e0884c0f83e0ad6e0ac5910b6d0cb690db650cb610d96e0f96d1196c0696a0896906968069660d965069640d96208961089600394e0794a07946039421513e0b93a0b9360f9320d86e0886c100540a84e0f83e0cc650cb650ab5e0cb5a0eb560ab521e15e0995a099560f9520594e0494a04946059420593e0c93d0593c0b93a08939089380b9360f9350b9340593208931059300f85e0584e0583e0883c0cd6e0ec6d0ac690dc650ac610cb590d96e0f96d1196c0496a0896904968049660d965049640d96208961089601c14e0994a099460f9420593e0493a04936059320d86e0886c0f0540f84e0c83e0ac6a0dc660ac5e0ac5d0ab5a0cb590ab560ab510ab460eb453016a251660395e0795a07956039520394e0a94d0394c0a94a08949089480a94611945119440394208941039400593e0493a04936059320d0660385e0a846088440c83e0ac5e0cc5d0cc550ac520cb6a0db660eb560cb550ab4e0ab4d2e16a241660395e0795a07956039520594e0494a04946059420593e0c93d0593c0c93a08939089380c93611935119340593208931059300b0660a85e0584e0c836088340dd6a0dd660cc5e0cc5d0ab5e0ab5d0ab4e0cb490ab420cb41343402c16a231660e95e1195d1195c0495a0895904958049560e955049540e95208951089500394e0794a07946039420593e0493a0493605932090660e85e0885c0a84e0c83e0eb4e0ab4d0aa3a2a15a221560e94e0494a049460e9420393e0a93a0a93603932070560e84e0383e2925a2125603a4e03a4205a3e05a320392d060560384e0583e0a8160ac5d0ac5a0ac560cc55344540ab6a0db660ab5e0ab5d0cb4e0ab4d0aa3a332382716a201660395e0795a07956039520594e0494a04946059420393e0a93d0393c0a93a08939089380a9361193511934039320893103930050660385e0584e0383e0883c06c640394c0694831144039400593c049340884406b640395c079540593c069382f13405930088342b2302a3402d15c0495804954069502b14c04944039242a454292380395c079540594c049440393c0693828134039303034f2e34b2c34727343069550694f0394e0694b0694a069470794606943039420693f0593e0693b0493a069370493606933059320692d068160fb6c03b6806b6403b60088340fa6c05a6806a6405a600882404c6c06c6804c640fc6006c5822230223440fa6c03a6806a6403a6006a542112806c5e06b5f07b5d06b5b03b5906b5706b5506b5303b5106a5f04a5d06a5b05a5906a5704a5506a5305a512523f2423b2323720233 15 32767 6 63 11 2047 20 1048575
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd05e82d516a0b315982c45620aa3c8e628f1408433759b80cc8631a944fa859227292889404811a50c086002a31500890402010 0x5e568096b812942e9200395c0f29168500442e59154b62980e532c8a203a5cb44a96059064a65713c0f25822053722dea457176b612d5c25a78cb4b0968e32d0f312104a3aca2b61a56b20ab86956c429e0e53af8a58794ab828e1e51ab0a1839420925afc158641f03b4ca62b81e5503c9e0393823268164c299ac03b500769846d2025a203b40178d413198262f5445a098ac2b14825af05b5209474165a85cb35215e0b2b43a5582ca90494e0b29a4653024968b8660909c120f835a706b420d49c1a90834a706942a003310046289844030090481ad3835a106a5e0d4b21a9484528cf2500f4741e8d824ae849550d29c1a508342cce051110530c084251f88a3b0946e228cc2c9f8593b0b26e164cc2c978892e0b25a32124641d8c83309056220a444118c8210b0361604c2dac89b4a1168c1a9782d2c86a520b4a23294034a90684a1d08c220f8341e9283c0d06a1a0c82415048260f69032980342c048380f06016502101005950136903298208984906c0d0c81a152401e048348e058120902492078348a2a1101403c1a0ca50842b812490240a0b82c8668a229782d2c88a520b4a23294025228895282264124a8442f08852800921e0e83c1b0481d 13 8191 5 31 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a8029f066076dada0563158426005608580154355014443c54ec13320bc42f00b03232488122008800f4c3030b042c006141410404004 0x3b50682300594c03938039307c01403b40038300382003c50672400394003848038407d03c7c0349246a8f46603c5e07c5a8e4598c45807c5603c528b45103c500cb590cb510ea5a75242662400d96a0d9668a14e8914d8814c0494a03949039480494686145049447114203941039400593e8513d7f13c0493a049367e13504934059320e92d460660c84e0c83e7b0160881477250602387415c079540393876250572380395c0e9540793804a440492404924774587645004a4804a4404a34049240c84c088247435803b5004b440d9647214c0593c058140bc6a04c6604c5e7945a04c56784527525204a4a04a4804a3a0b96a0b9667315e0e95a0e956711520492d088660484e0c84c0483e039246f248069680395c079540394c09948099440394004a340794404924450540395444054058146d2606c16c06968069646b160069540394c079444305404a340cb490cb416923d04a3a04a366823504a346314d0794a079465d1450492d0792a079260492504924410560c83e6702606a640b93c40064069586325004a406115803950079445b14404a346125c07a546013c0392c 14 16383 6 63 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe02f15ba5829409e1dfdf7a15e41721dbc36e052e34320f853e00ccb2d18b4025207c61d086c2161458012103060c003000c002430900009 0x4b4d04b4506a5a06a5603a4e0c9490c9410c9290c9210b8560483e0bc6a04c6603c5e04c5603c5204b5e04b5d04b5505b5205a6a0ba6604a5604a5504a4e05a4d9e24c04a3e05a3d0c9590c951049490c9410c929059210b8660484e0483e0bc6a04c6603c5e07c5a04c5605b6a04b6604b5d05b5a04b5604b5504b5405a6a0ba6604a5e04a5d04a4e05a4d0ea4c04a3e05a3d0c9590c951049490c94104939059310c929059210b8660484e0483e06b6809b5803b5003b4c9b34804b4403b400dd690bc6906c680ac5e09c5a09c560ac520bb699a15e0d95a0e9560d9520b94e0d94d1294c0494a0694904948049460b945049440b94206941069400593e0493a04936059324b0640b84e0b83e069640693c079380a934069300392407c6c03c60972600a96c04968049640796007b5c049580495407a4c9846a9646603c5e07c5a0ec5907c5807c5603c52954510ac500cb590cb510ea520d96a0d9669414e0a94d0a94c0494a0794904948049460a945049440e94207941079400593e0493a04936059320e92d4a0660c84e0c83e069688414c049440693c039380b9340393008814069548213c04934049240881407c6c03c60912609016c039680496403960069548113c049340881403b5c772500495804954049440881403b4e07a320494a04946079368d1350792d0985607b5c762500395804954049440881403a4c0582c07a300493406a5a06a5604a4603a3e480568746807c5807a407214c03c50692400394803940049347d01403b508325c821508435a8135603b4e03b428023e05a3d470560583e0582e 14 16383 6 63 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0dc25b4506706bebf7c06ea3dd40b6134f766ec4bc893911d2a3a047408d071612165bae06836cb155ee294a43bc783cda597501dc439083ae001d 0xbf2600c96c0696806964109600886cc045bbe45705b5b0cb570cb4f05b4b0cb4705b4305a320c95b0695a0c957069560c94f0394e0c94b0794a0c947079460c943039420592dd245bd045705b5b10b5710b4f05b4b10b4705b4305a5bcf25a0fa57ce25610a4fcd24e05a4bcc24a10a47ca24605a43c9242c715bc514bc11430c93b059330c92bbd12905923111213d0363d0260201e06c686f2400a94c0494804944099400dd650dc650bb6906b6803b5e07b5a07b5603b5203b4e04b4d03b4c09b4a0bb4909b4809b4604b4504b4403b420bb4103b4004a4d05a4904a4505a410d969bb1490d9410b9396e1310b83e0b82e500540dc5903a4e05a3eb91296b1214f0540b83e6d240b714c04948049446b1400593c049344e064088140dd6e0dc590bb6e04b6d04b6c06b6a0bb6906b6806b6604b6504b640db620bb61b836003b4e07b4a07b4603b4204a6d05a6904a6505a610d969b61610b9396a1314d0540b83e0b82e06c5904b5504b4f0bb4b04b470bb4304a5506a4f03a4e06a4b06a4a06a4707a4606a4303a42069599814b921430493b0b9330692b0b929069230692104a3f04a3b04a3704a330793b079330492b0492303a3f03a3b03a3703a330393b039330492b049239724a9124204a3a04a320394e0794a07946039420493a0492d06c5804a4c0884c069548213c049340881404a3f04a3b04a3704a33b013faf13bae137ad1330492b049270492304c5e04b5f04b5e07b5db335c04b5b03b5904b5704b5504b5304b5203b51b235004a5f04a5e04a5d04a3f04a3b04a3704a330495e0495b049590495304952b1151ac1509613b8f1330492b049230485e03c5b03c5703b5b03b5a03b5706b5603b4f03b4e03b4d04a5b04a5703a4b03a4703a4303a3703a3604a350a95b0394b039430393b0a93903933039310492b049230383660240039400593c04934088140bc6a04c6604c5e04c5d04c5c04c5604c5504c540ec5204b5d04b550ba6a0ba6604a5604a5504a4e0ea4d03a4c04a3e0e9598e1510494979141a91290e921088660484e0483e07a4a0695a069560494a0393e0493a04936039320792d0985607c5b07c5709b5b04b5704b4f04b4d04b4704b4507b4307a5b06a5a07a5706a5604a4704a4604a4507a3f03a3e0995b0794b07949079438c1410493b541330792ba712907923079210985606b4b06b4706b4304a4f04a4b04a4304a3f04a3704a330794b079430693b069330492b0492309a5a07a4a07a4204a3a04a320695a069560794a0493a0492d0885607b4b07b4704a4b04a4704a3f04a3b04a330994b099470793b07937079330492b04927049230884604c5b06c5a04c59a545804c5704c5604c5107b5b07b5704b4f04b4e07b4d04a5b04a5704a4f04a4e04a4d04a3f04a3b04a330995b0494e0494b049490494304942a4141a31400793b079330492b04923088560484e57240079400bc6a04c6603c5e04c5d03c5c0ec5a04c5604c5504c5404b5d04b550ba6a0ba6604a5e04a5d04a4e0ea4d07a4c04a3e951598b1510494978141a112971121088660484e0483e03c5b03c570bb5b04b5703b4f03b4d03b4b03b4704b4503a5b03a5a03a5706a5603a4f03a4e03a4d03a3f05a3e0a95b0394b0a94903943039410493b0a9330392b0a9290392303921 15 32767 6 63 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf5a1e617c427880f005e003be0f54ad7cd8e86dd05a84a63d44224afc21d7830d47172dab8b49b67770e42951e280832785638a03138205880220001 0x22d78076b208b5201da882ad400f68ae0245044a901e4e9b82440885e0442937c124090540482603c0e82ad80094980685802424012100156a0db05c03c1a01205007480db03001d2802ad8017498dc1406d03601a1900d0a8d904c03c223600f00f06806b5b01dac822d240f4be08a5e0352d80e964114a608a5201d28ba09400f48a0895f034ad81a55c112a6e41450449f82e4f40f276079370449a8224cc1325e0792b03c9382648c0d0b6088537182481e0ec11072088336f01881e0ac13046dd01b6b80981f16c0f8ae03b5b01dab80e96c074b403a5704d2b02656c132ae0794f03ca581e51c0f2860393f01c9d80e4dc072660392f01c9580e49c072460985b03c2581e1240f0860a84101c1d80e0cc07056038230540d82a04c138b74e45a03e2bd15158136b607b57a192dcf895e7849f3a24d03d25b309240f48ea22459c121cdc9066a47e07a3b03d1bcd08ce622b60794b0d0a4cb050e2e2820793b89899c344add2246d60566a8273540f80b278099380549a0164c01baca0dc65025a6816d240968a05b4101d2f01e9680f4ac03a5201d270369340749809a4a02d248169201348c0fa4504d2200e9080b48203a4006cb4b4c5241b282c012907c9082e0d81704c0f81e5f91c016530092880593c0849c0424d00b2600881c06eb7037164096da05b69025b2816d841b4dc0fa6d0853601a9a80b4d205a68035330369940d4c80da6202d308169800749c07a4a03d2300e9081b2d2d11615f09483e4841b0dc0886c05c1b02e0981f03c05b5502da7816d2c0b68e05b4302d2a81693c0749c05a4b02d2501691c0f48c05a4301d210168fc0b47c05a3d034ac83252c192860593b02c998164ac192520592302c908160d80b04c0881e02e2f01ad7c0f6ba06b5b01dac81ad5c0d6aa06b5301da88169241747e05a3b05d1b8168cc0d2b606959034a983e5458c276c413305c9581648c1704c0f81e01e2d80f15c076b603b5a01dab81ad580769e03b4e01da681696c214ae03a4b02d2480e91c0748603a4101d1b8128d4152b60394b01ca180e4ec152720393301c9882a4ac0b2460a81e03e2d81f15c0b6b605b5702da7816d1c0b68605a5b02d2d01695c0d4ac05a4703d230169140b47e05a3e02d1e82656c0f2960794302c9d8164cc0b2560c92902c918164840b04c05b4902da081e9280d2b40695602ca50164f8072740393602c9901e4b40f8b606c5a03e2b81b1580f6b607b5702da7816d380b69a05a5b04d2b81e93c0749a07a3f02d1d8168e40b46605a3104cad81e52c0f29207943658a081e4ec0f2660c92b02c9180f16c078ae05b5b02dab80ed3c0769603b4701d2d80e968074ae06a5601d2780e9380749a03a3f02d1f00e8f4152b60394b01ca18164ec0b2660392b0549480e48c07242038260440f00e9300b49010a4401d200221101bad205c6902db481ada0156bc09b5a04dab02ad49902bc0d95a074ab0365480b29c0494a024a30165080b27c0c93d02c9e0324e80d272069380649b0364d42126805932034988164c01708c0b836054b601a5a00d2c80796002e2c817144196d4c636601daf01ed680f6ac03b52075290365a81b2cc0594e024a50125180b2840593e0549e8164f0192740793903c9c0324d81526a0a93402c9901e4c40b2600e92d064230320d81f2d803968034b200e5800d2a80593c05c9a016530072700393002ca60171640b8a20cb6a621b300ed780f6b407b5601da903a9681b2d40d96602ca70325340b2980494a024a330c514212880594202c9f0324f40b2780c93a01c9c80e4e01926cc21350849a0164c80726203930074968321181906c0394c04ca40265100728005924 15 32767 6 63 11 2047 21 2097151
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa50a8c29e167809a1268096125418f1a3c08f023c08c0e30083260c07d19f407b09e81731d22b3450d002c20a4318441920408100010c001 0x16d700707804a4003ca201ad680d6ac03b4e0251ab64159f6ad004b5c025283e45701b2c8f915c01ca600e0500f28805b507b9280165600b2a0079447600a3d0d700b4a0f31507aa2d3c9159e269c03b4d02d24816905b00ac0384e01c1f016d01de4800395c02ca4016501d602805a4001c200160c00b6a0ed25002ca80161600b0a0ec04c758224315aa12acd0835e025aec18d700b6b204b55829a9016d440b6a00ab4e055a1408949fe4a010a3a06cb5036599fc2bcfd15d7e0ae01e5680b2b20595803cab3e85540f2a8f815202ca88165400729cf614d780a601e5280f28cee14503ca200e5082125ad70660542f02a139d402c0881401d1f8228f80747a0893f03c9d81e4dc112660392f01c9580e49c072460a84903c1d8220e4110660a83101c1580e08c150360a813035a701ad080d49c06a42034a701a509ce052e1021710a03841000f06806b5e035ac81ad48116a2e635003d2e81a9540d49c06a42034a701a5080927a049350342cb9414411072e003101e2c81ad78076b206b5201da882ad401749a08a45034a90221380d09a1284c0342281a1080d07407836034150420980f26804824710a8384140090480982c 14 16383 6 63 11 2047 21 2097151
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc523140c30b0c0c10b040ba1e8599a1e6809419f967915e01711db836d052a34220f453d00c8b2c18b0024207861c086c113204c01300013 0x11f46803e2c01e902004600594c0249c4704c0110991b1548e89e0164f23626805a4c8e122468590152b91913c02496022050138b607c57951adc98d5c1569e07b4b03da382ad0c0f494ff232928ad81a56a482ae069569189f8164fa402760493a8f09b8124da302660593203c96b781581509c03c5c024a600e52023288039408a89e0124d22a6b805b5008d2e016960094a805a5004eb501f59a2c6ba07b5903daa832d440f69203b4101d2500e5a8132cc0795e01cae8465722827c0393a0849b00e4c80725a0986601c2f00e1380d2c80694c024a40265100928005924025b6016d82224c00c96c024b401a590092c004b5c03cac01e550096b91256a882b3042d78096ba04b5c02dac812d561e6a405b51065a802ad381568410a3206cb503659a1c2bc0c95d064ae01e568092b20495803cab0325540f2a810952024a88125400729c0794a03ca300e5082125add0660542f02a1380d2d0f515c03caa01a5300b2900994402ca00220500d2a8f314c03ca20124901102804b6c02db042c982142d805968034b20165800d2a8f214c03ca20220500b6b90425003cac01e5500f2880881401da70128c80f294079460249b41c4d40925a0b856025ae40c9400b2b00795403ca20220500f2880492403c92410d72066a00795803caa01e5100f2480a85c0440a02ad38156850123d0251d0128da0046af714d03ca501e519de28a079440249681e4a80f24c04925024923701581509ced016 14 16383 6 63 11 2047 21 2097151
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d3b351632e43ca78bcef09a6e2d9d5596906ce101c00348e4a7c8a2900520003d0c50a89c10f901b10360060307920c0c1608185028204040020000 0x375b8138dc07c6d03e360131a8138d204c680263301f194098c80dc6204e30d051800f6da03b6903db280ed841b4b204a4d02d248129140b4820d9699f8b08265264c282e405404c270260fa424a00595001ca601e5101102809d6a03eb3026da8136cc07b5e085ae816d700769c07a5a03d2c81e9600f4ac04a550252a0429440f49407a4603d1b01e8d40f2b3301519e89c8424c421253081210443301e1780f09c04a3a034ad01a5580729c0794a03ca300e508092740492d05c2b02716c0f8ae04b5b025ad012d5c0d6ac04b4f01da701296c094ae04a4b03d2501291c0948c04a430251b8128d80946a0b95b03ca5c5850c092773b139024998124c4092560492902491c18484170ad19250024a80275a80facc10b5d03dad016d640b6b007b5603daa81ed500f69407b4604d350269980f4bc10a5d0252e00e9380f47c07a3d03caccbc5461e273051319c894be0484110cc0785e03c2702716c0f8ae05b5b02dab816d3c0b69605b4a02da381ed180b4b605a5a02d2b81a9580b49e03a4e02d1f8168f80b47a0c95b03ca583250c0b2760c93902c998164c40b2560c92902c918164840769403b460352d01a9580b47c0a9390549882a4a4152420985601c270275a80facc03b6a04db301ed78076bb3635c01da700ed340b4b204a5502d2880e9280f49203a4601d2080e8d80f46a07959054a882a4e4072620a92905490826198070bc0384e04eb501f598078d407c66025ae816d64096aa03b4d01da500ed180f68a07b4401d350269980f4bc03a5d0852e00e9380749a07a3e01d1e81e564152a20794901ca082a4e4152620a92901c90826198070bc0384e036b402ed700b6a13325c02d2c01e9500b4a009d69036b40271a41b6d20bb5d04dac826d54196a20995e06cae84a5700f2b406959034ac01e558132aa0795404ca901a5440d2a00394e03ca501e518072853213e06c9d0424d81b264e306404c2f02613a424910423002ca44b84f009269032408c91c0165302128804938971ae016d40094a809d6a03eb34c0d740f6b207b55979a881e9680f4b007a4a811190265a8132cd2d13e0849d0424d9f02640792d0443301e178150b80784e02c924ac8e00d2d00594c024a20164f0172700b93402c9801e91009268049247102a016551c20a803814949304a05b0092d004964938b001a5500b278049347002a01a99013278df064034ac4049000f4612214802ca00124d23a26807a4491126012912422780592c 15 32767 6 63 11 2047 21 2097151
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9b9682e9add205953d26124a0c7c684ad0511cef38076e86dc0575126a041307a20e441a0a34006800ca198442b163680603045f0802091c1200009 0xf16c1d8ae05b5b02dab80ed3c0769c05b4701da180ed080b4b605a5a02d2b81a9580b48e04a4601d1f80e8f80747a0c95b054a580e50c0b2760593302c958324a40b246059210640f00ed380768404a3a034ad01a5580729c0594a02ca300e508072740492d0262d81b168098ae04c5601dad82ed5c0969e05b4d0252d81295c0749e03a4e01d2680e8fc0747c04a3b01d1980e8c8172b60494b024a481250eba2820a93b01c998124ac0924603a4c02d2403a910074800882401eb480f1a40d8d00db69055a6832d241768a0ab4101caf01e5680f2ac0395201ca702a534072980a94a034a481a5201528c0d945074a200e5080d28203940ad89f0364e82126c0d93204c2b0261180b2780b9380549a0164c00724958260054b60125a0092c80e9600443600f16c158af5935bab9ab80ed3c156960ab4701da180e908152b60695a054ab81a5581527e0593e0549d8124e81526e04936054998164c80725a0c96c024b401a590092c00ac6aaaa3300ed78076a404b4d02da4812d140b68210a3206cb5036598072bc0795a03cab00e5480729c0a94d01ca602a5280929204948054a30325141928803942024a080e5002125a0a8560542303e5b00b2d00696402cb001a550072980994401cae0165200b2800395c0563554d198076bc03b52025a6816d240968a05b410851d0365a81b2cc0395e054ae80e5700f2b407956a90aa83a550072a40394e054a680e530152940594902ca402a51aa228a0e94401ca1016504072801092d0542b02a118078b60ec5701dadd90d681d6af63356b092dd7c95c0749e0ea4b0752380e90c0747eaa23d0751dd788e41d46f5c23501d19b248c6b42b60a94b01ca182a4eeac272039330c098d504aea0246d50466a81b00c0780d8aa06b550352c82693c0f49607a4704d2181a8fc0947a06a3b02d1c81a8dc0946a06a3302d1881a5640f296099430349d8264e40d2660693189095c3048c0949e04a4b0252381290c092960494303c9581e48c0b47e05a3b02d1b8168cc0f2760793302c9581648c0f49407a428891d42c8c80f2940593e0249d0124d80b2640692d035ac01ed201107806954798a601e5101102807a3f03d1d81e8dc0f4660793b03c9b81e4ce9425f4912ba4093d1c48c0d8bc06b5f035af01ed740d4be06a5e0252ed349700d4b605a590352b8129540d4a606a5202d28d309400f47e07a3b03d1b81e8cc0d2bc0695b034ac81a54c0d2a54b151a30a801e4ec0f2671012b8489181a1780dad12b250064ae01e5600f2a80b95004eb481b5a01b6ca04b5d02dac812d540b6a20da6504d2f02e974174b807a5a02d2c8169600f4ac09a5503d2a0269480b4a205a5001d2701e9280f48c03a4206cb4826566542a34412906c908261781309ce705401da70369640b4734213993898b981501309d29250a00ae01e5600f2a92715001ca601e511ca0c808814 15 32767 6 63 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x86010b06044c0807e8afd01fa03e837c82f415e60bc817900f201ca6b8836f86dc0db80344b6802d0019e0b28550547e88c2e9258228827783e4001f 0x1ed317f35501ed3403b4901ed1403b410129157e23e5f48c8da0365ed1b00ac60012db004a605e45b17916c5e0530099445a405005b505d8940059580165416801400ed0003b4800f1a0f24645d11517336c00eda006b6400ed8006b545c89b005a605c4580d80440220d0069543d05100881401a550831440220500695401a490088145bd1b003c605b8db005b605b49816c16c00e5a00696400e58006954022051690545a450005b605a898005868016181680546651b40ac694251940ac616591559536e012db59336c016da404b65648d8805b61016d8010b55640d398d3426289898326002e8e98216e6045b57c16c01a5a8059690165a0069665e8594069645dc588059610165817515501a5517014e026528099465ac5080b92d35c1180b83659c05808814a2cd7e8935d01ad6d6435901ad5d45355a18d4e85351a04d167925f9dc97406a5b33c96406a572ac956712539c09466c2459948fe5d23b95c8de2823301a56c2615987c54dec151784525d613b6984cd9b12b59848cd60360f80980401e00f15403b5500ed3c03b4e00ed3403a4f00e92c03a4700e90c03a3f00e8f403a3b0168e403a370128d403a3300e8c40695900e52c0394300e4ec0a93900e4cc0393102a4ac0a92300e1180383602207803c5e00ed2406a5f01297406a5b01696406a5701295406a5301694403a3f0268ec09a3700e8cc0695b01a5640695303e5440993b00e4cd5512b54c48c0983603e0780394c02e5200c94400e5000db65012d3405b49012d1405b4103699403a5e01e96807a5600e94803a4e02e93403a4c03692805a490169200ea4602e9140ba4400e90805a4100e9000d9695645240f9415884a40d9210261580984603e0795824800e5700795400e5300e94803a510039400220700dd6e01f1b403c6901f19403c61036db80eb6d03adb004b6a00eda403b68012d980db65012d900db6200ed8403b6003696404a3d0168e404a350168c40d9695805855713903e4c40d86e0221b0098460260d80f81e 15 32767 6 63 11 2047 22 4194303
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x910244087297e85e054cb4f113c04528fc63f00dc83118c402c14ac12b008c8200c7c1181c60018005c117005c0160415104040820200002 0x19e46c01e30674db0076d006b6401db001ad50094d80ca600441a6951b4158d31046505630e91154176dc04b6d025b6016da4096cba336202db0832d80096aa0bb4ed01a102e8cb3e2dc0b96d064b601a5a8092d204968034b302e5940d2c80b962024b0812580092b206958ce0a70265281328c0b94205c96b741180906c0481e0440e01ad300b6b004b54c79a001a5900f2b805958cd0aa0165400f2916f1400440a02b143002b8079440249202b140216d998260cb8b601a592fe2b806954ba0a601e5101102805c6cc613001a5a00d2c8069540440a00ed240768204a42024a3650516e427d6e13202496812db3164c005968034b201a550110299136c01db0624982fc2d80596003ca663d1b0078c18e36c01db061c982fa2d80596004ca201a550092480881403492630db3166c006968034b201a5500d24808814c411a614d031269d87342c311e8128e80946d84235bb0aa81a552e229d6d1420249681a4a80d24c04925024925a80581102805c6c0252801a5500768180150 14 16383 6 63 11 2047 21 2097151
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xf28f807b05d80e817403983a89d406517281940c41e106e0b700b60da06d0134d980cc02583185395132470a245100880008e001 0x388693c2341e092681e9280f48dbf245d88aa81a5535827d6d13203c9681a4a80d24c07925034926a80581102803c6c03d2801a5500b481bb150025a601ad17744aa04a4d02d248129140b483b9239dc1189240980f8d9b636c065b001e983682d9b416cd989e02e4d35202803c50d892800e560072a1a801402d2000e9235e8d803c6002db4204d935c6a9ad26c02d3401a9900b4c006a54d60b011c0d011049a9054d48a000f183544c00386801c306a0153aa8dc07c6de9a3600f1a40f8cbd246201e3080f1801d8abd036d065b4a3cd94196c3cd355e59a4f20d078a4c5be26004d256f45bb782dbb716c034b500e5a4072d006966da8b281a593642c40396101cb06c05540d2a9ab13e05c9d02e4dad62640992d04c231180db4e02c0881402dac012d53446800795c024ac032550092a19e14c03ca202b140096d804968024b0022070096d806968034b201a5601103804940d123600f183426d803b60064b60125801329004c6c 13 8191 6 63 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x84160c18301f077b05ec07b01c4a49a10c64300ec83518d01292c94425006ca1b0058515045400d202830904087020008001040400100001 0x7c6c065a80125a00f2c00881c024a07751b00b8c1dc36c01db002a5b00f2c00994803e3601f1b0158c1d936c02db07609b00b4d006a6402d3001a9501104809c6e03e3681f1b0078d207c65f023100f184158c007c55ef9b6832da52c6ca0cb61ef1aa826d27b668209a42ed0b70265b4152d80696a03cb481a5a00d2cc09965034b20265880f2c20796003cac81a563ae27c0993a05c9b0264c81325a078462501b01e0781103803c6ce393001a5a00d2c8069540440a016d240b68207a4203ca37505175e27d6f13203c9681f1b38c4c003968034b201a5501102804a4c01e2c01f1539468006964024ae00e563a22a8039500249c5b84c0110280cb50dd8ae0124d0092480ec6c065a873c9839c2d804964dd0ae01a5535c278049340440a730db00b6c1c4260dc8b600e58009299ca46c02e30724db0076c1c2260dc0b600e5801728806954034920220500d249c746ce323001a5a00d2c8069540349202205386469c0340 14 16383 6 63 11 2047 21 2097151
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0224684160c18109f447d01e837125c017001b436d01b406c05a826a019064d5d34047191c041190013a18e803904dc22e243a00914009 0x3a5c8089520114c7fc511fe13c01e4b18624001a8c1fb148016500049347d04d006a54022091fb24c012911fa13c0164b185240012521f514001b1a1f84587dd14006a406108c00594c0124e1f3130022131f11347d4d01f01447d04f1f12300164f1f0134016931f32447c8571ef1547b84f00492c86cd3e1734b84cd1e0c3436f89098323282c53c0394e82052c0794a81451c079467f450c039427f04fc0593e7e44ec0493a7d84dc049367b44cc0593201a4b5eb46c01b1900cb6001a520129440221100ad607a4db006b6401a4e0129340220d1e535001b5a1e7560790d00049580125500885479514003c50016d4003d60017181e445400eda003b6078c8e00693804a4d00883401b17c06c5b01b16406c5701b14c0ac5101ad7c06b5b01ad6406b5701ad4c0cb517a8d3de834b798d1de234301a9480694f01a52c0694a01a51c0e94601a50c0693f01a4ec0693a01a4dc1093601a4cce304612c0d80681601f1b00696801a5900695802207003c5801f151dd3400125700795802a550049507644f004934 14 16383 6 63 11 2047 22 4194303
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc394720d8cae3586a8c9c8a914211b8a700dc592b20622ad8fe1a53225c89a1302061e4308600660c010802 0x392400e53004a3c01b1921e2486248c00395c01e5500394c8745221c14400e500049380164c0088440164900393c01292006b647109421a23801e56003950016530049440164f2191388604d0059300220d21234001a550049240220521134001651003934840d0216250854570049580125521415000e530079440164f0049347c44d2122400125221114000e4f20e1347c48c20e34400e90005a3070c5018813001a48210454708941872405b48c00795800e540049480165000393c83c4e20d13400e4c1c125001a9020a15800e5400794480c51006a540220920a25c01e9520913c00e4b1c024001e5220414001b5a20735c818d4006a506fc9000395c01e52202140022171f1134810d020314c8004d1f123000e53200144 11 2047 4 15 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80ac86b20290ea402843a102801991e64099025c297025428f1a3c08f0208d82020027e09e0641dcf053324b85252494020148001b1401b 0x12d323f34001f17003c50012d7005b508f8d1006a5401ad3403b4901ad1403b4101293405a4901291405a418f05260f1417704e5c91316844a58e121012d723a3508e05423834401f1b003c60012db005b608e4d123526c8dc5823526c8d04a23234000e90003c50016d423134400e96003a508a80922f46c00f1822e36c016d802926878c9600a96c01a5a00696483c580069580180b00881c8b0d400395000ed0005a4000f18005b608acd100396800e5822a1549591b807c6d94d1b003c6901f1965246200f18403c6003b1564f36e012db64c36c016da404b65924d8805b61016d8010b5502ed3409b4a026d180bb45904d124026e8f49b63b26c01a9a803a6900e9a006a668d899406a648cc98803a6100e9823025501a9500ba4e02e93409a3e0268f427169830585e215976c525c81416804e58d1318b44a56b1210261180b8368a40980882401407a0925871c9000395888c5300794401b59006a68718941fe24800e5700995401e520088540220b1fa2586308c0059588844f00493401b19006a6862c901ee2380165300b9440124e0088440220b22346c00f18006b6401ad5008834884db005b6001299006a540220922746d01b1a406c6589918406c55894db406b6901ad962436101ad5406a6a01a9a006a587149098a2328885380994a026519b21428804f80b93a02e4d97713201a4b4088460220d80882c 14 16383 6 63 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3270f0c10b001ab56a81a221deb6f21b816d0578f552550150112084705181373ccc4300c9c926049801e207801c08700190c0580004000 0x1f1b00ac608689800c96c01a5a0069648645800695802207009c6e01f1b407c6c00f1a407c6599118803c6198d18007c55012db405b69012d9405b61042d5409b4e02ed3409b45026d0a6226e0269b66026c01a9a805a690169a006a6602699406a6402698805a6101698009a5501a95009a460269165f23e0268f42e16985c585e8159026525cb1419784a40992101e1180b8360260980882402c07804b6c9209024734001f15403b4e016d2805b4600ed0804a5502693809a490269080ba4191890003a3d0168e403a350168c5e715996c4e61413101e1180482602807a43230908d02162609645b00696801a5921416001a550088140271b804c6d0131b006c6a0271a406c6801b19804c650131925c4620271865a46001315406c5401edb403b6901ed9403b6101ed5409b4e026d3404a6d0169a404a6501698404a550269380ba4d0268f809a390268c80ba319048c02c16984c585e6159026526581410121180884401e0d80482602407803c6c944db24b360026d3006a6801a99006a5402209004b4c01251007b4e012d3404b4c012d1407b4201e91a5524501e8f807a3d950524079416884e58f1318bc4a56f12101f1b25036c928d800bb4400e9a006a6401a95006a4402209004b40012d3006a540128d0088240171b25136c940d8009b4c01a9a006a6401a95008824012d3007944012d3804b4d012d3007b45012d0804a4693891404a3e0128f64d149012505dd1397284c62e1295b848404b4c01a95006a3402209009b4401a91006a3492d1b24a460012db009b440169a006a6401a95006a3402209004b5c8c89163f23d8e88d5e514991c4e6111318b00980801e914d723f3508489424315c84454009b5e012d7404b5c026d6404b55920d4809b51918d4004b458f897403a598e495403a518c491409a3e9108f42a159840545e41490264e6421310120da2b02601c07803c6c 14 16383 6 63 11 2047 22 4194303
def cc_26_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf81942f2806308c4096492b64d01b9a97283650048088e08f891af0b0d46102b24119322c145807948e829a0c2f922fc0542878c0e821d00169000b 0x6c6400f16009c54012d7003b58026d5003b509409027e2380128d0088449f11b003c608d4db003b6801ad9003b6001ad50088347e89800596001a5500881401b1b80bc6d0171b27f36d01ada406b659f4d8406b55026d367b349026d140bb4101a9a806a6901a9a006a6601299404a6402e98404a5501a95006a4601a9140ba3e93c8c806969894584069599e85240b94102e4a5951210220d8048260220900881e012d3a4d3420128e80394e01e5280794600e5080493a0124b404b4f012d3404b4b00ed2404b4701ed1404b4300ed0404a4701291804a450128fc04a3e0128ec04a370128ce4c23201252e7814901250c0494177c4edd01330124ac0492901248d9312101ad9005b5802ed524b34001297003a5802e95005a509d093007a440220d006d6401ad924a350016d200bb4400e97009a5400e93005a4802691003a40022150088349d11b003c6002edb003b6801ad9003b6001ad50088347b89800496001a5600881c9d91b406c6901b1967546101b1540bb6d01ada805b69016da006b6601ad9406b6401ad5406b549a0d3a4934201a9b80ba6d0129b27324e02692809a468cc90806a3e01a8f4069698905840695968c4e5921319c84a577121022118088360220d00881e016d566f354016d3e6734e016d2c05b47016d0c05b4201693c03a4e01692c05a4a01691c07a4601690c03a420168fc05a3e0168f40c95903252c0c9430164ec0c9390164cc059310164ac0c92901648c059210160d84c03403207806b4f012d2c04b4701ad0c05a4f01a93805a4d0168fc05a3b0168dc05a3301252c0694901a50c0c9410324ec0c9330164ac059230320780d82c01ad7805b5901ad4805b51032d4006a5273c90804a3a01a5780695201e528079460124b4e50460120da6e01e01b17c05c5e01ad7c0eb5d012d6c04b5701ad5406b5301ad3c06b4b01ad1c06b4301293c06a4e01a92c05a4901a90c06a420169066f2400128fc10a3b0128dc10a3301256c0695901a54e6d15101a52c069437784edcd1330124ac1092301a178e40360120980f01e00f1b006b4d00ed2406b4500ed0404a5501293405a4901291405a4102e8e40ba317ac5666a1498745040b9296444840482603807806b6801ad9006b540129b008834016d3805b4d01692807a4602e8d805a350325640c93902e4c40c9290164840c81e012db00cb608789800a96c01a5a0069648745800695802207007c6d00f1a407c6500f1840ec559acdb80bb6d9a4db006b6a00eda403b6801ad980bb6501ad900bb6200ed8403b6002ed5406b5497cd380bb4d02e9b804a6d0129b005a69012996682620169866726001295409a4a02e92409a4602e90409a360268d43016986c585ea1599984e40b93102e4a5901210261180b8360220d00482603407807c6c01a9a006a6401a9500882400ed3404b4500e91809a4500e8f803a3d02a5640a94900e5040a9290264840a81e0171b007b55012d3403b49012d1403b4101293403a4901291403a410268f809a327a456661149864504099397304c40783603007807c6c00f18004b6c016d8009b448d49b003a6801a99003a6001a95008824 15 32767 6 63 11 2047 22 4194303
def cc_26_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xee99ba8f567e70fbdc35c7eb8056c1ad035612a61d4c0a70b481a64b46987cc2f121da232646012a56d3a426443ac8548480a0fc117a009981200009 0x7b4b01ed1c03a4b01691c05a3f01e8f805a3d02611c0783f01e0dc0382f01609c07c5b01b16807c5701b15807b5b026d6807b5701ed5805b4f016d3805b4d01696c09a5701e93c07a4e00e93407a3f01e8f805a3b0168e405a3301e8c805a31a788c00985701e13c0884d01e11c0784501e0fc0e83d01e0dc078350160bc0e82700ed2c03b4700ed0c05a4b01691c05a4300e8fc03a3b00e8dc0684f01a11c0383f00e0dc0582f01609c03b4b00ed1c05a4b01691c03a3f00e8ec03a3702212c0884700e0fc0383700e0cc0582f01609c0582300f16c03c57016d6c05b5700ed3c03b4b00ed1c0395d00e56c0395a00e55c0695600e5569c15400e53c0394e00e5340393f0164f80393d00e4b56b05700e13c038470160fc0583700e07c0381d00e0680381700e05808815a6c0500bc5b02f15c04b5b012d5c04b4f012d3804b4b012d1c04b43016d0804a5b01295c04a4f01292c04a4701290c0595b01655c0594f01652c0594701650c0b85704213c108470120fc048370120bc0482701607c05817a6051006a64a4c97007a540165300392c01a5600886c5a01529315800e540079443b015008844016d000395c01e5200a940022170eb044a5d17805c52016d2a9626a5e89980aa5ea54968fa25602a9480596aa5059a9215e01656a911560165480593d59c198ea0560161380582e0160780581c03f16c0fc57016d6c0fb57042d3c05b4b042d1c05b4302256c0695a02255c0695602253c0394e02252c0794a02251c0794602250c03942022158088460160f80581eb6916eca457016d6ec8357b18d3ec434e016d2ec3347016d0ec2342a648e80595bb0456aba157ae455ab114faac5380594baa852a9f147a7451805943a6850a9912d59815d5004f3a411c0583f1440dc0581f04407690017a3c0568036c016d823526c0169a004a6400e98006a540220920926000e5800695402205006c6e0271b403c6c01ada806b6901ada006b6601ad9406b64026d8406b5501ad5006b4601ad167f26d01a9a406a659d898406a550269368d24902e91409a410268e65623101a5a62716101a5668c149026504099397544c4078360220d00882602207807b49950d0407a4a01a5280593e0124e8049360164c80792d01ad1c06b4601ad1407a4f01293407a4b01692407a4701291407a4301690407a3f01e8ec07a3901e8dc07a3394c8c40794ba285240794301e5040793b01e4e40793374c4c5a512b66448e7e36c016d8009a6c0169a004a6401698006a54022091fe26001e5800695802207009c6d01b1a803c6900f1a006c6601b19406c6401b15406c5401adb809b6d01edb006b4e01ad367d26d01a9a406a659d498406a559909265224102e8f68823902e8d63323101a5a62616101a565e0149748506871396c84c4088460221100882602207803c55a1115003b4f00ed3803b4d00e93c03a4b98c92403a4700e90c03a4100e8fc03a3d00e8ec05a3900e8dc04a3500e8cc03a3102a5640394b02a5240394300e5040393b02a4e40393300e4c40a92b02a48c038463a01100a81e00ed3c06b4e00ed3406a4f01a92c06a4701a90c03a3f00e8ec03a3700e8cc0694b01a5240694302a5040393b00e4cc0a92b02a48c0a81e0360b006c5e00f16406c5200f1440ac5001a94807a4a6608c80695e01a5480493a0124d80692d01e1184e036a0c07806c5f00f17806b4f01ad3806b4b00ed2406b4301ad0803b41a10d0006a5f04297406a5b01a95c06a5501a94c06a4f01a92c06a4701a90c0ea3f01e8ec07a3703a8cc0695b01a56406953a085440694b01a50c0793b03a4cda412b65848c0685e01e0d84d02604007803c5c017162354540131427c35801ed528024801291251230 15 32767 6 63 11 2047 22 4194303
def cc_26_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1fb00eb07a81d45af18bb06d46b016c00ae0aa45a41615f85021407c25f0076195df3a74e023800e003410c433100ac62a049062208022 0x5d60016d82bf2600165a005960ad0532a2144af44d0088140175bac046d02b1a6a646502b186be455016d66bc34e016d0805a3a01656405958acc5380594aa84518059420164b6bb06d5e8195750550160769401501717806b5f01ed7406b5b00ed6406b5701ad5406b5300ed4406b450169240ba3f0168ec0ba370168cc0685f0221740685701a154068450360fc0d8370160bc0b82701e51005b60ae098005968016582b415401e51004b6c016d800ba6001a5900695400f14005a50ad51b003c60ad115006b6401ad5004b4c016d0010a4001e5100881402b5aab756602b1aab646601717805c5d016d6403b52016d4405b50012d1405a3a0165aab3166016568059590165600a95600e5480595100e5400a946016514079440164b40a85d3d81540a84dac81140581da4805403c5eac0d7803b5d00ed2405a59016946af05d3c815574045ab51b003c6004adb003b68012d9003b6000f16c03c5a00f15eae45600ed6c03b5a00ed5c06b5600ed3c03b4e00ed3405a5bab095c03a4b01692403a4700e90c03a4100e8dc04a355c015c0384f00e134038473c01140383f00e0f4038370220d40582f14809c07c5b01f15c05b5b016d5c05b4f01ed3805b47016d0c05b4201656c0595a01655c0695601651c079460165140593f0164f80593d0164b40985701e13c078470160fc0583701607c0581d01605c0881501a5900394c012db004a60aa05b2a706c00e5700594801650005b60a9098005968016582a215400e53005c5000f1a006c5801edb00ab60a88d5005a3000e57008814aa55aaa6566a951aaa346601717805c5d02ad7804b5d02ad700ab4e016d2405b42016d0405b400168e80596aa845980a95e0165740395c02a5380594a01652405948016508059410165000592da80174fa055548134ee04501607691015 14 16383 6 63 11 2047 22 4194303
def cc_26_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcad5886ae0d4079745281a50048088d0d180a2e0c3c887810f01f89be827c04f315de239c85e56b51d3eb244e393e6c18a6c8e5a0eb804640020000 0xfc5b03f15c0bb5b012d5c04b4f032d2c04b47032d0c0895b01a5680895701a5580894f00e5380894b01e5280894701e5180894300e5080483601207aec45bba115c0bb5b012d5c04b4fb9cd380cb4b012d1c0cb43b98d0a9923201256ee515a02e55ee415603253ee314e01252ee114a03251ee014601250edf142a644b59b05755013d0d0470320fc0483701207c1301d03205ede01500e5300395c0265500d94c016520089440165000881402b5940ac6500ed7803b52012d3405b49012d1405b4102e8e80395e02a5740395c01e56807956a945540995400e5480394e02a5340394c0265280594901652009946b705140994400e5080594100e5000b92d02a136db04503e0740f8150175b2d526001a5a00696401a5100793400ed6404a5201255ad815501e4e8079360124b410845012db2d42600165a00696401a5500794401e4d00492401a4900ad6cb54db2d436001a5a00696401a5500794401a4900ac5902ad380ab42b488f404a3a0128dad1235afc556b814d01e52807946a90514079440124b40692a01a49804925012491980550175b003c5c0129800696400ed6404a550221740885565c116a816c00e5500394c03e0500896c0165a00d96401658006954abc530079440220700ad6e02b166d936e012db6d736c016da404b65b58d8805b61016d800ab4e02ad0ad3262b409800ba3ab3c5bace16db345b00696a0165a40596801a59aa616501a592cc16201658405960af85540695400e53ab714dab85300794a01e51aa314501e5100394202e4b6cb06d4241959605503e0740f81500ed600795c00e56012954016542ad14c01e51004d6eb251b404c690131940ac61012d6404b4e016d0804a3a0125b80596d04a5b2ac14e016528099460165080492d0421b4048650421540581d03e05406b5a01ad5805b4a01696804a5601292403a4201290405a400124a80883d0220d40582d01209404c6a02f19805c5e01317405b6a012d9805b5a012d6404b5600ed4804b51016d4004b46012d1404a3a0128e00596a02e5980595a01e5580395201251805945b1c5100492d012134108450160f4048350160741081501656abd15600e5080492d0160769801500f16c0ac5700ed6c0ab5700ed3c05b4e016d340595baf055c0594b01e5280a94701e5180394302a4dc0a936b144d40492d64015c0384f02a11c0383f02a0dc0581fa5c05c0bd6a01359804c5e01717404b5e012d740ab5c012d3804b49016d0804b41016d0004a3a0165a80b9660125780595d02a5700394e016528039420124b41085d0121540581d04205403c5b02b15c03b5b016d5c03b4f02ad3805b4d0168e80595b01655c0394f0165340594b0165280594701e51805945a785100593b0164e80592d63415c0384f02a11c0383f0160dc0581f01605c05b4f016d2c05b47016d0c0595501653c0394e01652c0594a01651c0794601650c039420164fc0593e0164f40592d03613c0d8470160fc0583701607c0581d01605c08815016d6003958ad453007944 15 32767 6 63 11 2047 22 4194303
def cc_26_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x838683027aa2778c6ee3671f670066c16681658464c364c0638562065c9656984e614d4445de450344c143853ae3341b2d1c265b20d61a1b16cd0ee0075e001d 0x16da006b580129b00ca60bfc95003a4001653008814c191ab0346600f1680cc590331630236ac00d9803b5e032d6403b5200ed4403b5000ed3803b4d00e9680396abf85980c94e00e5340594c0324f80393a00e4e40393800e4c80393100e4c00392dbf41348604530c0f47e03500e076f1015012d2c04b4700e92c03a4700e8fc04a3e00e8f40b8470120fc0483700e0bc0382700f16c0bc57012d6c06b5a012d5c04b56012d2c05b4a012d2404a5b02e96804a5701295803a4f00e93804a4b01292403a4300e90804a41bec90003a3f00e8f803a3d02e15c0384f04211c0483f0220f4048370120d40482f0420b40482701209403c5b00f15c09b5b026d5c03b4f00ed2c07b4900ed1c03b4300ed0407a5b01e95c07a3f01e8ec07a3701e8cc0395b00e55c0393f00e4ec0393700e4cc0985700e13c0384703a0fc0e83701e0bc0782700e07c03817be051006a64bcc93004a4400e5700392c01a5600886c6a0152f3148016500049341f41100883400ed400594c0124e00c9300221307c034bdd16403c5100ed6af626a6d49980ca4ebd4928862460329080396abd059af214e00e52af114600e5080393d69c1980385e1ec1180382e00e0780381c00f16c0ec5703ed6c0fb5700ed3c0eb4b03ad1c03b4302256c0695a02255c069560224fc0593e0224ec0493a0224dc049360224cc059320221580384e0220d80381e00f16f37457cd0d6f2435700ed3f2234bc80d271f34700ed0f1e341be49280395bc7456b16157c5455b0d13fc1c4f80393bb7c4eafc137be84d803933a684caf912d69815c0384f44c11cc103f1e80dc0381f060076f0017bbc0540c94c012520089440125000ad6502b19403b5e00ed4804b4d016d2404b45016d040ba3200e5780795a01e5580395200e5380a94d00e5300994a012524049480265180b945026510039420125040394002e4b40a84dbb41140b81d03e05404b6c01a5a0069640135b00896c0125a00c9640125800881402b5b80ac5902edb804b6d012db005b69012d96eb362016d840cb6002ad380ab4202e8caea16e02e5b40c96c01a5a8049690125a00696602e5940696402e588049610125800394e01e5280794600e5080b92dba41b5100656901540b81d03e05403c5b02b15c03b5b012d5c03b4f02ad3804b4d0128e80495b01255c0394f0125340494b0125280494701e518049450124ec0493a0124b40b85700e13c0a84700e0fc0483701207c0481700f16c0ac5700ed6c0ab5700ed3c04b4e012d340495b02e55c0494b01e52804949b885200a94701e518039430125040a93702a4d80c9350164b5a005700e13c0a84700e0fc0a83701207c0c817012d6404b4f012d2c04b47012d0c0495501253c0394e01252c0494a01251c0794601250c039420124dc049360124d40492d01a1540d84f03611c0483f0120dc0481f0120740481702205404c5e01ad7c07b5d01ad6c03b5901ad5c06b5501ad4c03b5101291404a3f02e8ec04a3702e8cc0685f0221740685701a1540d83f0360dc0b82f01209c03c5b00f15c03b5b00ed6803b5701ad5803b4f00ed3803b4d02e96c04a5700e93c03a4d00e92c03a4701291403a3b0168e59c05700e13c0384700e0fc0383d00e0dc088350320bc0482700ed2c09b4701252c049470124dc0a9360124d40492d02611c0383f02a0dc0481f01205c07c5b01f15c04b5b012d5c04b4f012d3804b4b012d2404b4301ed0804b41b88d000495b0125680495701a5580494701e518049450124dc049360124d40492d02615c0784f01e11c0483f0120dc0481f0120740481702205407c5b01b16807c5701b15807b5b01ed5c04b4f012d3804b4d02696c04a5701e90c07a4200e90404a3f01e8f804a3d0128dc04a3501e8cc07a3202615c0784f0221340784701e1140783f01e0dc0c82f01209c03c5b00f15c04b5b012d5c03b4b012d2403b4700ed0c03b4100e56c0395a00e55c0695600e53c0394e00e534039370124d80393500e4b40b85700e13c038470120fc0483700e07c0381d00e05c08815 16 65535 6 63 11 2047 22 4194303
def cc_26_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9e5866b09580a53d2829034618db3ae1d02dc6692b4819c4c455d29f7cf807063801c00bd221f0e10700380144071838004c001 0x5c5b03315c03b5b00ed5c03b4f032d3803b4d00e8e80395b00e55c0394f00e5340394b00e5280394701251803945bec5100393b00e4e80392d72015c0584f03211c0383f00e0dc0381f00e05c03b4f00ed2c03b4700ed0c0395500e53c0394e00e5340393f0164f80393b00e4e8039370124d80393300e4c80392d00e13c038470360fc0d83700e07c0381d00e05c0881500f16003958c444f00493400f58003c60c6c9800396800e5831013cbfc4d31913402205003d6e00f1671c36d032da703365032d871a355c60d2403b4100e9280395900e5630f13e00e4eafe13600e4c80392dc5c1b5b50656c01540381dbd005403c5e00ed2406a5f01297406a5b01696406a5701295406a5301694406a4500e8fc09a3b0268dc03a3301a17c0885d01a15c0685501a1140383f0260dc0d82f03609c0493400f1831426000e5a003960c405500493401f1b003c600269800496401a55003c5000ed431136c016d831035401299006a5401ed6003b5003a8c0049340220500cc6ac4d19803c5e00f14803c5100f1400cb6ac48d9803b5600ed3803b4d00e9680396ac3c5980394a00e524039480325180394200e504039400324d8039350124d00392d032134850450320f70e03500e076f2015c30db005b6004a9b005a6801299005a6001717803b5900ed470a25e01697405a49c24174810556b811403c5bc2d15c05b5b016d6805b57c20d5803b4f00ed3805b4700ed0c03b4201696c05a5a01695c06a5601691c04a4600e8fc03a3e00e8f5ab05700e13d140470160fc0583d0160dc7f0350160bc0582d01609c0882501a5900593c01f1b007a60c145b30406c0165300393800e4c003c60c049800396800e582ff1540164f003c50 13 8191 5 31 11 2047 22 4194303
def cc_26_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2b78f5ae8dd59ea02d1f86303c0968082fa1db1134866900ca2188330826082b9217202e405326a40944127454c889120cd5960e1cbe331834c801a 0x1b16407b4f01ed2c07b4701ed0c0695501a51c0794601a5140693f0164f80693b0124e8069370124d8069330164c80692d01a1540784f01e11c0d83f0360dc0681f01a0740681702205406c5e01ad1406a5f01297406a5b01696406a5701295406a5301694409a3f01e8ec07a370268cc0685f0221740685701a1540983f01e0dc0d82f03609c09c5b01f15c05b5b016d5c05b4f016d2c05b4a016d1c07b4601696c05a5a01695c06a5601693c03a4e0168fc05a3e0168f5d705702a13c078470160fc058370160bc0582d01609c0882502716c07c57012d6c06b5a012d5c04b56012d0c03b42012d0404a5b01295c04a4b01e92804a4901291c04a4601290c04a410128fc04a3e0128f40b85702a13c078470120fc0883d0120dc048350120bc0482702716c07c5703ed6c0fb5702ad3c07b4b01ed1c0ab4302256c0695a02255c069560224fc0593e0224ec0493a0224dc049360224cc0593201e1180781e02716c07c57d14d6f4135702ad3c07b4bd00d2407b4702ad0f3f341be49080795bcf856809957cf45580a93fcf04f80793bb844e80a937cec4d807933aa84caf912d75815c0a84f01e11cc503f24c0dc0781f0680740a817ce805403c680125b00396804a59003960c304f00493400f5b803c59ce0db407b6901ed940cb6101ed2403b4100e9280796e00e5b41296cc2c4f80393a02e4d80393200e4b40e86d01e1940e85500e0740e8150164f00594c02e5100d93c00e4e00893400e4c00881403319405c590171440cb6500ed7807b5a01ed5803b520269680594e0325340594c01252804946c085140b9440165080593e0324f40593c02e4e80393900e4e00b936cd84d40b9340164c80393100e4c00992d0320f73503503e0740f81500f1b32f2600125a00496401a5500493400ed2407a4201e51b321450124e80493601e4b40e85501f1b32e26000e5a00496401a550049340124d0049240124900cd6ccbd1b32e4600125a00496401a550049340124900cb59032d240cb41cb093407a4a01e91b2b245c6c5571413d0124e804936c044d40493401e4b40492a01249807925012491cf05500f5b005c5c01e98004964012d5403a59022174088557381170516c0165500593c03e0500896c00e5a00d96400e58006954c244f0049340220700cd6eccd1b807c6dcc51b003c6901f1973046200f18403c60032d640cb49032d072d262ca898009a4aca45bb2816dc9c5b00496a00e5a40396801259b031650125932616200e58403960c68554069540164fb1313dc204f00493a0124db001350124d0059320264b72506d23c195cd05503e0740f81500f16807c5600ed3803b4200ed0403b4001a96806a5600e8e80394a00e134078450220b40882500f5a807d6600f17803c5d01f15403c5200f14403c5001eda809b6600ed5807b5500ed3803b4d00e96807a5800e5a80996600e5280494600e5080793600e4d72313400e4b40385d01e1540783d03a0d40381d03a0540395ac645580394200e4b40381dbe005405c5b03315c05b5b026d5c03b4f00ed3803b4d00e56f1815700e52c0494a03251c0494600e50c0c9370324db2113501e4b5cb05701613c0c8470160fc0c83700e07ef70170275a807d6601f17803c5d03317003b5e00ed7403b4e01ed2403b4200ed0403b4000e9280396a0265980795e00e5740c95c0164f80393a00e4c80392d03a1740785500e0740e815 15 32767 6 63 11 2047 22 4194303
def cc_26_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e1d9c08951c89ed816278e26fa566655ce658d0560b4c28465740193a57341932c531853006300030002e472915215f204418de180317c116850de3071b001c 0x3c5d00f16803c5601715762454d80daa3636600ed7805b4e00e9ab5f26600e97803a5d01693803a4d02a5640395102a5240594102a4e40a93102a4a4039218a41980385e0161380383e00e0b80382c01a5680695600e5380593e0224b40885600e1380583e00f16c0ec57016d6c0fb5700ed3c05b4b03ad1c08a5b01a96808a5701a95803a4f00e93805a3f0168f80f95b02a52c039430324ec059330224ac0892902248f5d1210221580384e0160f80382e00f16f87457016d6f8635700ed3f6734d016d2f6434ae10d1f82346e00d177034400e96f6f25adac95f6925600e93f6824ed9c93405a3fd988fb6423dd4c56c0a94bcfc52403943c785040c93bb984e405933b084c40a92bd8c4a403923a684862805700e13d340470160fc9c03700e0bcc902dd7809f5c0250c807c03b5f026d6c09b5700ed4c03b4f01ad2c0cb4901ad1c03b4301ad0406a4a00e57c0695d01a56c0695a01a55c0795601a5540694b01a5280693f01a4ec0693701a4cc0385f02615c0384f01a134068470361140d83f0360dc0681f01a05c0bc5f01716c0bc5701714c06b5f02ad7805b5b01ad5c05b5301ad4806a3a01a57c0695b01a55c0695301653c0694d01a52c0494a01a51c0494601a5140693b0124e80d85f03615c0584f02e11c0583f01a0f4068370360d40681f01a05c03d6902b19406c6402b1780ac5d02eda409b5a02ed6409b5602ad4409b46026d140395e01e5680795600e5480394e02a5340394c02a5280694901a5200a94604a5141294400e5080694100e5000593e0124e8049360164c9ea06502a1340f8450c00774e0150275a405c690271780bc5d02715409c52026d9406b64026d5809b5502ad3809b4d00e5780795a01e558039520165380494a012518059420164f80993d0164f00993a01a4e4069380264d81293504a4d00593201a4c4059307a01940983d03e0d42e01dd3405409d6901b5a009c6902717809c5d02eda409b5e02ad7409b4e026d2409b4202ed07553400265781295d04a5700495a01a56404958012558099550125500995201a5440695000e5380794a01e518039420164f80493a0124d8059327981940f85d0261542c01dd3005409c5900ed6409b4e02ad340aa3a0265380494a0125180994200e4f80a93a02a4d8039327901542a01dd2c05403c59016d640aa5500e538039420164f80593200e4a9e30550a40774a01500f5a405c6902b17409c5a0271580bc55d5515003b6901ada00ab5e02ad7409b4e026d340aa3ad508e00395e01e5680795600e5480594e012528049460165080393e02a4f40393c02a4e80693901a4e00a93604a4d41293400e4c80693100e4c1e206502a0f40f83509c0774901500ed3c03b4e00ed3403a4f00e92c03a4700e90c03a3f00e8f403a3b0168e403a370128d403a3300e8c40384f00e11c0383f00e0f4038370220d4c802f26809c07b5901ad3c06b4e01ad3407a4f01293407a4b01692407a4701291407a4301690407a3f01e8ec07a3701e8cc0e85501e13c0884d01e11c0784501e0fc0783703a0bc0e827016d3c05b4b016d1c05b4301693c03a4e01692c05a4a01691c07a4601690c03a420168fc05a3e0168f55b04f4c811c0583f0160dc0582f0160b40582702209404b4f00ed3804b4b01ed2804b47012d1804b4300ed0804a5901293c04a4b01291c04a430128fc04a3e0128f41085504213c108470120fc0883d0120dc048350120bc0482701b1900394c0365200894400e50006b640164f00d9380224d005930d2cd000895c012560049540365400885cd2d1534a23800e4f00d9380224d0039300220d34e34fd34d2f4c347d24d0c0894f00e5380894b01e5280894701e5180894300e5080893f0164f80893b0124e8089370124d8089330164c80681ed6916759359d60d3f5734bd58d1f5334304a53f5214e01a52f3e14a04a51f5114601a50f1d14204a4ff5013e01a4eee513a04a4df4f13601a4cec11327841555a04f4c411cc703f2640dc0681f0980740d817d200540a93c01e4e00893401e4c00cc6501716405c51032d9403b5e01ed6807b5600ed4809a520165380494a012518059420164f80993d0164f00993a01e4e40793802e4d80993502a4d00593201e4c4059300264b40c83dd180d40981d03e05407c6c0125a00496401f5b00896c01e5a00a96401e580088140335b809c6e01f1b407c6c00f1a407c65d1118803c6102b1800cb59026d240cb4102690b4316e0265b40a96c0125a8079690125a004966026594049640265880796101e5800593e0124e8049360164c80992dd081b4960657781540981d03e05405c5b02715c05b5b01ed5c05b4f02ad3807b4d01e8e80795b01e55c0594f01e5340794b012528079470125180794501e4ec0493a01e4b40985701613c0c8470160fc0783701e07c0781701716c0cc5700ed6c0ab57016d3c07b4e01ed340795b02655c0794b01252807949b885200a9470125180594301e5040a93702a4d80a93500e4b5db05701613c0c84700e0fc0a83701e07c0a817 16 65535 6 63 11 2047 22 4194303
def cc_26_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf819f031a96340c6818d031a05e54b51f6906d205a01b4015b368ea4adc8f1b1e023813fdd7b90db7163523e232d451505f1049d029a05000610003 0x4b4b012d1c09a4b02691c03a3f00e8f803a3d02652c0493b0124cf7e12bdf448c098470120fc0483703a0bc0e82703a07f7b34bde8d1c03a4b00e91c03a370128d803a3502a52c0a93b02a4e40a93302a4c40392b00e48e44047de40ff7803700e0bc0382702a07c09c5a01315804b4e02ad3404a4a0129200aa3a0265680995602a4e80492d03a1340484503a0740e8150264f00e93c00ed2c0ab4702a8eb7514bdd051c0a93b02a4e80492d90811c0383f02a0df7301fdc805c09b4b012d1c03a4bdb891f7f23fdf08fb7723dd5452c0493bb884e776133dc44c40a92b00e48e4104703a0fc0483700e0bf620270d007c03b4f00ed2c03b4700e95403a4f00e93803a4d00e8fc05a3e00e8f40695900e52c039430164ec0593300e4ac0a92900e48c0392100e13c038470160fc0583700e0bc0382d00e09c0882502a07c03c5e026d6409b4900e92409a3e00e8f40a95902a5440993902a4c76d05d8e415631045db4d100882400f5b803c6900f16405b69016d6403b4d00ed2803b46016d176e34400e96403a5800e93803a4d0168f803a3d02a5a40a96102a5240394102a4e40593102a4a403921db01b6360658c01540382dd7c09403c59016d640394e0164f80692d01a1540881d02205403c5e00ed6c03b5900ed2405a5b01696405a4900e8fc05a3b0268dc0695b01a56406953da85440993b00e4cc0b92b01648c0685f0221740685701a1540684500e0fc098370160bc0b82703607c03c5b00f15c03b5b00ed6803b5701ad5803b4f00ed3803b4d01296c04a5700e92c03a4a01292403a4700e91803a4300e90403a3700e8d804a3502a56c0394b00e50c0393b02a4e40393300e4c40492b0124a40492302a4840b85700e13c0384700e0fc0383d00e0dc088350120bc0482702a07c03c5b00f15c04b5b012d5c03b4700ed1804b45d94d1003a5b00e95c03a4700e91803a3f0128f803a3d02a56c0394b02a5240394300e5040493b0124e4049330164c40392b00e48c0b85700e13c038470120fc0483700e0bc0382702a07c03c5b01f15c05b5b012d5c03b4f00ed3804b4d012d1c04b4500ed0c03b4201696c05a5a01695c06a5601291c04a4601291403a3f00e8f803a3d02656c0794b01e524039430325040493b0164cc0592b0324a4059230164840985700e13c078470160fc048370160bc0582d01609c0882503207c04b4b012d1c03a4b00e91c03a3f0128f803a3d02652c0493b0124e40493302a4c40392b00e48c098470120fc0483700e0bc0382702a07c03c5b00f15c05b5b016d5c03b4700ed1805b45d94d1003a5b00e95c03a4f00e93803a4d00e8dc05a3602656c0394b01e5240394300e5040593b02a4e4059330164c40392b00e48c0985700e13c038470160fc0583700e0bc0382702a07c03c5b02b15c05b5b032d5c03b4f016d2c0ab47d5096803a420168c80a95b01a5680a95701a5580394300e508059330164c80392d8b415c0384f02a11c0583f0320dc3302d02a07c0881d02a05c08815d84d6a3935603ad380ea4e00e9340a94902a5040a93902a4c62b05603a1380383e00e0bb6145401ad9006a580221b22a054 15 32767 6 63 11 2047 22 4194303
def cc_26_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc5bc51dc20cb7e9acada55d9e1d93aa8c9c89cb85d0820f79a271df6a1f639a62c36242618361025920521c47e93fe037e02cec22a91d5513a70e5504a70012 0x16d3c05b47016d0c05a5501691c07a4601691405a3f0168f805a3d01e52c079430164ec059330164ac0c92901648c0592101e13c078470160fc058370160bc0582d01609c0882503207c05c5e01ad5c04b5501ad1405a5b00e96405a490268fc07a370168cc0695b01a564069530265440694901e4ec0993302e4ac0592301a17c0885d01a15c0685501a1140983f01e0dc0582f02e09c0d81f00ed3803b42012d040ab4001e92804a3a01a5680695600e4e80492d0220740881501316c06c5a01315c04c5600ed6c07b57012d3c04b4e016d3404a5b01295c03a4f00e93803a4d00e8fc03a3e0128ec04a3900e8cc03a320128c76523002656c0494b01252404943e705040793b00e4cc0492b01248c0985701213c0884d01211c0484500e0fc078370120bc0482703a07c03c5b00f15c05b5b012d5c03b4f00ed3403b4b00ed2803b4700ed1804b45d94d1003a5b00e96803a5701a95803a4f00e93803a4d00e8fc05a3e00e8f40a95b00e52c0a94900e50c039410124ec0a9390164cc0593100e4ac0a92900e48c0392197c15c0384f00e11c0583f0120dc0382f00e0b4038270220940a81f02716c07c57016d6c0cb5702ad3c0ab4e01ed1c05b4302ad0807a4a0168c80c95b01a5680c95701a5580794b0125280593300e4c80592d97815c0a84f01e11c0583f0320dc0c81f0220740c81702205409c5b01f15c05b5b03ed5c0eb4f01ed1c05b4302296c06a5a02295c06a5601e91c04a460168fc03a3e03e56c0794b03a50c0c93b0164cc0892b0224a40892303a4840885601e1180583e0160b80881e02716c07c57016d6fa2357e84d3fa034ee7cd3407b47e40d1405b43d90d0805a5be7896809a57e7495807a47e6c91b902450168ff9a23ed908f75715b01e52f40149c8850f201410324ec059330324af9912901648eaa12197415c0e84f01e11c0583f2740dc0582f3300b40e827e600943601f01b15404b5501ad2c05b4a01295404a4f01e92c09a430128fc03a3d01a5640794b02650c0693b0264e40693301a4c40492b02e48c0984f01e11c0683f01a0f4068370220d40b82f01209c0d81f01e92807a420128e804a3201e5280493a0124b4068550360b40881d02205404a3f0128ec04a3301e4ec0793701e4cc0492b01249c0492301a1140783f01e0dc0482f01209c0d81f03605c07a4f01e91c07a4301253c0494701250c0492f0124ac0492302212c0884301e0ac0782301206c0481301317804b5f012d7807b5d01297c04a5e01297404a3f0128ec04a330125780495b0125640495301254b95151e505400793b01e4cc0492b01248c0485f0121780885de4c170048570121540485201a1140783f01e0dc0482f01209c0d81f01316c04c5700ed6c03b5700ed3c04b4e00ed3403a5b00e95c03a4f00e8fc03a3e00e8f76523c02656c0494b0125240494302a5040393b00e4cc0392b00e48c0985701213c0484700e0fc0383700e0bc0382702a07c04c5b01315c04b5b012d5c04b4f012d3804b4d01696c05a5701293c04a3f0128f805a3dd948f00995b01252c0494901250c0c9410124ec049330164ac0592302615c0484f01211c0483f0120dc0582f01609c0c81f0275a804d6601317807c5d03317004b5e012d740ab5c012d3804b4901ed0804b41dd8d0004a5a01296007a4a0128e80996a0265980594a00e4e80492d03a1740485503a0740e815dd514006a640264f37434001a5637345003a4f008824dc91400881c02716c07c5702ed6c04b57012d3c0ab4e01ed2c0cb4902ad0c0ab42032d077134001e92804a3ae3856c0695ae3455c0695601e52c0594a0124ec0393a0124b65805702a13c078470320fc04837e3007c0881de2c05c0881502316c06c5a02315c06c56026d6c07b5701ed3c05b4d02e96c04a5701293c03a4d0128fc07a3b03a8cc0f95b02252c0e94902250c0894101e4ec0e9330124ac10923012118078360120980881e02716f9645a01315f92456026d6c07b5701ed3f9034ed98d340ba5b01295c04a4fe4493b6824d0128ff9123e01e8ef90239e108cf82232e008c770230d5856c0494bb845278f143e285040793bc7c4cc0492bb0c48e5705703a13f8904d01211ca204503a0fc078370420bc048270d407c03d6e00f16404b6d016da404b6500ed3403b4a00ed1807b4501ed1007a6e00e9b40ba6c00e93803a4d01e8f803a3d01e5a40a96101e5240394102a4e40a93102a4a40392103a1b40786503a1540384d01e1140382d03a09404d6e01f1b403c6901319404b59012d3405b4a012d1804b45012d1004a6e0169b409a6c01293804a4d0128f805a3d0125a40c9610325240c9410124e4059310324a4059210421b4048650421540583d0120d40582d03e09406c5a01b15803b5a01ed5804b4e00ed3403b4a00ed2404b4600ed1403b4200ed0405a5a01295803a4e00e93403a4a00e92403a4600e91403a4200e90403a3e00e8f403a3a0128e403a360128d404a3400e8c803a3100e8c00a94902a5040793900e4c4049290164840884d0221140383d01e0d40582d01209409d6a01359803c6a01f19804c5e00f17405b6a012d9803b5e00ed7403b4e00ed3403b4c00ed2804b49016d2003a6a02699804a5e00e9778525c00e93803a4d0128f803a3d0125640a95101e524039410124e40593102a4a40392103a1740485500e134078450160f40483500e0b40e825026d2c09b4700e92c03a4700e8fc03a3b00e8e803a370128d803a3302652c0a93b02a4cc0392b00e48c0984703a0fc0e83700e0bc0382702a07c07c5b01315c03b5b00ed6803b5701ed5803b4f016d3803b4d00e96c03a5700e93c07a4e00e9378324c00e8fc03a3e00e8f40995b01252c0794901e50c0a94100e4ec0793900e4cc0393100e4ac0392302615c0784f01211c0383f00e0f40383701e0d40382f00e09c0a81f02ed2c0bb4701292c04a4700e8fc03a3b00e8e804a370128d804a3302e52c0c93b0324cc0492b01248c0b8470420fc108370120bc0482703207c04c5b01315c04b5b016d6804b57012d5803b4f00ed3803b4d00e96c05a5701293c04a4e0169378124c0128fc04a3e0168f40b95b01252c0494901250c0c9410124ec049390124cc059310164ac0392302e15c0484f01211c0483f0160f4048370120d40382f01609c0c81f02716804c56026d6809b5600e96809a560125240a94102a4e40a93102a4a40392103a1340484503a0f40e83500e0b40e825 16 65535 6 63 11 2047 22 4194303
def cc_26_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xef01db0f8caf045e003bf077626ec0d991b3036216c40d881af0b503e943d2038b66e6c54e0a4172d6e24dbd5d6c3abb75235218b35b642a44308021 0xef91b003c60012d9004d6e0335b3c046d0131a404c65efd18404b590129a804a68cb490804a3aef45380994a02651b261420124b40d86d012194068550360740d815cb094004a40ee85600395001e513b51440128d3ba25c01e953b913c00e4b006d68012d7004a50cac9000395c01e523b4140edc173b514cec80500394cec851003a5ced095006964032533b313c01e4b3b10140364f26e0640220900881c032d6404b4f032d2c04b47032d0f2a2420128ebbb14f00e53bb814b01e52bb614701e51bb014300e5080492d9b41556004f4fc11c0c83f0120dfaf01f022077ae01702205408b5f01ed7408b5b00ed6408b5701ed5408b5300ed4404a3f0428ec04a370428cc0895b036564089530225474213bc944cc0492b04248c048560220f80482602207bc145ef1cd7fc535d012d6fa8359012d5f92355f0cd4fc2351f0492404a3fe888ec04a37e188cc0495bb94567bc153eb45474113bc904cc0492bb2048c0d85feb0174048572ac1566c04557c0fd3e0370420bc048270e007c03b5901692403a3a00e8d80a94902a5040a92902a4840e8550221340884500f5b803c5901edb803b6dea8db003b4e00ed3405a6901299405a6100e92807a4900e91803a4100e8d807a3501e5a40a96102a4e40393102a4a40a92103a1b40786503a1540383d03a0d403b5500ed3c03b4e00ed3403a4b00e91c03a4300e8dc03a360128d40394b00e50c0393b02a4e40393300e4c40492b01248c0384f00e11c0383f00e0f4038370220d40482f01209c0a81f00f17803b5b00ed6403b4901295c04a5501291409a3b0128dc03a3301a56c0695901a54c0b95101a5240993b00e4cc0492b02e48c0685f0221740685701a1540684500e0fc0983702e0bc0482703607c03c5b02b15c0bb5b012d5c0ab4b032d2404b4700ed0c0ab4100e90804a3a02a56c0695a02a55c0695600e50c039420124ec0493a00e4b66605700e13c0a8470320fc0483702a07c0881d02a05c0881500f16c0ec57022d6c06b5a022d5c06b5600ed3c03b4e02e96c04a5703a92c04a4700e90c04a370128d40f95b02a52c039430224ec089390224cc109310124ac109230221580384e00e0f80482602207803c5bea515c03b5bea0d680bb57e9cd5803b4fe68d3b6734d02e96c04a57e8492fa024ae7c92404a47e4491803a43d9c90404a37e448db9b235d6056c0a94b00e50c0a93be984e403933b7c4c40492bb9c4a6c6123b104866505700e13d3504700e0fcaa03d0420dfa50350420bc048270dc07c03b4901296404a3d0128d40c949032504099390324c410855022134088450135b803c6901319403c61012d6404b4e012d3404b45016d0804a6e0169b7a326c01291804a450128f805a3d0125a40c9610265240c9410324a4059210421b4048650421540582d03e09403d6a01f59803c6a02719803c5e00f17405b6a012d9803b56012d5404b5400ed4803b5100ed4003b46012d1405a6a02699803a5601295403a460169178524400e8f803a3d01e5640395102a524039410124e40593102a4a40592100e1740785500e1340e8450160f4048350160b40e82500f16c03c5700ed6c03b5700ed3c03b4e00ed3405a5b01e95c03a4700e91804a4500e8dc03a3601e8d78323402656c0394b00e50c0393b00e4cc0792b02a4a40592301e4840985700e13c0384700e0fc038370160bc0782702a07c03c5b01315c04b5b012d5c04b47012d1804b4501696c05a5701291c04a460169178124400e8fc03a3e00e8f40b95b01252c0c94900e50c049410124ec049330164ac0592302e15c0384f01211c0483f0120dc0582f01609c0c81f 15 32767 6 63 11 2047 22 4194303
def cc_26_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xd603ab074e269c0cf919f033a16740ce819b0b283e443c8037766bec4fe091b9182dfadb9d667b0af81542a39c42146678c81121c15ba0a840a28005 0x3d913401e913de24c012913dd13c0164b006c6801f16006a40b448c00594c0124e3d8130f6c133d913cf580500593cf584d005a4cf609100696402a573d713c0124b3d50140364f2830640220900881c02b1640ab4f01ed2c07b4702ad0c07a4ab408cbdf13f0164fbdc13b0124ebda1370124dbd41330164c80692da081540a84f01e11cd103f2d80dfd301f022077d201702205408a5f01297408a5b01696408a5701295408a530169440ea3f01e8ec07a3703a8cc0895b036564089530225440793b03a4cee912bb2c48c0685601e0d80882e02207bec45efb0d27ea25ffa097406a5be7896406a57e48957e6253f94947a923f01e8ec07a37e1c8cc0695bcf8567e0153f445440793bcdc4cee812bb2848c0d85ff40174068575141568104503a0fc078373400bcb50270e807c03b4f00ed3803b4d00e92c05a4900e91c03a4300e90403a370128d40a95900e52c0394300e4ec0a93900e4cc0393102a4ac0592300e13c0384700e0fc0383d00e0dc088350160bc0b82702a07c05b49016d0407a4a0165280593e00e4e8039360164c80792d02207408815016d3c05b4e016d3407a4f00e93407a3f0168ec05a390168cc05a3101e52c0794901e50fcd14101e4ec0793302e4ac0592301e13c0884d01e11c0784501e0fc078370160bc0b82703a07c0bb4f016d2c0bb47016d0c05a3202e53c0394e02e52c0794a02e51c0794602e50c039420164b56204f51011c0583f02e0dc0b81f0220740b8170220540bb5502ed3c05b4b02ed1c05b4302293c03a4e02292c07a4a02291c07a4602290c03a420365674614bcd450c0b93b0164cc0892b0224a4089230364840583e0160bbc135502ed3c05b4b02ed1c05b43f049540ba4ff3893805a4be789280ba47f3091805a43dbc90b59159d1452f3414302e4ec0593302e4afcb12901648ec112158413d430470160fc0b8370160bccf02d02e09fca0250e407fb926000e580069540164f0049340135b804c6e0271b403c6c012da804b69012da004b66012d9404b64026d8404b46012d1404a5901292404a3d0128d404969f00587c814902650409939ccc4c40d86d012194068550261340d84501e9280494a00e4f80493a0124d80393201e4b40e85502207408815012d1c04b46012d1407a4b00e92404a3f0128f404a370128d407a3301e52fc614901e50c0794101e4ec0793901e4cf311310124aec912303a1540784f01e134078470221140783f01e0dc0e82f01209c0e81fecc980079600135b809c6d0131a803c6900f1a004c6601319404c64012db809b6d01edb004b4e012d3404a5901293404a450128e404969efc58744149cc0507c4139c984c40d86d012194068550360f40d83500ed3c03b4e00ed3403a4f00e93403a4b00e91c04a4500e8ec05a3900e52c0a94900e50c0394100e4ec0a93900e4cc039310124ac0a92300e13c0384700e0fc0383d00e0dc088350420bc0482702a07c04c5f01316c04c5701314c04b4f012d2c04b47012d0c05a4f01692c05a4701690c0495b012564049530325440c94b03250c0493b0124cc0592b01648c0485f01215c0d84f03611c0483f0120dc0582f0160b40582702e0940c81fee49632f24000e563be14c01e5132e250ecc9200395c02655007948 15 32767 6 63 11 2047 22 4194303
def cc_26_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xa039352e34dc1167630cc81570a98545388028c4f18022238277444287450e801a0c0aa8005 0xed3c03b4e016d1c03b4300ed0805a4701291803a3f00e8f803a3d0325640994b00e50c0593b0164cc0592b0324a4059230164840384f02611c0583f0160dc0582f0160b4058270220940c81f00ed3803b420128e80394e0165280594600e5080393a0124b40881d02205404b4b016d2803a4f00e93804a4b00e90c03a4200e8fc03a3e00e8f40994b00e50c0493b0124e404933fc44c40492b01248c0384f02611c0483f0220f4048370120d40482f01209c1081f00ed3c09b4b026d1c03b4300e9080993f0164f80993b0124e8099370124d8099330164c80392d00e13c0984734c0fcbb03702607c0881d02605c0881502715403a4f02692c09a4700e90c08a3f0128f408a3b0168e408a370128d408a330168c40d95902652c039430224ec089390224cc0d931bb44aedb12300e1380383efb1157ec35500e93c09a4b02691c03a4300e8ffa823d0268eff22390268dff023500e8cf6f231d685640994b00e50c0993bfbc4e403933c744c6ec12bb6848c0384f02611c0383f5900f409837fb80d4d202f2e809c3b01f01a97c06a5b01a95c06a5300e93c03a4b00e91c03a4300e8fc03a3b00e8dc03a3301a56c0695901a54c0a95100e52c0394300e4ec0393302a4ac0a92301a17c0685700e13c0384700e0fc0383d00e0dc098350360bc0d82702a07fdd2600165800695400e5300794401b5b80bd6d0175b006c6e00ed6406b4901a9a806a6901a9a006a6601299404a6402e98406a5601a95407a3a01e8d806969f90587eb15902e5440b929b644840d86d01a1940b85d036154068450128e80394e01e5280794600e5080493a0124b41085502207408815012d6c03b5901295c04a5601295404a3b01e8e804a370128d804a3301256fe915901254c0495101e4ef381330124ac0492901248ed712101217c0485d01215c088550421140e83f01e0dc0482f01209c1081ff5c9800496001b5b806c5902edb406b6a016da405b6801ad9806b6501ad9007b4a01ed1806a6e02e9b404a6c00e93806a3e01a8f406969f8c586eb139b584c7e7129b304840d86d01a194068550360b40d825016d3c05b4b016d2805b4701ed1805a4f00e93805a3f0168f805a3d01e52c0c9430164ec0c9390164cc059310164ac0c92901648c0592103a13c078470160fc058370160bc0582d01609c0882503207fdd268b548c005968f884f004934b50903d72380165300b9440124e3e236c016d8004a6401b5b80ad6c01b167e436d01ada406b65f8cd8406a6a01a9a007a4ab4c8cbe113e02e4e80b936b304c80692d0361b40686501a1540d81d036056d224001a8c3de14801650004934 15 32767 6 63 11 2047 22 4194303
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_31 (Nat.sub p 992)) (cc_26_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_26_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_26_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_26_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_26_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_26_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_26_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_26_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_26_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_26_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_26_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_26_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_26_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x7dc8e7f1263f7235fb89cfdc0d401697e8349facacfa097fe92b3e825df9c94fa094fd04a3f0b6df85b0fc4db3e127de8153f489ffba933dd279e913bf6c267a44dfd9279eaa44f549e7ac4d3d5029e9133f480ffa405fd02a3e805d005a3f9493bcd283e5246f2894f9409401497e4149eb1aff8c527ac6bbe2139eb1a9f58d47ac493dec6def630f7d1b3bd29dd6153eb8a7f72973b9279d714bedc2e75c51fb5299d8a54ec49e764513b1029d7143eb80ff5c05fac2a3d605d00523f54db3a58afd2b5ae95ab74a4e7a506a00a3fe8d36730d5f9869fcc34ee61a6f3096b984adce141e61237308fb98253cc0250051df1316b932a3c9950e4c2e71315b8947dc4a39e24a1f1656f8b2afc581fe2c0bf125078909a00a37d722beb8d5f854b9ae347e0d266b8d1b81499ae345dc51fefa4af7d247b8a3ede1a5ef0d1f7807fbc037dc51eee24cf72297b9147dc80fee405f71263ae344d712d6d8d136d689b606dd712bed45475c4adae24ed7126eb88fb65689ae23dd7094ebf153618a9afb6ad7d336b809f5d243ae02500519e91167486b3a434fd21a5e90d1f548a9aa238d21a1e9053b4828da413ed209b692d3f49697a4b47d2a2a6948e349687a4015004a5e8c0d73a6b7a1462d08b76841b73a6af9d349ce9a0e7456b3a2ad9d13ece89b674054012779c36dbbe2be6a4d73506b77b5bc9637664517258d992c62cba3665d183254c595a4dcad22e4a983252dd9296dc94b664a58b250db77b57c8c9a5ded2f2126b77b49bbda3dded06ef2b58bb6dc6d3062ed57192698bb49c5c36dde55eef2ad8a260c3a3361cd9b106d988354c38b361c0d6ef27f8636cc222be1297b090bb84356bbc9f5fb1ab042d98206cbf6335fadab014c17eb66bfd2a5fa59afd09b77937bed205de4daef25b7c144bc62cde29aaf149578966bcca45e253af128d77817bbc0a8024ceed08b6f45bba5b15d25bae90db6f457b79a75bcd0ade2b56f156b78a75c4d02de2956f146b78a15bc054012576d945b6c22d1f16ecb6dd6c155b2db6596d8ad46d96a360b2d315a28f6d146b65a60b2cb75965b6cb2d965962b2c36d1f15ec98db47b57b1ca251ed3ec526b47b4ea3da3d1ed0a8f2b55dc6dafd30577156bd2695db4eaec36d1e55e8f2ad5c260acab356519ab48d95a454ac8b35641168f29f57b5eabc2ed5915aad8d956257a3ca751e52aa0ad55396ca9c3654159aa08d552260a8233544d52a02cd5005da3ca3d3c8c28f28d4d954a6c0a51e50a8f25b4c144a462f5229aa914b548966a4cac52257a912ad47817a3c0a80248e8c49346149599afd14525666bb43a39a1c9caccd4d666a341340a0c0f5045456668b402489e9b6cfc8e27a6c33e46c9e9a4cf4525664bf3c1495992ece51b6728c33a46c9c9274e44a5664a6b32519b5204dc07a6d2a2b3245999b74d4526666d933262999304cc4e56647f2f46297a304bc9ba612932f26c9791f4bc4a5664772c46296c9ccb1182592d92c1415991bc531ba5448b2a1498a63645318a506d9283608a5b749a9164d29314b6c92a36495182296c52135291c9cc84d42456b92123d90cae4844c62968914a6e8fda047cd12294db1e1498a536474d42376891c3448dcb0452996344d91a1288a531464d023168914a558ba3645cdb229253163508a9a24545522904cb323388236c41186206db1036188e3644053a216d91013e598a9c389221c2910e1447b5a7c308e2182710c1347b5a5c28942142b90a1507b5a3c229021128106c548349c41cd120d268f6b437b4a7c1297209278f694b819ae40cd41ed28f01b4080ca63fc951fe299001447f8a23fc4f1ed286f693f7e9263f44f1ed276fbc587de283da4ddf4680fa13c7b9223dc571f1460f81347b8aa3dc4f1ed266b31517ae363c4d3de96d8f134b79eb03c4d1de58a0f1c5478d1c3c4d0d66292ebc6275db6baed55dc8d8ee36c75da0bae5b9d86d8ec26c75c9f2cc4eda78dcea14569e3634f189d12a8d3b6d7393039c5b1a76aae636c69da4b931b1c96d8d3b4171a3638d181a74c4dfb4970d1a37ed05bf49ae03406fd22b4e981a72dcd396d6eca8370955b8472dc23169cb636cdb1a72cad996c6cc9e34e589b14a0d39556b236358d51ac4d8d616069c9f350981a9280d405469c0b2cc4cd9c8dace455671b13431b1a16d8ce342670b733b1b19d6d8ce14e59895b34551678dacba6065cb62cf155676dcca14559db62ced89916d8b3b4e63a3631cdb167684c5b6c62db02ce9898469cc4234611a13088f585680c223559d302ce5b9672dac01505f5aaafa8f97d464b396c5ee362ce595782d8bc14c59cb12ec941672aab8c545c5b62e29b1712c0b394e5b2362d8db16c4c0b616c59ca12d098169280b405459c0b2cc48c0108ea835a541ab2c44a5504b6b01615412baa08e55d282a823556c9f2a056d576b6ac26055dabaa04e5558cca812b546332a25555128aa81230041f9ab169464b8a3250518a8a8e4bd47256a392751c91a8c540d58aca21293552da844e53f8c0a015c4fcb09aa95d3d2726aa4f4ec9c9aa935392526aa4335520a6cd70d547e6aa334cd2e2644f8d52b696b5d4b5a8a5cd712d27c6a9434ad1c230d6d274c09396c49cb0230d5d182b68c1574609fa42931212788c13b47e342304dd1d2788ca4446c9a232591192788c133354a0a28d75156b88a13e35499a1d5a9114c087566439a921c578d52567556a429302145b0eaacc7535e41c9a9d4d70ea6a481b5c40da81d49490047a802353a9281d4578ea2ba7515c3eeb41d4554f92b8751523dd281d4534f18b479b5c3cca81e3158f169c7514c3bd201d4514eb4a07584c3ac221d4058d52466ba5039c149cad40e50a26b94535c249c2540e10a06fa4537c249ae0c4d70366c14036c181b01b0d80986c03c35c099aa158d507c0083734ca497b16cd12c25ec572f52d17a958bd49c5ea4a32ca097a918bd4846415e2f4ad98cd98bd29661366308a29844d4bd2865f45b2fd3017d15cbd2520082f2eca487b16cb92525b3602dca616c5843d8ae1eb5a2b1ae158d40ac2a25693f2b49d95a4dcad266561500f5ab07ad38a92521eb4b29c9487ad28a38b05194128ca007ad18a12521eb430f5a113c9303d4961ea4326da41345783d2b64a46a25d30129198948a24a14e0f4a58f71a8904c04816c1ee330f71648d26a3dc581ee288f65387b29a3d94c21e340f65147b27a4035a2092e104540806ac4023e1ec9e0f64d47c0783e0341ec0b07a50c718b438c521da2c0ed140714a43a3581c4af0e4530712a41e9331bd240ad16c6b4c03596c1acb00ad15c6747a33a3519c130ac908562b62b15718d280ac53c604b83013c158a58bb5a05d4802b14716ca60ae950592882b96415c9e0ac50c3d2622945a14dac0a45783d246280191392809c1443f68a1f9500fc2487e0ec470d82383c11c1607e0cc442a022050101a288457040264200490fc1087a1583d05c0082700a2d80515c026b601357009a7804d2c0268e19c540cd1c004d0c3128813b4f0bc9a04ed2c2d2b813b470aca6051150284701413409da18045682047e1023b0811b842d102125010233008ab03896c1d6d80e257008a70045280228c011420562d82c9b0158ae0113e0089d0044d80226402b450152281cdb00547e0626c0151d8151800546e04350019a200c4a00546601056008270040f80103e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1011 bds_26 (dagTraceF m_26 s_26 9 f_26) (cur_26 0) s_26 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 608 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_19 : treeBlockF 608 640 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_20 : treeBlockF 640 672 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_21 : treeBlockF 672 704 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_22 : treeBlockF 704 736 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_23 : treeBlockF 736 768 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_24 : treeBlockF 768 800 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_25 : treeBlockF 800 832 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_26 : treeBlockF 832 864 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_27 : treeBlockF 864 896 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_28 : treeBlockF 896 928 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_29 : treeBlockF 928 960 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_30 : treeBlockF 960 992 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nj_26_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_18 (fun _ h1 h2 => treeBlockF_at nb_26_19 h1 h2)
theorem nj_26_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_19 (fun _ h1 h2 => treeBlockF_at nb_26_20 h1 h2)
theorem nj_26_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_20 (fun _ h1 h2 => treeBlockF_at nb_26_21 h1 h2)
theorem nj_26_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_21 (fun _ h1 h2 => treeBlockF_at nb_26_22 h1 h2)
theorem nj_26_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_22 (fun _ h1 h2 => treeBlockF_at nb_26_23 h1 h2)
theorem nj_26_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_23 (fun _ h1 h2 => treeBlockF_at nb_26_24 h1 h2)
theorem nj_26_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_24 (fun _ h1 h2 => treeBlockF_at nb_26_25 h1 h2)
theorem nj_26_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_25 (fun _ h1 h2 => treeBlockF_at nb_26_26 h1 h2)
theorem nj_26_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_26 (fun _ h1 h2 => treeBlockF_at nb_26_27 h1 h2)
theorem nj_26_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_27 (fun _ h1 h2 => treeBlockF_at nb_26_28 h1 h2)
theorem nj_26_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_28 (fun _ h1 h2 => treeBlockF_at nb_26_29 h1 h2)
theorem nj_26_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_29 (fun _ h1 h2 => treeBlockF_at nb_26_30 h1 h2)
theorem nj_26_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := block_join nj_26_30 (fun _ h1 h2 => treeBlockF_at nb_26_31 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1011 (dagTraceF m_26 s_26 9 f_26) cur_26) i = true := nj_26_31
theorem lb_26 : LowerBin m_26 s_26 g_26 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff
def s_27 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_27 : Nat := 0x155f00005fff
def ep_27 : Nat := 0x4aa000000000000000000000004a000000a00000040a00000a0000001000000000000000155000005000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_21
  · exact lb_20
  · exact lb_22
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 7 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def g_28 : Nat := 0x1117155f131f5fff
def ep_28 : Nat := 0x2084aa00000044800004ce00006004a000c00a00006040a020e0a0011121000131000001114155010105000
theorem epk_28 : ep_28 = edgePack fullMask g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 10, g_26), (m_25, s_25, 8, g_25), (m_27, s_27, 8, g_27)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_26
  · exact lb_25
  · exact lb_27
theorem sub_28 : ∀ b ∈ bds_28, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 fullMask g_28 ep_28 0 bds_28 (dagTraceF fullMask rootStock 10 f_28) (cur_28 0) rootStock 10 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_28 ep_28 bds_28 0 (dagTraceF fullMask rootStock 10 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin fullMask rootStock g_28 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def wg : List Gate := [⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [13, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3974144000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241824 * 2 ^ 32 + 3974144000)) (12 - 1) := by
  rw [show canon fullMask (4008241824 * 2 ^ 32 + 3974144000) = g_28 by decide]
  exact lb_28

end PEqualNP.Outside.L_meta_87013

theorem PEqualNP.Outside.L_meta_87013 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3974144000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3974144000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87013.table2_from_lowerBin (4008241824 * 2 ^ 32 + 3974144000) 12 PEqualNP.Outside.L_meta_87013.root_lb PEqualNP.Outside.L_meta_87013.wg 17 rfl PEqualNP.Outside.L_meta_87013.wfits PEqualNP.Outside.L_meta_87013.weval

