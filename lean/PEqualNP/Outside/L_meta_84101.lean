import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84101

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

def m_0 : Nat := 0x222200002222
def s_0 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_0 : Nat := 0x200000222
def ep_0 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x222200002222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x22222222
def s_1 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_1 : Nat := 0x20222
def ep_1 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x22222222 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x2222222222222222
def s_2 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_2 : Nat := 0x2000200020222
def ep_2 : Nat := 0x22000000000000002200002000200020020000200020002020000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x2222222222222222 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_2 : ∀ b ∈ bds_2, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := fun _ => []
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xaaaa0000aaaa
def s_3 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_3 : Nat := 0x200000222
def ep_3 : Nat := 0x22000000000000000000000000200000020000000020000020000000002000002220000000000000000
theorem epk_3 : ep_3 = edgePack 0xaaaa0000aaaa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := fun _ => []
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0x333300003333
def s_4 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_4 : Nat := 0x111300001333
def ep_4 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_4 : ep_4 = edgePack 0x333300003333 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := fun _ => []
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xaaaaaaaa
def s_5 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_5 : Nat := 0x20222
def ep_5 : Nat := 0x2200000000000020020000000000002020000000000000202220000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaaaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0x33333333
def s_6 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_6 : Nat := 0x11131333
def ep_6 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_6 : ep_6 = edgePack 0x33333333 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xffff000000000000
def s_7 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_7 : Nat := 0x1557000000000000
def ep_7 : Nat := 0x42000000000000040200000000000010020000000000001554000000000000
theorem epk_7 : ep_7 = edgePack 0xffff000000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cc_7_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_7_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_7_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_7 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_7_2 (Nat.sub p 64)) (cc_7_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_7_0 p) (Nat.blt p 32)
def f_7 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 64 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_0 : treeBlockF 0 32 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_1 : treeBlockF 32 64 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
theorem nj_7_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_7_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_7_1 h1 h2)
theorem nc_7 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := nj_7_1
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaaaaaaaaaaaaaaaa
def s_8 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_8 : Nat := 0x2000200020222
def ep_8 : Nat := 0x22000000000000002200002000200020020000200020002020000020002000202220000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaaaaaaaaaaaaaa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_3, s_3, 5, g_3), (m_5, s_5, 5, g_5)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_5
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 5 f_8) (cur_8 0) s_8 5 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 5 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x3333333333333333
def s_9 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_9 : Nat := 0x1113111311131333
def ep_9 : Nat := 0x22000000000000002200002000200020020000200020002020000000000000000001110111011101000
theorem epk_9 : ep_9 = edgePack 0x3333333333333333 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_4, s_4, 5, g_4), (m_6, s_6, 5, g_6)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_4
  · exact lb_6
theorem sub_9 : ∀ b ∈ bds_9, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 5 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f0f0f0f0f0f0f0
def s_10 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_10 : Nat := 0x1050505050505070
def ep_10 : Nat := 0x4000002000004000000000200040000000000020000000000000000010000000000000201050505050505040
theorem epk_10 : ep_10 = edgePack 0xf0f0f0f0f0f0f0f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806403201900c026002f83781bc05d06d07680b405a02d01584ac05602909480a4052029013849c04e0270138094229840d0001 0x1e09803a1100701600d81c01624802c4900589200c23401726802a49004ca60091440112780204d003922006a3400424800609002c260050440090780100d0018a20029340042480060502192f04125207f4940fa9181e91d03c2360762bc0e45481b8a50359460672740c84d80309680112a06224c0c049413c9202705e04c0b40821580e82901904e02d09405811809c2100f83e01a0740320d80501900782e00c05a00e0780080ed1cb4fa226973fcd1e721a1cdaa4f99e4972f291e50921c85a3f8c44771328de13d19c1e14f825296ffe51df1ca1bc193f72f276dfe4ddac099b2c12f5ee256b5a49d51491a9904f51b0969e811d2ec21a3503f4090767a80dce001998c82f2a00564b409c7b4118b801f0df03611005c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8040201006b32590c86432190ba4aa412090481d0e06930980b2431c8e070381c0e05405 0x80131f8447c0f1e834780b1d81c6a051a928680a1ca38708d1b9386c0e19814620f180345e0b1701c524d14934524d15a4454511412444051113c42061324c4a9112128460a10014 9 511 3 7 10 1023 18 262143
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa028094e508ca21882027c5f07c1d2741d06c8de340d0304c02c4b0284a0280a0280a01cc0700000 0xbc4d2e92486052d924680514820b04d108142c042a83ca80b29134a2492f94eb850ad13ab24dab92aac49a684a84119983e500c9002e2a08a981ea007669248a05220148a9022140861025b5c94d424a5c9094239508c1421014 10 1023 4 15 10 1023 18 262143
def cc_10_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9041201007238188c0592c160b04a24120903a1c0e05428140a034180c02810048200200 0xb25138938fc1315830f89133134f64912024ac4d35128f20f0c020be533b844ea513a134e64923014e29138134de491b014b25136938d81315030d48d34944d04911814ac4d33128ca0f0b820c60b3082c 9 511 3 7 10 1023 18 262143
def cc_10_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045020890018004001e08f007803c01e00e046e0b701b80cc46603301788bc05e02b1054228010108004002000820400200004 0x502389f2713c102741c148109b48934532641614010974992c4a254184a02816021248d2449e4802c150211c132341e0182c0403916132281e0182c04039bc97b752d6b256d14a59893b252564246c7485848fafd1d5f236bd4657656ad8ab5914eaf285564faa0994492e0725b4c16a842b4e04e98085260fa3c194602e0f05b1807a240cb1012600229e0417ca64384485489088d20c922382481468da51200921b824 13 8191 6 63 10 1023 19 524287
def cc_10_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3f0f0e2e0e0e0e0c4c0c0c0a499987c7878785c515034302220202020040000 0x5512092040ac042f09626810ba6a172942e0a85b850b5471684e26820598382902162912c0964f04c280215c932b49448830ac0502c042a91a5492c950782a0429c1626810a56a1489428ca851050 8 255 3 7 10 1023 19 524287
def cc_10_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x98cc26130984c2613083401f2f878afd70b85c2e13898489b4a65028140a0501a0c05205 0xbe04371ae6db50da4b9b294360ae6b85c5e020ba04354a66a144d3279a44d2e0922e020a3029a08e33d1a67134cd068b60432c9e65134b4248b40827c0a589309b060b2043192662a44c42498609160086094cc02895a4915c104b014 9 511 3 7 10 1023 19 524287
def cc_10_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9444a025011848c0430e1810c07e23f01f80fc07e03c0de00f007413a01d00e807013801c00e006c12e21700b805422905402028 0x8714e851428393a831368192a811267f81d450157e84c7e04404034568240d8307502c7d0207c04c7b8440483c0281c7a240799407904078128778287613c758187403c7382c7a84a788467703e768327502e748227301e028127204c718440483c1181c0201002124b7a5eb5a52b424ab3a46b223ab1a36b115aaf156ad94eac942ab13eaa132a892ea712d4492501122a685ea405aa3856a1052a004e9f84d9704c9584a94846940458b8448a0428903e8783d7f03c7d83a7c8367b035728347103270826448257001e0101d 13 8191 6 63 10 1023 20 1048575
def cc_10_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x80200789e0781e070948501404110034cd034094240902409018c601804210040100220802008002 0x8f2791d062341e4642c938952311a401f47c328e05d1b08a300f0181205899160f22a1a0d81c81a71134d188924444c88088080d1141243534862490b05212924201482a6904052029a40124 10 1023 4 15 9 511 19 524287
def cc_10_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x842108421078de0781c2701c0701a2681a06818242100400c4300931505014050140230802000800 0x9e9349e1249d8149c9249c0149a9349a01498934981249f14e9d1429b93a9b1369992a991269781d45815050449683c960345a024170409003c950300584c8803c7b8340301c9324092940920409112890828 10 1023 4 15 10 1023 20 1048575
def cc_10_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xff7abb5b5d86530572a6d22591a85395a4c24ea45209048240da6130180c0601e8e04604 0xb0b50b0250af9503b85c918347882491034780249083477824aea38ae138900443603477024ad2449514476934170148f034760248e83475824ac24cab9288e0447503432824aaa348d9447d1340d8148d034740248c83473824a994ca913c8c04473034318149883c8082c9803c8002ca8244a7a349784c7f83c308241d848a604ca5844a503ca48342301c6c15ca304ca2844a203ca18345c0249b948a094467134050448883c7c03445824 9 511 3 7 10 1023 20 1048575
def cc_10_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62690b3859c0ce0650b281940c615e16f01780bc05a11950bc35a12b094848c64211f08d0a584281120868a2440c18408104002 0xc09306684cc003cbf82cbd834bc014bd034bb814bd83cbd02cbc03cbb82cbe94cbe13cbc844bb02448014ba120b984c6183cb902cf625af4256f2a4ef2242f0a3ef0232ef95eed15aec956ea152e994ee914de814ce694ae5946e5145de144dc942dc13eda93dd993cd813ad7136d5935ce934cd1327012e0612dcb85ec5852c104abf046ba83ab8836a882aa7029460260602146016708156c0449f03c8702c9e83c8682c9e03c8602c9d83c8582cb7244b6a34b61249d04c8503c5e0249c83c8482c9c03c8402cb5234b49249b84c8383c58024ad1306704ca083c8302c9a83c8282c9a03c8202cb3244b29249984c8183c54824aa9209904c6203c8982c939447a9341d814930347a02492834798249203479024 13 8191 6 63 10 1023 20 1048575
def cc_10_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82689826089220881f370d93641905c9705c152541504c8d62c892240901c8701c0520140000000 0x354a569946d1a7da24cb3e9767922a78320d04738a666d4408a78244b1ae226643ccc059940d3221263814c9869900931a0a6503cc9859910f320166383cc6859965332a9e64844c78698c0914e0a62024c282987093080a6203cc3859850f308166294cc4a79860d3061226414 10 1023 4 15 9 511 19 524287
def cc_10_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4ad0962509421478de0781a46812848120390e02ccb02c0741c0701c07010c40100220802008002 0xe013cdf818e494ae2946e113ee0932df12ede922a8019070110994cdd93cdd1341b92cbe038b903461824db94cdb1440813446814cc04eca842c483abf836be02ada026a901a46816d914cd8944081344b0140e130cf92cd7920d694cd61440893c0692cd4a40d4140d3840d2928d2028d093cd0018 10 1023 4 15 10 1023 20 1048575
def cc_10_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a09564190240902407d5c36118042100400c430093150501405014023080200080000000 0xef14cee944ee13ced9342392c6b85cec14ceb944eb13cea93451814c5048c00446683409144db93cd693447014cc84ecb042c503ae8836be82ab9826a981a4701609144e793ce71344f81417940e113ce61300994cdb13cd61340712ce4240e3940e3040e2128e1828 10 1023 4 15 10 1023 20 1048575
def cc_10_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25f02f816c4b40da02d01602a62d3029814c09e24f027813c09622a853869424612108d8c6422e112147083021410514088001 0x400931ff48812128310923fad11fc468f813400c1a3f0091f80787382c7e8a63f251011278fb83406c0c3e8131f30880e02c2b4123e2511f0268f792400c0a4b0d7a546a528b4a93da34988f64a46b2415e910a948052a3d28cfd93d7b89d4764da3926b149345509511e49a280bd1305a86c2b42814a0c09d0384a81823402109fe07cfd83d7d8171c40a9f504c0a0227c80f3dc075c9488d52340f0923904d1a9248e39346a09238c4d1a7248f5b507a92810e571c5268d31247a4283884d1a5248e1934690923ce8e1c22883f13468c923cc0e1cc488d12340bc92302111c0268d09246fc9a340491e3498df14467c9a0f2491e2050dea446bd1a038491740681e148 13 8191 6 63 10 1023 21 2097151
def cc_10_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441f6c76030180c0603012c9044a211088441e8aa5028140a034180a442200c80c0000 0x21f4810f1408742044ad72246a111a50888ae442542200a10e02486826432112180790b82c8581242a0720e04907928838144268e212271089348401c41a0920b0790502c824124100720326901a3480d1a40ad120428901134 9 511 3 7 10 1023 21 2097151
def cc_10_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1f47c1e1781d1741d0741a3681825c57054950541324c1304483e0c03008420044100400100000 0x4649123f4711f04c810184780f23a0791ba348d89243c092342490782480c104628d0e70491793c8b80c4588d22b2491c24e8d5214668ea3246d1812d24892c4e12a1c08d0683e8081945a0ba2a05afb81e05c0944e4d21f0490e824 10 1023 4 15 10 1023 21 2097151
def cc_10_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a24502281044410a000f047803c01e00d086803401610b0048424012007083801420a0040420010008002081000800400008000 0x13014c00c9e3e04b25f0312e84c00c1e4b80b1f00394fb5ea79ad52ed5a926a546b4ea29a5512d1a886854325aa052b4fa93a7a4852da3e7c91ecee4f5b02725f1359d898ce64a6712433785a9a82b4ca13a610852f03e7f81ecbc0ba5b0531d8228e410c520817103c320128e0a64b2112576892b2349549a4460d2534691f9449489a4260d232289219389402640a0c24e68926934244920220d092268aa92892c1e030082384992484491ca248c4d2452491001490da24844d24124908014 13 8191 6 63 10 1023 21 2097151
def cc_10_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x984521308763a1c2bd5c2e1709c4c1f0f06a341a0d068261209048240b04220100100000 0x2804713f93898c204fc0e2030413e3449ed1e4d013202041188209e5264f0910084691803030c124ea53008278330209d00c1548d272278ba02c05c084e00f227041373509b5284d85426b0a134a389a0a04ce4e26607101820991a24c69326207901020 9 511 3 7 10 1023 21 2097151
def cc_10_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8844221108844220e670365b0d14fa6130984c1f0f071268cc6030110804020100100000 0x29d6b94e350a6d2e534572992a14c05c8dc1046c082964994aa44a111a5284a2932491a8309b4125228d29027147934a381a4680828046946128a2c924660c2690493e230990184640828747913820a15a8508942832a141050 9 511 3 7 10 1023 21 2097151
def cc_10_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2051027073809814c026013009414a024050087a1bd01e80e447203901c80e406c1b601b00d026803401904c8054429040d0001 0x15f2346a09257a091a52495d824ae11a56e092b546880124afd2757890aba4755ca36ad896b3c496b405b2e02508c102ec070680215884cac0220380b1ef03956a40ab0a0556102a925154028a949e042062ae09555046a9c1f54c0caa405cf78225d80f546049f02698c35ec51a9622d2b1068d86a3dc311ae1656b072ad8214ec08a15fe4fafc27b2d9357b8992ea4b8672457d85ebd82d5ea15af00a57704ebb426db8132d90956b846b5822d92112c60856283696c1ad860bac005b5982c3ec1556409aaf04b5102406811542079ee03b1c020 13 8191 6 63 10 1023 21 2097151
def cc_10_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02e29a26098224881f36d1b06c1b06c183601805896058160508c8300c0210711c0431004001000 0xb7d1a5bc492ec49d74242b951d5c88dae125b70125b7416cba095f308940034b6c165b4092080816703cb60183e8132c1059580247c40e5a8902d328169040b409459e0a2cc27965818b54255a211ace07d66832b28173e20897903c348127d0265900b2c70490801c7c01056c8f2c446808134b08265821125c06856824 10 1023 4 15 10 1023 21 2097151
def cc_10_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x853e9aac96432190c852a6530984c260ea702d8f070381c0e04620100482010080080000 0x5be0f2b50596f03c400165fcd12fd4696e84c8e81a5680b2150917d04cbe4225f00b2f70491001ca6d2e5e8132f308942034bc8165e2092e549177a44a451a3e61125d0696102cac4125d68d2ea24974824b9c925cc092e346971024 9 511 3 7 10 1023 21 2097151
def cc_10_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf42fa03d01e80ec24ea25872428e14509f8cf427613615908c025c129152888834011e08e04586281120868a3401220708284005 0x64c93325251910349881263e0531d4614714cc709e6360637f6b5bdb56de1a76eed0b764bdb8a5adc12b6d694b6a49db4a4dd9d266c892b6248db0a45d5d226a890aa147cfda3dd389ce984c4c225ba492ad2094e8c4a34324da0925cd892334487330bd93852c782563411aff0757e0399781b3f60c65e04d628255580d12605a9b0897603cafc165d60f2be0597503c6a0165d20f2bd0398bb44c591a62a4d2e809943834af0165ce0f1a50597303caec0e6268d3122697284c9ec1a5740b3032614884cbbc1e5720b2e30795c02cb881e56e0730f68987134b84264e40d2b605835120b80260200f2c40596a944ab89242a052d406956814b4c1a558052d206955814c29a8612943082a12485cb441a554052d006954814b3c1a5500530647182938b382247c0d2a702981b44b60a254c4920802966034a940a5960d02102980a4cc00945941123c04952014 13 8191 6 63 10 1023 21 2097151
def cc_10_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0293a42729c2709c252761d0741a35cd43501404892048102401003888618842100400882008002 0xcfd202185033e08084928cf0146724f338031a014acf4a36764fb3a2659b92e408915fa065fc0234c144cd49e6680633006996824ca80a65e0d32c04994814cc09e65e0632d27996018ca89e6520633249998928cb8226560d27004994014c90126420532304990014c909e6460632127990018 10 1023 4 15 10 1023 21 2097151
def cc_10_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360ccf30cc312c4298a4290952328c212841f2695a059160581243ccf01e0701c0340c00300000 0x35f481af140d74206b64a35a051b024ad71236b28fb58465a9929d3490dfc0a5fd0430024c84d1e6ac4a355249a913cd400c6a48d339249a8234ce0926a6d1337469a894c92c9a69e0634d689a12340249a12a0934b499a5244310924be091570504a0242580a66813b310859283ac6c1b6000aa5f04cab81ad1c0b68a533442881213c7f0960128c337251a1120 10 1023 4 15 10 1023 21 2097151
def cc_10_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4bb2e4b36c4af2a96649465094250942057c5f07c1f07c1a55cd344c0b82c0b01d07010c0400000 0x6be8d33f249af234430926ba8d33e249bf3509652e6b88d37d2a19e924df0286b68d109249ad234cf0926b291250469bd138cec926f20e36368905a34ce89a63a11218491baa4cdd1224468f373251b9124a602e6de9336e489b6928db0924da093260918e044a381a3fe9134b251a29249801266a13b320859303ada01b6020aa6004cac01a25c0b3fe91366251b29249a41241690359479b1a30801263fa8f34a251a2124 10 1023 4 15 10 1023 21 2097151
def cc_10_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21ca1e5012809404a0250128088340120010007823b05d80ec07213415a00cc16603301884b055802811400a0050024101c2003 0xe84903a0140e7c103a7350e98973a5250e90573a3150e881439e034e701339b03ce680d39902ce600939701c84c8e2912340dc4e0ce134e50d1393244e1051003044e3c0d2cc13ce3c0620024ce444a390124e3811208028e240d11a03ce240b01314ce2c4f38a134e201102e01882c0f2800340bc0b0b4024e1051383134e0849003014f4917bce452f2cd37c9345f18937c4245f0857bbe152e485378114aef051bba145eac5130213a9844d95912a26049baa05eea016b9d056e5814b9504ee481378d03eb180eb8c0368040cb8702e4500ab8602609c08b8501ee04077603448608d340134 13 8191 6 63 11 2047 22 4194303
def cc_10_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2783a3d0e0f0381c0c9e42e570a9542a132984c2243e180c04220100442001000000000 0x3c1289e0134efc92744053bd099dd84cee11a76e4d3a1069da934b301a7668d11a069d8928ec01475c8d3ad269dcb4eed9a17688f66446bd913d26c9af5212b9e08dd783eeb01ef1c0ba04045c401e0a809752513a0069cf834 9 511 4 15 10 1023 21 2097151
def cc_10_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045022810448204101e88f407a03910c426002c11600b0058024212009003841c00a105002800c206001080800010000000000 0x3df3507bc4a0f74541ee02800324c708478f684a1ec81400304c7ae078f580b1c200e40845e80e8b5001159fda293f935a7e86acf54d39c29a6bf124d6c8492a24915f8120bed2397d6462fa0534e68a48c81457ce282f904e5f1098be005a7b60acf60139ca826bd803e7aa072ef00c9dd018bab03063405c8f4088bf00f06b012772298f4c111e89a23d024479e288e9c111e69223cc1444c6268800111320a23031387940988140c1e41a23c714413424804c1104d8a215a12878a0980ac081dc9a63c3044 13 8191 6 63 11 2047 23 8388607
def cc_10_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0d82b3279044a211088441e8f074b1580c0602914084401e4aa502814068300a0400400 0x1dc030edc187f0d13ff471ff234ff49c7f84d3b6081ef834fe9a67520c3f86a1fba50fd8a87ea143b5060f9b44fcc9c7e44d3b4081470347cd267de4a23f061f70289f1a27d89331d07902020ecc10014d13ea471f4a34ec82019a0d00a299f313c1b4107ca060b1489f194c60416054043e1099d4830 9 511 3 7 10 1023 21 2097151
def cc_10_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0050028013829c04c0a2110438204101e88f407a03d01e80e837403809c00c085e087a03021800c006003001800c0060000c000 0x83a4690700d20d11a13113484869d084d0a0f91ec1e23583627a7044d60c81ebd603506c04060c0703780841603c82a0680bc0b1c100e4122408222810401020709403402882609503c11a0681f38203263e05c904088c180f40c0127082891a517a32a2946234d8c268b1789362e922c5c15a8b02ad15453a290a6bd5145702284c784f92009918212e0dc24514417a2602d44b05688c0a5114119ea822c4303e88407b0d40f16c81d43403686606b0a80d10381942802e84a05b0600b09581541702682804b02c0901681140a01e70203aee40c2031ae40525c8084a100c572010a840105c 13 8191 6 63 11 2047 23 8388607
def cc_10_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8ee0b82c2b02a2a82a0a0a0874d94641906419058d6050940320c024c9024054140501402308002 0x1afa348804d21f83487a4d21e0346a48d21d0345be8d21b934882d3a1f3428768f5ac2358724f61c13586c0f5eb8354200c19102c4840810583c84c0b20a82470607218a408605021784041e4a21682886412a170468580f9c18326440ba1582230c0783801283693214a44024511eb04484e0f21303416809211a343904d2110343804d210034 10 1023 4 15 10 1023 22 4194303
def cc_10_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6eb32782b958a6d22893b5b4ca52a6530984c260ea69341a0d068228e47023020000000 0x8c0d122f9447c61121c83c8360b0389200241321c03c8520b219134826491cb814862092090148600920881485e092080148b6d422d2508b2541e185c85c0920781441e0920701485a0901a0148ae8e22b13877a0d21602481a0516f83c8340b09883c86e0b22a3448a6911dd84486c0f20c82c72e1222803c89e0d22702c89a091d101c80cd71fc0448940f2248348900b2238247080c21db4c888d10ffa447ae1114003484e0b20b024 9 511 3 7 10 1023 22 4194303
def cc_10_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xce16703285940ba45d02e81683ae1d40ea01500a415202901402a0050027052064141d0cd846422e111187843421028410104002 0x48012c8fe0304d44f23e80c48424a90248d1f88f89b11947c1298f624314c0a5c9810c012448f22511e00a23a01a4710248dc0291cc0d23801246d0148e82511cc0a2388944700288dc2511b40a23b11c4751388e4088f840d23781246c0149748b52d915a5a9af4b035a95e6ad2a8d4a051a739234d94e4932989054691eca523a9484732888e25091b49f23592e468d508c6490a4c9014119827b2344ea4609cc8a13890e26d2144d63d09a1b91318ee0bd1ac14a2a8254520497b008ce48105ec01b445035608054994098ad80d09c01680c0891040f21201635f03c8460587200f22001643f02c8440391a0d12339224661447f40890f80f2108161c003c87a0590f00b21000e4642448c6288fb01121d81e41f02c4862607fc1322201e41e02c6a40790740b21d01641c01c 13 8191 6 63 11 2047 23 8388607
def cc_10_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4350d4323c8320c0a8898a4290222755d0651906415448d202a0a028064180330c0300c00300000 0x175a4093a5024e0409344a24c82893c92a4da469308f97223292c4a6489218a80a5ca0215c64f24a0185c68d2401349288d23f93492cd123f24478a5124a93c92606248b4490c9100594413c09247a3891c8d0671347b20d0ae02813a0904f8148f013a3a8428ac0e9ec83660a0a9330262b806a4581606e931c9a3c9124a244124016d023f13890c4c09ea4090650241040 10 1023 4 15 10 1023 22 4194303
def cc_10_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006803208fa6761b909b84d425e32e05700b805c02e0148aa015002801400a00462a108f846852c212107863c00e40310180003 0x97e1125f03497a090018149d65765e15a9de55a769558d6539df14264e4f9221323164b8391229d817a7585d9d413a7484d9d01322304a9ce11a730459c2111cb0429c00fa6e83d9b80f17803a9b60da6c0359a60d10a0329a40ba6682d9980b0a102a99609a630259820901d02298007a5e01d738d124f24490851175a349064d24ea3427a4d24e2349044d1e9b5c9729424da349705424093496e141ce34874ed325a2389668d2591389624d20085c95c8e256a349584e2559347be0d24d23426a4d24ca348fa4d24c3447949123e1449524a254028940d10fa2448f6511340345228d2479389124d1ed03460c0e1338344d20923c84e8ec10a2b83a7b40d98302a946098ae81a14005909a4c7288f247128910490fa3409308e250230 13 8191 6 63 10 1023 22 4194303
def cc_10_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82d5b42a3a82a091a4090213841986419064190641455011344110441102d8b02c0832000800000 0x9be1326f0445080d26782c990091100306560b1230209b41326c8444300f26702c98e0925f01c9ae9010f1409ac1025f04a9aa11a3783e7800c99582e9a8088c781e0e804a6884c9a01126783c99c0d05c02408c080c601c0e60426504c9921126403c98e0d01e02c97a07262a409885002184097a12a618468d80f9df8326500b92282231807a61012 10 1023 4 15 10 1023 22 4194303
def cc_10_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0611af07780ac45602b01580a4251055cca034a1a20d1006c73601a04d006413201414a004431630b005802031000020000000 0x1404d72801a84ff25c9fc4a03605727b82e15f02814404828c0527b8274f10428b2074f700d98401526b0262be0353ec058019ae4f92509f02a13dc1400182e4f545e9808bb468d7a8c9aed1835c9606b3000d568b9a9516351a286a144497a8812ed0f25c6e24b2a5c9568612950b251a124a141057a818aed0215c3b42b23585567e8a94fc1519f42a13d817a7602ecf604e9ea0933bc10a76820c5803a7b606cc1c0a93501315e01a14202ce840d26b8124c50149ca0688780926200a4e40349ac04810c052799a84f22509e22a13c01727181a4d50249860293b81700182a3f80449be0793680d2688164ca0247440811c80f1e081839c04c9bc0793640d2680164c902497e038e84902728a04e404097e09538c11a3901f4e203265c05c91c088c900f075012 13 8191 6 63 11 2047 23 8388607
def cc_10_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xa25a2096663a5855805804c64634603683603602c52c02c02c02c02061a31a00a80a00a00a00a0005000000000000000 0xa4453290944a404f28f934076061ce04c7f01110c03c5080d01e02c1700929895ea605767a95597854a2e14a7c05198593a4de4d8b112a14c49a978569ea1569504e89812a9484675010a9203e5ec0ea9183644c0ca8f02e2900aa8e82609808a8e01e978075d3b5ca2697287250a105728095080cd728925ca1a9428395ca005427c85c8b6121ef0447be0d27c84e9e610a2d83aa2a0d98502a4dc098b081a14a05911b5ca2697289250a0c5727f950a1cd7286b505369728295c9fc5427c05c6120e1360344da0927c04e9e410a2d03a7ba0d98482aa14098b001a14805823b5ca1097283a50a0c57282950 12 4095 5 31 10 1023 22 4194303
def cc_10_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b03606c0d8189710620c41883105854b488500946280500a014014a280500a01402800280000000000000 0x29e9ae53c350a762b94e85414c02e53735ca6c6a14d49729a1280d705ca388bd3ad176041a6d44349a7e68b2a8d054f926d3e249a7248adac9046f0a6d38149a6628a7505069882d5300599ec0ad3ac1467b02352f0458ee07cf080c99981724802232e03c1d804a780224ee05480c6b8e9cd414d92e2232501b02b811c5429711c52d234a582714ac4d1cb81c52824ca4e4894984a292892215028 11 2047 5 31 11 2047 23 8388607
def cc_10_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804306103080820be0df00f807423a01d00d846c03601908c806403201708b025802b055809854c005842801400a00500280005 0xab68d2ada34ab68d2aeb44ab8912ad234ab0932aba440460a061824aaad12a72340064d2aa034aa4532a89440360604b014a9e912a7234006492a6824a940f08002ca94492a5a34a92132a40440120f00e02cb56d7ad3b52b48d2ad1346b4097ace252b3092acaa46aa68f6a623ab268dac8a35b028d2c015eafc56ab9956ad854ab214eabe52aaf146ab250aab13eaa64f6a812ea984b5a603d4e20d4f002d150094cd01da8e066a3015028046a1a5ca84942a095ca805420085c 13 8191 6 63 10 1023 22 4194303
def cc_10_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf1f0e9e8e8e8e8d3d0d0c9979090909090906660606052504948252020202004 0x2bfa34af2492bca40af0502ba840aea492beb5caf8d42bda50af4542bb924aec172ba050ae4532b8944ae04f2b792cadc062b6814ad24a2b3828ace492b5a38ad44e2b4124acc0e2b2834ac64f2b112cac2062b0014 8 255 3 7 10 1023 22 4194303
def cc_10_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0280912409024081200801c4701b16c1a1681a0681735c152505405012248120409003880e00000 0xb3e912cf234af4492ce824b36d12cd234ad4492cc824b14912cba38b2c532ae130b284f2c913cb1e8d2bc124b1c092b4924b18092ad920b124f2c4018b0c8d2c2824b068d080124b2093ac6a42b168eac5236afe52abb946ad04faad132b0e4bac212db040b455025a960640c011 10 1023 4 15 10 1023 22 4194303
def cc_10_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x90048022090c18604301f88fc07e03b11d80ec06e23701b02c4562010848003821c00e007002841400a003081800420200004000 0xb808e2df940b7c4e2de838ab6482ddb44b74932dc93cab4482db94c0064f2a712cb6c062da14c0064f2a712cb66062c1920b62d32d83440208d062134b04482f6b5ebd8d6af2b56bc0d4aedb4ebb0d2aebb46bacd0aea25ab9e95ae5a4eb9090ad923eaa08f6e315ab8255ade14eb7050ada93eaac4f6da92eb644a6c9922b22486c0920b5e0f47d83917c0d6d70316180a5250212c60643c011b20932d6144b54d12d4a34af64d2d4034b2e912d3234ad64d2d2834b14912cda38b46532ae930b20932d0944 13 8191 6 63 10 1023 22 4194303
def cc_10_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8844220f4783a58aab542a134984c261307c3c1e0f05c289406830110804020100100000 0xbbe8d2ef134bba0e2ee034b18082e7234b164c2e0124bb40a2ec824b948c2dd930b14482eaa3cafe482e9b50ba4942e8950ba0142e7238b74502e6938b980e2ad920b94d12e4a3cb7e532ad120b8e4f2bf920b8ad42e2250b86542e1050 9 511 3 7 10 1023 22 4194303
def cc_10_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xac14e22701380942470e3811c08e0440e2010828404202004e082140f047803c01e00f007803c01e00918480201100070400e000 0xbfe8d073824c0c93b01a42c028eb00236bfc4b6d992569e0b474825bf8132fd844a9a0b00d81c048480b28280f6082fba40bec50194840be84a190028be24f010818bf052afa946be64faf9132be04baa69222ca065a3811caed7b29b52ca0d2b27b46c9c96b25256c8e93b22a42c848fb1fa3db648d6a6232c7c57b1c95ac7055b19952c6253b1814dc465331014ac3c51b0e945c2051306942c184dad9135c164baa612d69c0f5398352c80a43d0213600770401ac0e066fe818bf405afc815bde0500d011b20482f5b5cbd4d42f4a5cbd0572f385cbcc142c7920b1c082f224cbc6912e9234b1a4c2e2124bc40a2f0824 13 8191 6 63 10 1023 22 4194303
def cc_10_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x94e14842108421078de0781c2701c0701a24a120480e4344c1300c02105314050140230800200000 0xac45030a93cc3e4c2a914ca9e4b304818bf60530da40c345030c840c2e4a30b028c264f309018c3852b0c146c2a4fb0a132c224baa79222cc0643e011aa4532b512cc1e06307014a9c482a7234c1453304944b664d04b01469e4f13a1340100d302a34c0849079824c0449078024 10 1023 4 15 10 1023 22 4194303
def cc_10_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x9465094250942057c5f07c1f07c1a5681734d1304c1304c10340100388e0380e0308481004001000 0xade5231e94cc78512bd12cc760631d014bd29731b94cc6c512e9134c6a0631a014c5092319244bbe8d2a8944b684d305018bf805317234c5a49316024c5449314824c4c8d312824c5e93b15a42c508eb13a36c484b6da1256a20b53a825aa2512e7134c4406310814 10 1023 4 15 10 1023 22 4194303
def cc_10_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07c0fe01e82f4072225511c38a1430a084ec6721370990ab84561a9093849423e31d08d845852c012108043821228708284005 0x32fa403205032f04030e4a32e028cc092b2ea46cb68fb2d23261c4a4da121c800a6aa021d5ed6b55b56d50d3b53b42d4c97b50a5ad4095b4da52d3493b4ca4dd2e9334a24ad2491b48a45d0e91342242c168faa9a3dd0457b3d152ce852b38946c844eb1f939b6a4daa9931b6a49b0612561a0e5260311840b73702acda0a732828cc409b30825cb2090710213c207455815bd25131793cc0c0631713cc0a0631693cc080631603c1e60b32b344caa8d31594cbaa4d32a034c060631513cc040631483c1e00b329234c50532e4934ca20d300818c8c8c2ef94cc644f300018c38912b7924bf00930d934bee0530d134bec0530c93465205326b50c98942d095cc304d325850bea0530b934be80530b13464005324a38c2a512cb134c900e2f9814c8cd130fa44ac4492f9024c264d2f8814c244d010814c8893308944b2849321828be00531313cbfe0631283c1ce0b320b44c48532c9134c800d2ff018 13 8191 6 63 10 1023 22 4194303
def cc_10_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0322c8302a9a82a0262982427d5f07c1b46c1b05d1435014050113440f23c0781c0700d00300000 0xcfc4f335018cf84f155818d029333f944cfa4d2e3924cd20a33d814cf04933b014cf04f334018cec4f154018cf29333b934b7249333828cea05339a30bbc5333913cccc0633824ccde912db124186090f112c15849056824cd64d335124556053341245500533614ecd250b3393accc4db2192ab6c498f101d5460573214ccc6512aa13c0464b008a3061c0e126830 10 1023 4 15 10 1023 22 4194303
def cc_10_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0380e0335c0ec4b0248902408120074d94641906419058d6058142500c8300c02108014c2308002 0xd3e9334f244b884934e828d380933c948ce4512ef134aae912db924ce00a332024d0653b40942cf24eb4c136c884aadb9263c607457015aae912e0124d2c0a34a824ac690344a3cd268c2ac24caaa8f337828cc609347a40d1c50346840d164a345028d2092b46246d128fb44232c824a6aa92161e0a527021ab0932b5a3cd0c0a342824bd05134193ccd806340134cfc4933e014d004f335818 10 1023 4 15 10 1023 22 4194303
def cc_10_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205416a01404a0050028013049414a02483240882c4011c28033c11c08d04506241100858a1c40c086003001800c00114002000 0x55824cd822895884a35f8146be024ac62797384d01700c09f014d74489ae48d0018926b8024262079ad40b35a89a6b6244016099ad00f35981a02f02cdfa8bdbe514b7b1a6ef4345de44bdbb894b61126eb724add848dba89176d92264523ab7046db6857b6c0ad6cd156d8c2a5b1453b610a6ebd13ec1a275af04daac8996bb12ed6e25b240135f10229e402d15e04a6e40775900ceb101504e023a40d12b811a660034d1e46997c0934711a65e024d1a468640093571a85ac25cd18469ab45435602865d024d164699700934511a187024d1248968c8d35509c6a9038cb6049a4cd12b191a673144cb40695c0923529266a4244af6479a8c0a3510125e815c 13 8191 6 63 11 2047 23 8388607
def cc_10_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8ae0b09ee781e0745d0741c1701c07019364190605174411044110441102d8741c0700d01204001 0xdc08d36f834dba8d098934dd2d3b73342dc88f6dda35db252b68946dc24fb6f13dd824baae122db80f458835d6c06415811db291369134da690369140d9e10367934daed436b25cdaa9436a150da24d36805cd9c1436614cd964f365134d924b364018d8e052b5a38bbe8d01b03819a0d362344d7491001944d861130993cd8006360134 10 1023 4 15 10 1023 22 4194303
def cc_10_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8bcb8b89c987c786a6868684c484140393838382320121010020000 0x374a4cdfc5137e344df69136b944df41137c244b748d2ac144dee112dda44c8c8e37a94caba4c374b4cde651378a44de08d36a124dde0937694cdd653374234da64d373834c264d372834dc64a371028 8 255 3 7 10 1023 22 4194303
def cc_10_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023811c08624302102f457a03d01e80e447203511a80cc26603301980cc05e22f01780ac45602b013889c04c0a115080021 0x1c78d438e92871c150e360a1b940c2a89a26e4140bbc269c640e38c01a55124cb2e261c544a38a0145ca344e244999cc4f2ae09071014cdb2261c38d438692870c150e160a000c9335d11e709128e1005000c5338309e6ba12ce0a031b74480091a2703248e044883385136e09872e45ee5a8b5c9915b90a2971f35ae346adc10d3b5d9a6f1724dd2849375c9178b120f13239e22463c3c56b850ab70714ed8a29bc1c4fb8209ceec132dd4263b6c4c338897595122e0209a4ac12464022f000418ba072f100c4b380c87d011 13 8191 6 63 11 2047 23 8388607
def cc_10_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802b053889c04e025091c38e047023811038804209d104a8220910088044022011008804401630b00502280120821c100002 0xe7a4684680d3a21a7741342e7e47bcf88d79e09ef0513592607a47c0d79d01e739034d700580b80701b890169028100041cd49039a0a046d040e642500d00a39b0a5733146e6227dae04cb3a8975991222d203322c047c122f77e452ef669bde8d17bc92d775256ee449ddbc93782122eb7242ce847d6608cbb70af76915aed02add8c54bb10a3704145ec027dd7c4f7aa89e62013aea826dd4c4d7a509a55f132e9225dadc4b649026be40452d00521fc084e680ef4601ae8a033cec0639c00b737015e600280b40477489872c35ce564b9ca8943948ae72805ce4e0a1ba04c37381871e344e4a471c908d3730a070e134e46071c880d3901a66d9130 13 8191 6 63 11 2047 23 8388607
def cc_10_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300c02d3b42d0acab0a4a1878da4681a0681a05cd7054950360c1300c021053140501402308002 0xd1e8d3ae934eb80d3ad134eb20d313234eae0d3af34eeb6d0bac23dd108d7ab13de0c4d64a83d7cc0d6b5130cee4b2cd120ac64f35c92ce8e0639c814ea2903a8140e9e102b4928e9a0a3a914ae9c51ba613ed724cb3b92ee96488b50191020475d244e0a513a413ce8e4d04f814926531f2944014113a1a34e844d093034e804d08f034 10 1023 4 15 10 1023 22 4194303
def cc_10_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x85a027c9cd6b1936097258936489123b4da328a52649826098260751a4681a0681a0450e43808c04 0xf02d13c0244e40513ad93cefe113a0818eb44b3a001823c0f3ac82cefa91389144eb04f3be044e7e062cda30aae533b093ce7c063a9234d924939b024ea24939a814ea04939a014e9e49236814ef0d43bba50de6573a7124eec14399814ad249399014e9a4901a014ee88e376934e98493b9838e620531313ce7a0608d03ceae0b3b8b44dd6513ab13cee01139e018d92523b693ced84d36a12ced6063b5014e58d738f144ece4f3b3134eca063b2014d744c3ac34cec2d12aba44e0c512e7134e900639d014 10 1023 3 7 10 1023 22 4194303
def cc_10_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xc216102f857c0ba1571ab815c0a62500e801400a004d0e2911408a04111f06f807c03e01d86ec072139018902680c18408104002 0x1e7c4a3c981479d128f24051e6c4a2080147a0238f3c289c404d3ce092791038f34029e608e3cb91a70813419a0687984b0598920b4024f26269e484920800a79414ef22285dcc4eb8409b64812ab7a24c7980760600aec324c06c479e3c4a3c70920133408be090f1c100ca12078a140f120805ec4f3c380c78b34af1068d17c8e4e8918f86139f0a263dc00e761818fc645af848adf04d7bde1ad7bb356f6c6a5d24d3b611a6fb3249f6448376c8f7d891d7b0239f5c471eb48dbd591afa3234d08463e8457bcc8a977214aede293c1c51b610a0f07136ec426b91c4aade09345e04978c0823300f7cb01d795039f20071e340dbc601af840342280627940745900af2c144ebc279d100634789e743018eba259d080609301e75c02c 13 8191 6 63 11 2047 23 8388607
def cc_10_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x821041e2bb1760ec1d83b06cad09912d552895111a20350590b01332604c098103200400710680c00cc01800 0x36bb4cf808e3dfa34f7c0e3de834e52573dd238f728d387134f700e3db834f4c8d3c3834f4a8d0bd834f48d137aa44f6a4a3c3044f680a3d6344aa4912df934f0a112efa34e124d3cc038f1e0d324938b7c4d2e0124f4453bd0142ee84eb84936c924abd79263ce0745a815ad69336223cf2e0a3c7024aa4d03d2238f588c317240f52503d4040f4c4a3d2828f5492bd3a46f488fb13a32ee24a7621218c00a5e4021e52913d1128f280a3cf934f3a493cd814 11 2047 4 15 10 1023 22 4194303
def cc_10_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6453029814c09e24f027813c09e04a165012809404a02501280883410e0810408203e0db104261a18b084841c20230004000000 0x3ed94afc051bce13ede04cb3e92efbe488b6819108047ee144fb64d001924f98053ec94cfb0513eb93cfac4d051814fa4133e8844fa00f3e7834f980b01d81c08e480b6028106083e5a40f9450021840f9852be4946f344fb77932cf64bace9222d80667d811fec977ed25aff495bfc255f3293b77242cf48face232fee57bfb15dfea53bfa14dfe6533b194afe451bf8945fd851363142fd64fbf413dfce4f31993afcc4dbf1935fbc4d2b6132fba4bbed12d2d60a4410213a8077ea81afa8067e9818f9c05be6815f900501d011d98d13d5244f1611317234f140d3d4a34f120d3d42343280d37f35cf8a943d3a34f88543e1850f100d366348 13 8191 6 63 10 1023 22 4194303
def cc_10_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4f63d8333b1ec0ac6b0a86a09565088dc6701c064d904611044110314c024c90240360c03000c00 0xda64d3f1124f96053f8134af0493e5014fde4d3f0924086053ff350ffa943fe15cfdc4d3f0124ff6143e4814ff257001954e3c513f513cfca4d3ec818fa40536a140f3c4f378930d98533f493cfc84d3ee12cfb0063e8814da6903f8140fde103ee14afdc51bcf13efda4cb3f92eb3e488b701910a047f514cfd2512e9134fae063e8014af44c33e92cb3c483f294cfc8512b813cfb64b3eb018f9e053f1240af0503f0840 10 1023 4 15 10 1023 22 4194303
def cc_10_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xae45702b81485a405202901480983490e4810488204101e88f017803c01e00f006e2b701b80dc06e03701b80c465c1ae01310026 0x81214e7fe14277813a81f13664d12a5c51261eb01d0ba01557b35c81d25c81c25080c05c80505081835c8173505e925c81115c80b05c80405064c1385c31345c412481114e7fd14277713a70c13664c12a8141261ea01d0b901500335c81225081115080105000315c04645c80e25c80d25080c15c80b15080735c80635080525c80425080115c0d705c1e912c0b71240b802480114e7fb14277613a70b13664b12a5c21261e901d4c201580f45e7dd45d82435e82335d82235c7bc35972635582135282035181e35081b25e81a25d81925c6a12595e525581625281525181325081015e7f715d81014e80f1497fa1427f814177513a70a13664a12a5c112680a05e80905d80805c1480590d60558030528020518000501e801d0b6015 13 8191 6 63 11 2047 24 16777215
def cc_10_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80be58ba8818617a67a07a07a07a07057007007007007006656605a65a05a05a05a05055001da125120120066003000 0x84134c84034083f24c83e2400d814c82c45e7f645d72e34d84e3498493457b63415ed24d84824984324569b24183b15a83a1598101567f61518101468391457a113e6f213268212e5a01220de04d84204983d04514204116f0190860117fc1447f915472c35c6d73505e925c57b2500d705c0460508382388372346c913883603883503483224c83124456f12883002882f0246cc14c71e14457013c5d213403b0180a301482b04c82a04482903c82803403c02c83b25e83a25d80f2557da25277924a70f24664e23a5c623683915680f15583414e76914a8331466d814282e13e63913a82d13657e13282c12e7da12d1ec02d0bb0251da01d82701982601504c0116d735c81d25c81825080e05c80705072c35c81c25c81725081215c80d05c80605077814870d14470e134 12 4095 5 31 11 2047 24 16777215
def cc_10_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0fc0ec4e42e40e01e00cc5cc0c42c40c01c00ac5ac02a1280280280280280145140140140140140005000000000000 0x85f34400323485e13485d03462613c85a01885a23485b34455214c56313c8590188580142df03c85402c8542348553441f404c20b03c85302c85202489745e89345289135e88d35286134d85c34a88b34688934587a34487925e87725a86c25686525286424e86124d86023e85c23d7b214d7111456a713d5c813568412d8571298561255591214a604d3eb04537703d27a03535402d85102985002520102184d25c84c25072915c84b05c84a05084735c8463505e815c84505c844050 12 4095 6 63 11 2047 24 16777215
def cc_10_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42f2bc2d27f9f07c1e1781e0781b36c1b0685a06819149d204812048120480c6210802004401000 0x31323487e0685be8d21f09a44434e8856850f092a1cd2344123e87f47b0fa4f57289ac2d92955d2430f60f49f01ac2a8292050430f0d121d12043894086e0810e28d21b91a43b3508754a10e68d21c8ae43815086f0b90da1421ad2643523c8692510d049219c1443302456a270bbc4d08401c14703485f68800691218ca2431044562250b8049082014134824 10 1023 4 15 10 1023 23 8388607
def cc_10_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f00ec1d85d805615404c24c04c04c03c43c03423403403402442402012001c11c01c01c0103100100082080080002 0x87c1201ff34429124487b23089d14889c1448c345e8c245a8bb4568b64528b435a8af3568a234e86034d8ad25a8a82568a524e86424d8a523e8a223988b23288923187a23089f14d6201495d714589e14177a1396f413164f1295a212189b04d2d904928904589a0414610393c903131002924f02188834c89824489634487624489514489404488834c89224489034487523488f13488e03488c24c88a24c874234887134886034884128883028881134880034 12 4095 6 63 11 2047 24 16777215
def cc_10_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4522911e8c44621096bb4184c06030180a450249209048240e87038150a0501a0c05205 0x460b5c8c04b917e5722f8a845e85c8bc0a110e4c221898459b448854811588d22e89c45c9348b807116e0d22d5a643c2308b36a11649422c4a84580508ae4990f08c22b1a8455a508aa2a115214000d2642fa3c8a725114c0a000d2642fa3c8a42511460a21f8902abb445df4890fa8c228424450044 9 511 3 7 10 1023 23 8388607
def cc_10_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61db02c85448a2051026892839404a025011c38e04509e90f407a03911b06d806c03601986cc062129200d00010000000000000 0x8e024079d1408df0405691288dd0288e124a8de2468dc23e85e2326521297af1213130292530218a32448da1288d91242690244a814c3ee1441f30448d52348d41342d40348d21342cc0348d634e8d33428d123d8a32357b413d7141354a803d2cd03585d13c20812c8cf0188ce0142132303120382520308ca2404711408c904020f1288c70288cb24a8c82468c623e85d2323121294a31216510295a502190a45e90645290535a9013568fe34e8fb34d8a234585c3428fa25e8f525a8f42568ef2528ee2468a22458ed23e85c23d7b314d7131456501395a413169412d8ec12a8eb1298e41288e31268e21258db12455f1214a704d3ed04531103925103136402d8d802a8d70298d00288cd0268cc0258c5024207021888230 13 8191 6 63 11 2047 24 16777215
def cc_10_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9702b8a95a0680a0280a02358862088220881d5705b15d1435014050113440f21e03400c0000000 0x11188d24009c46e1248ff07118c09184c9e4690182cc2791cc0622292247e9448e52511f8112344144352488754791f24a23e09247b8288f6049182d722cd224799288f22491e20a23c01242fa3085f6891489117009246d0288cf048f6a931c55222a89448e9468c364d23a01a3099348e60691d4d3a39da1472a3d8a446af6a4f58509aa5483d3ef06b0bc4f15889646c8188ce028ad68c19489c2d3130 10 1023 4 15 10 1023 23 8388607
def cc_10_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc46e03701a84ce1e7033819c0c81dc22e01700b02550ea81540aa0520e5108a83e19d08d84642263100c7043021410418104002 0x92234a91f34677d2396982318fd1398631314640393cd0318a623491d13891c13428e03437913c27e13428003491823491712443002491924e9162428ff23a8a62366a912d5cc12537902d42b02586224c21023c9140289130242003404630483cc04033024090f14090e04091034a90d3464632393682318fc13986213177c0396f703194145a93d45693c35e93735a9363569313528ed34e86134d93025e92c2528fe24a8fb2498a52468612418a52368ee23577b1496f61415db13d92b13a92a13992513892413692313591e13460d1316a812d5cb1254620493cb04128d03d91b03a91a03991503891203691103590c0342c603137802d27d0258c12448ea1288d60288e91288d502861b13c8d40182d413c8e80189093448b52449081448e71289070448d302886a2348e11348cb0348e01248ca02479d1248c90248df12447102490435089225c9031508de1249020508c80245691248c70248dd12420f024 13 8191 6 63 11 2047 24 16777215
def cc_10_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4b76d8760d8360d8315c0700c0300c02b5a0e6290a227198454d505415048ca8190330c0300c003 0x12404d0cc01a44c35c9404a127e54247c9a49f05090d0690d6d221d9a649d93893a2692720e24e01a46025c8ac46926a4e24d09a4998389320691809124a49448c8289282512300a1d409448b82843025124e0a24bd2245723492627125c4924581c4968248a7468bbc4d24741c48a0346aa478b9a8d17389a49423475024924e0924a52749324290047514e8d9aa896ba592537a05a4fe09618d262b523c91c051226091561a03be9486f8280d00902484a0490040 10 1023 4 15 10 1023 23 8388607
def cc_10_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02d01506a21d1028814409c1c6223011808c0460208b04082041020810408203b19c06e007003801a86b480f3040c104002 0x2574a64ae144959278ade4b25440c4a501457b460caa4e16a4984ac2405782812ae102565254ab24692e47d11e8c995494c0a1213160524ac086551264a9a449522512a24909b4124a694c94c28928e4f0854964a581894a0284468c0c541c12a83094648043c502514204a3a4a94448d25a8fa2391918a92950a242ca80a56a010cb835d9636b52e8d5a5c9aac9634e88d6852e297a5c12ecb7a4e96e49b2da9323bd254b624696b48b2cc912195214b2a3e96347aca64e569c98b4d92d9602552be4a6578944ad92695a24b2aa4915b09098a0392540626d60b6540154a782994e05129209a52012ca18242140430d6d12488a248804492126921e0d1a009a487034 13 8191 6 63 10 1023 23 8388607
def cc_10_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60651b107880b443499886c405c1ab0d20e900460a3011028803a29d00d06506280140088644012409004801440a0050000a000 0x98135c98035097b25c97f15c97e15029805c37c13c28213428403497b24e97524290223a8a92366ac12d5d012537c02d4d402599445e96545d99d35e99c35d99b35c9373598bb35599a35299935199735099525e97125d99524e99424997424297224190123a8a823699115e99015d98f15c6391595e515598c15298b1519891506ab12d5cf12598405e98305d98205c2f605929705597d05297c05197a05037b02d28102587423495812494602496a23457812494502496923495712421e02497835097725c96823497615095612497505094402497325c0032548b324496212895d12495402894d02487524092f23c89023086b24c96423c96112895c12495302894c02487424096a14096904096424a96824692f23e9672326561295aa12131702925702196424400323495912494702496224c9612445c412495202894b024 13 8191 6 63 11 2047 24 16777215
def cc_10_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb589710620acd40e80408800e11b0b606c0b15602c0580b01031a33402a0500a01402800280000000000000 0x9b435e9b335d99435596335290534a8ad3469b22569942559ad24e8f524a9ac2468772429ab23e96323d6af13d5d41356a112d9a61299a512557e12137f03d28603537102d9a002999f02522602187635c99315c98e15098805c9810508c135c99625c99215c98d15098705c9800509042488ab2448ac23499624e97824290423a9982366ae12d5d312537e02d28502500335c99625098a15097b05000325c57a45c99325c99225098605c97f05098e35c98d35098a25c5e815c98505c97e0506ad23c5d12345d213498a24e97624290323a8aa2366ad12d7df12537d02d28302522045c98825c98725098605c985050 11 2047 5 31 11 2047 24 16777215
def cc_10_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208207857807807807807806e53ba3813612a62a02a02a02a02052001461401401401400a50a00a00a00a00a0005000 0x9c034c9bf3405e924c9be04c9bd0409ba34c9b934029b24c9b814c9b71409ab45e97045d8c334d9c73499c23459313419b425a9b32599952569702519952469b224593023e8912325ed14d9c11499bc1456331416571295ab12129f04d9bb0499b60452f00413180292580219772449732548c135c8763505e815c57a15029805c22005086a2389b11389b01349af0389ae03486b24c8b324456f1285c412421502826d0249aa14c9a914457013c9a80189a70149a404c9a304421803c9a202c9a1024 12 4095 5 31 11 2047 24 16777215
def cc_10_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f0260710888044022011007e2bf01f80fc07e03f01f80e466c1b601b00d80661ab202cc1400a005002801400028000000000 0x6d32409de1409dd0409df34a9dc34678023981f2319081398951314670393d00319da2389d92349d81389d71343df0349cd24c39723c9d31289d21249d10289d00243a73404660483cf0403a12409cc1409cb0409cd34a9ca34646623951523190713989413177f0396fa0319f545d9f345a9f94569f74559f635e9f535d9f434e9f334d90624989324193123d9f223a9f12399f02389ef2369ee2359e923486523177e1496f91417b613d9e613a9e51399e41389e11369e01359db1346c61314650493ce0414aa03d9d603a9d50399d40389cf0369ce0359c90343960318c025c9c615c9c51509c405c9c3050 13 8191 6 63 11 2047 24 16777215
def cc_10_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xf66f40e83dc3d03b47b40b01b00ac1ac09c48858808807066436406406405833883803802452402402402400c6003000 0xa2045e9f445da2135e9f635da2134ea203499f93429f7341a1f25ea1e25da1d25c8f52598bb255a1c252a1b251a1925093d23d8af235a1615ea1515da1415c769159726155a11152a10151a0e1507c213d71a135a0905ea0805da0705c44c059400055a02052a010519ff0504b603d3f40358742349de1349cc0349ec2346d31349cb0349eb2349dd1343a10349fd35c9fc2509ea2349fb1509dc1349fa0509ca0349f835c0033540033449ed2349df1349cd0348ac2349e81389e31349da0389d30349ed24c86a23c9e71289e21249d90289d20248763409092488962408742409ec1409eb0409ed34a9ea3469092399982317811396fc1314680393d10319e82389e723470e1349d80389d10349df24c6c923c9e31289e21249d70289d00246d73407801486fb140 12 4095 6 63 11 2047 24 16777215
def cc_10_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43d0ddb43d02c8b02c09d6709c2709c21678de05a16058160581154411044110441102d88320008 0xa1a35c8c025ca1715ca12150a0c05ca0505094034c8b23448b3244a1a34e9fc34294023d9672357c513d71d1354b903d3f70356d445ca1815ca17150a0b05ca04050a0f35ca1325ca1225072915ca0a05ca030507c424c71c24471e144a0f34e9fb34293f23d8b12357c413d7ed1354b803d3f60353a245ca0d15ca0c150a0b05ca0a050a0035ca0625ca05250a0415ca0315040105c4b714c3f51443f8044a0034e9fa34293e23d8b02357c313d71b1354b703d4e2035 10 1023 4 15 11 2047 24 16777215
def cc_10_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00c00c00c00b6583a8017e17266666606606606605c55c05c05c05c05c052552052052052052048548015a0c40a1005 0x40634ca3e24ca3d240a3c14ca3b140a3545e9f545da3835aa37359a213569f5351a21346a363458c324da4b249a462458ef24190a23989723172e14da45149a401457631417821396fd13140804da3f049a3a0454460414690393d20319fd3449f83548c025c87525072915c6d415040105c3a205086a2388ac2346c913870e1343970383df03486b24ca34128a33124a32028a310246cc14ca2e13ca2d134a2c018a2b01439c04ca2803ca27034a2602ca25024a3845ea3745da204559f3452a36356a20355a3534e9f334d94124d8b424593723da30239a2f2358772317c614d71f1457bc13da2a139a291356d81314ba04d3f90454b003da24039a230353a803100335ca1a250a0f150a0005000335c87545ca1815ca13150a0d05ca06050 12 4095 5 31 11 2047 24 16777215
def cc_10_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x50a1428505aa142850a0280 0x2305a652514ca4928149013291c2039634ca4449948690290826520840 7 127 3 7 10 1023 23 8388607
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_10_82 (Nat.sub p 2624)) (cc_10_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_10_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_10_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_10_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_10_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_10_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_10_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_10_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_10_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_10_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_10_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_10_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_10_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_10_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_10_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_10_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_10_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_10_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_10_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_10_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_10_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_10_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_10_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_10_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_10_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_10_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_10_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_10_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_10_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_10_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_10_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_10_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_10_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_10_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_10_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_10_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_10_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_10_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_10_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_10_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_10_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_10_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_10_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_10_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_10_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_10_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_10_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_10_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_10_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_10_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_10_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_10_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_10_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_10_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_10_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_10_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_10_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_10_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_10_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_10_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_10_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_10_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_10_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_10_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_10_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_10_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_10_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_10_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_10_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_10_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_10_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_10_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_10_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_10_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_10_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_10_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_10_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_10_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_10_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_10_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0xa3a49348e53291ca052384ca470814749168e8a4d20a4ca414814821329042051d145a3a0934769328ed2051d94ca3b281474114005a7d11c5ea238bb446d5a88da7518928a312494620a28c412511a39a2346b4564f28ac9a515818a2b0294464e688c9ad1283ca2506944a0b289412511839a2306a002d2e7fda74ffb499ff4bd3fe9767fd2e4ffa529ff4a3434d3a7fd2850b95ca172a13fe57a7fcaecff95ca124b94249427fca94ff951a0f69d3fe542828ae505150a0a0b94141427fc2f4ff85d9ff0b940697280d2850195ca032a13fe14a7fc28d0034e9ff0a0002d1e7e9ae4fd2509fa2a13f41427262b4fc35c9c98ab392d7a725aece4b4e9c969b3928ea7251cce4a389c946d3928d67a9a54f59409eb0813d4d1a7251a4f3a389e74693924ea7249cce49389e22513c44927249b4e49359dc6953ba502774204ee3469c92693ae8e275d1a4eb9389d72693920ea7241cce48389d02513a0492740144e80249c906d3920d6729a54e59409cb081394d1a7241a000b439b669338657270ca84e185c9c30a136cd166d8a4cdeb4c9bd68137a1326f4204db1459b609336ed326dda04db94c9b728136c11400527ccfb5e99f6bb33e95a6b89c4d71349ae07135c0d267d274cfa4699f47d34e53269ca24d38189a702933e4a667c92cd084c9a10893420b2684124cf82999f04a00292e5e9af4bd35d97a6b92f4d4a5e9a8ccc23697a6a132c9425e9274bd2499924b93249425e8af4bd15d97a2b931ad72635a84bd15297a2a331493a5e8a84c2a5c9854a130a172614284bd05e97a0bb2f41725f9ae4bf35097e2b92fc5425e8294bd05197b49d2f414000523cbab509754b92ea5425d4284a1b569734b9286d5650d2f4a1a5d94349d28693650d264a1a4694348b2d25025a4204b3a4696746528691250d1f4b224494347b2c2932585224a192a9432532864a2570a64ae14494324d286496559254aba409570812ac91a50c924a8a4c9514892a24a2544924a182a9430532860a2528a64a514494a03129405250c134a182594449528a902514204a224694304800290e4322d49f25093e2a127c1424322b48635e9382712704d24e01c49c03490c6b5218d5a4c89c4991349320712640d2431a948625e92d48925a4924b41248625290c2752184e649927493a3492704924c90a4309c48613690c26b23ed2a480a049004091f68d2184d24709c48e13490c0752180e64592748ba3491724922c90a4301c4898289130492180da4301ac86b4a90e28121c102435a348603400147f18b17a41da248394490708918b14a315ad4813509022a1204142315ab47f9388ff07118ad3a3f0a247e0448c569b18a97a3d89447b1248f60511ec0923152d462a568f02511e04923c0144780248c54a518a91a3151f46292a8c52531cad3a3a11a4740348e56851cc0d23951ec629288c524d18a4963712546fa408df0811b891a3741446e23e8c52491b24a23649246282a8c50531a2d3a3511a46a1348d16851a44d23451ec628288ce03119c052314134628258c6495192902324204632468c705118c8fa31412000a3b89a8bd13516a2f1ae45e25c8bc2b91785422f02e45e05089a8ad16e4e22dc9a45b8388b706913514a2d5a644d35a8b06a11609422c0a845805089a6ad15c9322692d454b508a94a11525422a42844d2568a625114c0a22691f4519288a30511348e62802445004489a29b134506270a444e14489a09b1341040051bc4c2448508bd128d12250a244a0448508a5124912141af44734488e26911c0d2141a944624c85068d114932141a2c3db4e88626910c0d21eda14419288830510f68fa2009a44003487b47b0fc0d21ec9ec3e13487b07b0a0d121412f43c3448504b50dad421b52843a24086d4690da5721c51a43695086d0b90dc8d21b4284282568664990cc8f2198944331248660510cc0921412942824e8622890c411214126c2823e85d6890ba4d21741a42823d8586890b48d21600c42c0148502530a0496149a242a2348520590a409214014c2802500146707ad261292e42525084a0b90941420f5a2c1ea498446b9088d421102e42205083d48b07a1260f9a641f34083e49907c9020f42280094f8264bd04c976098ab41aa3883546906a0e20d41a41314e82628d05e9320bd2241782882f04904c4fa0989b41312e8280990501120a01e41403482603304c054004a5c0035e8006bb000d72001a940035181f26d000d420712e40e2508004bd0009760012e40bb5c8176a100094a00128c0a1268004a1022942044a840014e80029301697202d2840595c80b2a100017a0002ec0005c8046b9008d420112e4022508000a5000146004a740005000128eff6d41fed283fd95c7fb0a0f90959fe4ae3e42557c82bcf90575f20a73e414d7c8298f90519f20a2bf79407ef080fda519fb4993e41447c827cfd2531fa4a23e413d7c8278f904d9f90a63f21447c826afc2901f84203ef9467df244f904d1f20973ed9447db268f904b5f58a63eb1447d6278fac4d1f200d3e40197c8030f9e131f3c223e783c7cf068f90059f200abe494a7ca480f94501f24a33e4014001286f09169f0d283e19507c30a0f09159e11af3dea387bd468f7a0e1ef41a3c235a7846acf6e8e1edd1a3db8387b7068f08d49ed0943da028784492f08905e111d3c22397af24cf088e1e111b3d623078446af48929ea0a03d40407a448cf4a4a1e94143d223e784468f444a1e10af3cd23879f250f34511e74943cd12479b250f34051e10a93cba38797468f080e9e101cbc894e792268f24491e44a13c203878e250f1c491e101b3c2035785694f12501e24203c2b46787030f0a4e5e1498bc203400127ee61179dfda23bfa4477f088e61149df1223be04473069ae60d15cc12d3bb3507764a0eec141cc12b3b9a38773070e60939dc1a23b804473049ae60579da89e3b513476a030ed4051cc0ad398156764278ec84d1d900c3b20147302a4e60519d85a239813e73027aeacd39d709a3ae034756684eb24d1d641a3ab23d757068eac4f5cc09e39813673026ae96529d3d203a794074f080e96519d34143a593e74b244e604d1cc0973a393c747268e60069cc00cb9e34e742468e844d1cf1a13a013473c47ae788d5cf51a39e13d730030e720f1ce41a39801673002ae62529cd12039a14073128ce644a1cc49f398014001276e01179c022d393b5c7274b8e4e941c9cae39385c7270a0e01159c891c391234722070e440d1c022939034c7006b4e36d41c6d2838d95071b0a0e00d59c601c38c03470049ae00905c509438a028700472e24931c0118b8814c7002b4e16d41c2d2838595070b0a0e00559c209438402870027ce0a4f1c140c380139702490e04911c0026b8004100126edfc511ac62f37d3446fa488df4111ac62937ba446f7088d62d35bd4a6358b456f3288d62979bbd22377a346ef048d62949bb4a6358a466eb298d62915b71a7373a346e7068db8d09b941a36e23d6e2250dc40a1b709f36fa346df068db84f5b751a36e03d6b1488d62579b652235895a6ce6a0d9c971b39283671506d2480da4501b389a36705c6cf268d9c141ac4ab36394c6c7278d8e4d1b1c963638186c7028d62549ac4a7361b446c3088d62535af8a23601346be050d7c091ac49f3589366b125cd70911ae11a35c0246b125ad66911ad49a35983c6b3068d62065ac40a8009336596b4d58d41ab0a83560506596acd524e1aa41c32cb4e659684cb2979a89263512446a2050d440919652d32ca5669c498d38911a701434e0246594a4cb293996526b4c136659498d2a0a1a541232ca4a693460cb291996522b4424a68d480d1a501a342034424668a250d140a1a211f344232659488d0a0a1a141232ca42683278cb25799ed2634013c67b288cfc4f19ec9a33e13c67b028cb25499d52633c13c675268cec4f19d40a32c94a672460ce44f1964a3337a4c66f488cb20a996414b3314e66a268cd4491998a1334124666274ccc4d99641433194c663288cb209996412b2d24a65e480cbc1019692332e02865a47ccb48c99641200092f5ef6bcca8d119511a32a0345ef6a4ca28d19441a2f7b4a5ef68cbde96992da8325a5064b0a0bde9599211c3240385ef49cc8cd117bd21321a4c643050bde8f9901a23200345ef47abde5798e8a631d14463a030c740517bcad2f7956634298c685118d00c31a0145ef2a4c649117bca72f794d62449cc588d18b092316024624484c524918a41231223a62446cc4a8d18941231212d5ef298c420618840a2f794a61f260bde5197bca2b0894a619480c3250186420308946616250c2c0a18449f308932612278c24061844972f794460e030c1c0517bca12f79365ef25cc12531824a22f781a5ef032bfc9398111a3021245fe484c044917f91d2ff2365ff468bfc4b57bc0c2fd84c5fb088bde0597bc0aaf814a5f6480bec5017c0a32fa1285f027cbe04c97c49e2f812e5ef0280024ad6b9af2d735a5e66b8bccd417992e2f315c5e60b8bcc1416b9ab2f0a4c5e1488bc20a1784122d73525dc468bb84d17701c2ee0345ae69cbb20a1764122d734a5ae68cb5cd097551e2d725a5d06a0ba0941740a82e80505ae4acb988e17309c2e60385ae49cb92d117251e2d72425c7278b5c569709a82e12505c22a0b841416b8ab2dea385bd280b7a4e16f41c2d714e5b9688b729316e49e2d71425b6298b6c0616b8972d994c5b3030b5c4a56c1a62d83445ae07ab5c0c400493ad61445466bcb50d116a11a2d40345466a4b4a8d16941a2a334a5a3298a8cd19684a22a325e59d488b3a8d1674122a3252599688b328d1664122a324a596470b2c531519232ca13c54646cb244f15191aac124e58e468b1c091609212c6024582474b048d96209e2c401858225cb0a8d1614122c112d583468b040b55191a2a315e57f468a8c5695d1ae2ba3505744a0ae85415e1202bc140574248ae81715d4922ba0505462acada5315b4a22b693c56d258ada0615b40a2a3152565470aca4e15a4942b2924567248aca0e15941a2a314e560278ac04b15800c2b0014546294a8c519569a22ad24455b468ab48d1518a12aba4c557488a8c4f9551a22aa03454627aaa2531544a22a312e54d488a9a8d1534122a312d548468a94491520262a4044546032a8c05400491a99b495404b8a80941500ae2a015053368aa669254e9ae29d35053a2b8a745414cd22a999495346b8a68d414d12e29a25053328a00213d470af28e15d51c0aca568e14ad1a29593852b268a3813947023292a4c525488a4a4a14949228e03e51c06ca3e53147ca228f93c51f268a380b94701328e01e0010969ead793d5aea7ab5c4f56a49ead454541b27ab505124b8a249413d52f27aa5d4f54b8a1ad71435a827aa524f54a2a140993d528282a5c5054a0a0a571414a827a95e4f52ba9ea5713f9ae27f3504fe4b89fc9413d4a927a9514fb02c9ea5413dd2827b9504f70a09ea1393d4248008474f06a09e09413c0a827805c4bc2ac9dc1712f0aaa5e05e4bc0ba9781392f026a5e04c4bc08c978115390a02720404e208c9c40c92f02225e03e4de0989bc1112f01ea5e03c4bc06c9b21313642225e0354d64809ac1013502326a0224bc0689780b9338262670444ce07899c0d12f016a5e02c4bc04c98e13131c2226383c4c7068978095311202621404c208c9840492f01225e01e4bd08897a0d12f41225e01d0010868d71692dd2825b9504b70a08d71591adaf258a384b14689624e12c49a235b5a46b6ac9568e12ad1a2559384ab2688d6d492a09425402846b4928d69051ad1d235a394a304c8d68e11ad1b25023046b46a930929270a024e04049848c9324a12641424c23e46b468926d1124c9e24a2344930308d6525245a223594148e47091c8d11ac9d23593948b02c8d64e12209424412446b26c90c4c11ac9aa3da4a4822809041011ed2323f92c47f0308f68f91f40c23d92947b2428d64d11e09423c02846b0bc8d88e11b09c2399284730508d81111c09423802846c0488da4a11b41423601446b0a40020fd02a2f2333444664888cc51102a29231a44463288814d35029a2a2fb4445f28881493502922a0515a4596a08b2941164a82051564564708ac4e1028a7229b444534888145350282f22683c44d06889a0b11341220505a40a0ac88e0f111c1a22382c4470488141490282322234440a07c8140f50d9a721f93443f06886cd090f09a21e03443647a8740d10d89ea1b13543726886c0f50281e20503640a06a8561290bd2021794042f0808561190b41421583e42b0448140d10a52220502e42607884c0d102816a0cb4e4224688440d1065a121003441947a8328d50711a20e03441927a8348d10641ea0502c40a04c82a0f10541a20502540c094820901040a020804040c08c81c4a10301f20601240a0488140780041d9eac5e3d58b4802d710052e200a504012b88025410042e1eac563fc4707f88d0ff09c1fe1343d58a47f4d30f55ad1fab503f54a07ea540fd4281eab563f22707e44d0f55269eaa413ee2507dc0a0f551c9f624c3d54627d28e0fa51a1ea94d3d52827ca4f0f940c1ea9393e32987aa4c4f84261ea85a3dc6a07b8940f70a81ee0503d50ac7b24a0f64141ea83e3d60787ac0b0f541c8008373d3088703178f3da21e7a443cf288703148f31221e614438169a794130e05a29e3b443c7288702934f14261c0a453c3088702578efca21df9343bf248702548ef4261c09463bb098702514eb1a71dba343b7268758d08ed49a1d623d3b34687584f4ec0941d80283ac07c75a8d0eb49a1d603d381288702178ea4a21c085a39e6a073c970e79281cf15c39e2a073c140e7d201cf94039f08073c0d0e042b1cb84c39707872e0d0e5c161cb824397038702148e04271c9b44393488702134e38941c712438f03071c110e041f1c08363882787104d0e24161c404438105c702098e040f1c1144382268704490e040e80083331a6b46f8d40df0a81be05031a6ac6f24e0de41c18d34e31a684634978dc9261b92443722506e4490c692d18d25636c4986d8910db0941b612431a4a4634938c69269b403631a4986ca4a0d949218d24a363460634918c69229ac24a35d4806ba500d74201ac24635a2506b40a0d611f1ac23231a4886aa4a0d549218d24234f6886a48d0d3ca61a823434f0306344e4d35a218d13134a498694910c689518d12934702c6344a0d10a61a214431a24c684480c689299b94a33e48067c100cdca319e02833727c66e4c8ce09e19c01833725c634490cd09e19a01831a0bc650930ca09419793c32f030650110cb09e1960183280686524f0ca40c19401431a0a463e930c7c9419193c32303063e0d0c809e19001831f028634128c6d1818d93c31b03063411800417950b5e31568862a8d0c549a150b523124686244d0a85a5150b4630e68861c4d0a851e950a352a12b4610d40c21281841502a12ac60a8e0c149c15094e303688542508c01261801282a127c5fad10bf51a15093d2a10bc5ee130bdc2217b82c2f7048542168a842b17884c2f10885e20b0bc4121508522ef488542138a842696ea4e2e94685d2490ba41216ea422e62485cc090b751d16ea362e24685c4090b749696e9252de4685bc490b741695084c2da0585b4090a842516c0302a108c542114b28251692402d22805a4100b28231679282cf0505940f8b281916593c2cb0305940b8a842216382c2c7048542108a841b1622342a105c582130b042215082d2b449c57a8d0af41215a2422bb0485688e8ad11b15ba342b70485684b4ad51a15a02d2a1058542098ac0261580442a104a546128aad201559402ab080546118aa0941540282a307c5460c8a949e15182e2a3024542090a840f00082b25b6bc4b6d68a61ae14c3502984b8530570a60a814c05c25b6ac526930a4d221499282932484b6d48a391a14713828e26851c0d096da714592828b2484b6d2896da312db422874784b6968a09a81412502822a050414096d2b13f23827e2704fc0e096d2713db4427b4784b69089e12613c24425b27a4b64c49d0a613a01825b2524e44f096c9093803c25b0b44d6d409ad2813595026b0a04b61589991c1331402662704cc0e096c271313442624984c40f096c2112f94c25f0304b60b89702612e02c25b05200209c964220f735e2556884aa8d09549a0f73522524684a44d07b9a512804c1ee68c49ad109349a0f723d24b0783dc8d4924220f715e24528848a4d0914920f71522416884824d0904920f714a23e47047c1307b8a311e03c1ee26c4740f07b89a91524e23646846c4908a92111a12422a4744548d88c51a11512d22e27845c0608a817115a3422b2484540b47b89a0f705e2272683dc168871ae10e35021c4a0438570870a810e05021d48043a5008742010e0241ee0ac42a1308542210a83c21505842a0908540e0f705220d47041a4e08349a10683820e25041c0a0834120f704e2080784100b08201210401c1ee0943dc118809a21011442034684044d07b8210ffa4c1ff4883dc0f87f1a20fe2341ee07a3ee5307dca20fc03c1f70683dc0b87b8130f984c1f30883dc0787bca20f79341ef2483dc074004118b8a5a1e96a03d29407a4280b8a561e64703cc0e05c5270b8a421e24983c40a05c51f0b8a321712bc3b653076ca20ed93c1db2682e25685c4ab0ea94c1d52883aa4f07549a0b895217129c2e25347441b0b894c1ce27839c4d05c4a50e613017128c2e25146f4a50e32401c628038c1006f4a30e19281c305037a4f86f4990df93c1bf03037a4b86f4910b89441ba2783744d05c4a10b893e1b629836c5105c49e8da0261712783625306c4a20b893a1af2402e24d86b0a60d614417126a33c52869d200d39401a708033c518690940d202819e27c33c4c86809e0d001819e25c33c4885c49a0cd94c19b2882e24c86601e0cc02c1710bc3185306309e0c983c1930583181106401e0c802c18c06831a0f0634160c60241710a430653060c9e0c383c1870583060d06101e0c202c1830482e21285fc980bf83c17f0582e21185d8a60bb13c17a0782f40b05d8220bb83c1770582ec0905c41d0b91201720982e40b05c41b00081f0e04bc2d89105b11a0b61240e04a42d28d05a49207024a0e048c2ca9105949207023a0e046c1c056857da80afa5015f2a01c05585711c0ae1380e029c2b4910380a10aba4c1572501c04f85551a0701321522982a44f0380970a7a4414f4681c04b43802f0a484c1490882920f05241a07005a0e00ac28613050c220a183c1430681c0148504a207004e0e009a25e5384ec9a09d92413b02825e5084e09209c01412f27425e4d84d09a09a01412f25425e4984c09a09812412f03a1c01304b01e0960340e00942540c038023070045118094248900490a009204011808c2424a04841408c03e11806423a4f04740c08c02e1180442320f04641608c01e0e008822a0f04541a0700421132681c00f8440260880440e007a1fe53842c9a08592410b0281fe508420920840140ff2741fe4d84109a0820140ff2541fe4984009a0801240ff03a1c00f03f02607e0440e00741f40803801b07b84c0f70881c00d4398250792400f22801e4100398230779280ef0501cc0f83981907593c0eb0301cc0b83981107383c0e70581cc0783801a07184c0e30881c00c83801307001e0010361129782252d06bb5c0d76a01ae97035d2806b95c0d70b8112958348a60691440d22781a44d022529066a380cd46819a4d03341a044a4e0ca2781944d022525044a4608948418693030d220619240c30481128f8300a60601440894741128d82251905e12c0892b416ed402dd2805b9500b70a01125582cd1c0599380b30701125382c12205812c0892841589302b09405602808927c1528d02a4960449320a7058112168289a80512500a22a01441402242b04ea3809d27013a1002741c04484e099488132530264160448420944981284a02501804a02808907c1208d02409e04802c08906411a1302341e04481e08a0981140f02240c80081708708800497820d22041a340832480049482011a0401240024940fc1300092303da4407b2480048e81e41e0012360770880045781cca20399340732480045481bd2203793406f2480045281b09c03604c00228c0d08d01a0a20341240022740ca4a01941e0011360630580044981841600112505029c0ba4d01749202814205b2480a04e81409b02c1340502540a04981501e02a02c05003c0a24d01449202801d0022480041781349200105a0426b8084d401092e0212500422a008414010d200219400430800840500082b01d84c03b0880760f00ec1a01d82c03b0380041480cd1c019a340332700660e00d09401a0280330280041380b81e01703402e05805c070008250010460284880505100a49a014124002084040930081220101280200500424f00840c01001400207c03613006c2200d82c01b0380040e80081b00aa3401526802c490054920010320102980205100409e00813400205c01a9100351a00102d0080980101100201e00403400203c00651000c9a0019240030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 2636 bds_10 (dagTraceF m_10 s_10 7 f_10) (cur_10 0) s_10 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_2 : treeBlockF 64 96 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_3 : treeBlockF 96 128 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_4 : treeBlockF 128 160 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_5 : treeBlockF 160 192 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_6 : treeBlockF 192 224 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_7 : treeBlockF 224 256 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_8 : treeBlockF 256 288 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_9 : treeBlockF 288 320 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_10 : treeBlockF 320 352 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_11 : treeBlockF 352 384 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_12 : treeBlockF 384 416 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_13 : treeBlockF 416 448 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_14 : treeBlockF 448 480 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_15 : treeBlockF 480 512 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_16 : treeBlockF 512 544 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_17 : treeBlockF 544 576 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_18 : treeBlockF 576 608 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_19 : treeBlockF 608 640 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_20 : treeBlockF 640 672 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_21 : treeBlockF 672 704 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_22 : treeBlockF 704 736 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_23 : treeBlockF 736 768 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_24 : treeBlockF 768 800 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_25 : treeBlockF 800 832 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_26 : treeBlockF 832 864 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_27 : treeBlockF 864 896 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_28 : treeBlockF 896 928 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_29 : treeBlockF 928 960 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_30 : treeBlockF 960 992 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_82 : treeBlockF 2624 2636 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nj_10_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_1 (fun _ h1 h2 => treeBlockF_at nb_10_2 h1 h2)
theorem nj_10_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_2 (fun _ h1 h2 => treeBlockF_at nb_10_3 h1 h2)
theorem nj_10_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_3 (fun _ h1 h2 => treeBlockF_at nb_10_4 h1 h2)
theorem nj_10_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_4 (fun _ h1 h2 => treeBlockF_at nb_10_5 h1 h2)
theorem nj_10_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_5 (fun _ h1 h2 => treeBlockF_at nb_10_6 h1 h2)
theorem nj_10_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_6 (fun _ h1 h2 => treeBlockF_at nb_10_7 h1 h2)
theorem nj_10_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_7 (fun _ h1 h2 => treeBlockF_at nb_10_8 h1 h2)
theorem nj_10_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_8 (fun _ h1 h2 => treeBlockF_at nb_10_9 h1 h2)
theorem nj_10_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_9 (fun _ h1 h2 => treeBlockF_at nb_10_10 h1 h2)
theorem nj_10_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_10 (fun _ h1 h2 => treeBlockF_at nb_10_11 h1 h2)
theorem nj_10_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_11 (fun _ h1 h2 => treeBlockF_at nb_10_12 h1 h2)
theorem nj_10_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_12 (fun _ h1 h2 => treeBlockF_at nb_10_13 h1 h2)
theorem nj_10_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_13 (fun _ h1 h2 => treeBlockF_at nb_10_14 h1 h2)
theorem nj_10_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_14 (fun _ h1 h2 => treeBlockF_at nb_10_15 h1 h2)
theorem nj_10_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_15 (fun _ h1 h2 => treeBlockF_at nb_10_16 h1 h2)
theorem nj_10_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_16 (fun _ h1 h2 => treeBlockF_at nb_10_17 h1 h2)
theorem nj_10_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_17 (fun _ h1 h2 => treeBlockF_at nb_10_18 h1 h2)
theorem nj_10_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_18 (fun _ h1 h2 => treeBlockF_at nb_10_19 h1 h2)
theorem nj_10_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_19 (fun _ h1 h2 => treeBlockF_at nb_10_20 h1 h2)
theorem nj_10_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_20 (fun _ h1 h2 => treeBlockF_at nb_10_21 h1 h2)
theorem nj_10_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_21 (fun _ h1 h2 => treeBlockF_at nb_10_22 h1 h2)
theorem nj_10_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_22 (fun _ h1 h2 => treeBlockF_at nb_10_23 h1 h2)
theorem nj_10_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_23 (fun _ h1 h2 => treeBlockF_at nb_10_24 h1 h2)
theorem nj_10_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_24 (fun _ h1 h2 => treeBlockF_at nb_10_25 h1 h2)
theorem nj_10_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_25 (fun _ h1 h2 => treeBlockF_at nb_10_26 h1 h2)
theorem nj_10_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_26 (fun _ h1 h2 => treeBlockF_at nb_10_27 h1 h2)
theorem nj_10_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_27 (fun _ h1 h2 => treeBlockF_at nb_10_28 h1 h2)
theorem nj_10_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_28 (fun _ h1 h2 => treeBlockF_at nb_10_29 h1 h2)
theorem nj_10_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_29 (fun _ h1 h2 => treeBlockF_at nb_10_30 h1 h2)
theorem nj_10_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_30 (fun _ h1 h2 => treeBlockF_at nb_10_31 h1 h2)
theorem nj_10_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_31 (fun _ h1 h2 => treeBlockF_at nb_10_32 h1 h2)
theorem nj_10_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_32 (fun _ h1 h2 => treeBlockF_at nb_10_33 h1 h2)
theorem nj_10_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_33 (fun _ h1 h2 => treeBlockF_at nb_10_34 h1 h2)
theorem nj_10_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_34 (fun _ h1 h2 => treeBlockF_at nb_10_35 h1 h2)
theorem nj_10_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_35 (fun _ h1 h2 => treeBlockF_at nb_10_36 h1 h2)
theorem nj_10_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_36 (fun _ h1 h2 => treeBlockF_at nb_10_37 h1 h2)
theorem nj_10_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_37 (fun _ h1 h2 => treeBlockF_at nb_10_38 h1 h2)
theorem nj_10_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_38 (fun _ h1 h2 => treeBlockF_at nb_10_39 h1 h2)
theorem nj_10_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_39 (fun _ h1 h2 => treeBlockF_at nb_10_40 h1 h2)
theorem nj_10_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_40 (fun _ h1 h2 => treeBlockF_at nb_10_41 h1 h2)
theorem nj_10_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_41 (fun _ h1 h2 => treeBlockF_at nb_10_42 h1 h2)
theorem nj_10_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_42 (fun _ h1 h2 => treeBlockF_at nb_10_43 h1 h2)
theorem nj_10_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_43 (fun _ h1 h2 => treeBlockF_at nb_10_44 h1 h2)
theorem nj_10_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_44 (fun _ h1 h2 => treeBlockF_at nb_10_45 h1 h2)
theorem nj_10_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_45 (fun _ h1 h2 => treeBlockF_at nb_10_46 h1 h2)
theorem nj_10_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_46 (fun _ h1 h2 => treeBlockF_at nb_10_47 h1 h2)
theorem nj_10_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_47 (fun _ h1 h2 => treeBlockF_at nb_10_48 h1 h2)
theorem nj_10_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_48 (fun _ h1 h2 => treeBlockF_at nb_10_49 h1 h2)
theorem nj_10_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_49 (fun _ h1 h2 => treeBlockF_at nb_10_50 h1 h2)
theorem nj_10_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_50 (fun _ h1 h2 => treeBlockF_at nb_10_51 h1 h2)
theorem nj_10_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_51 (fun _ h1 h2 => treeBlockF_at nb_10_52 h1 h2)
theorem nj_10_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_52 (fun _ h1 h2 => treeBlockF_at nb_10_53 h1 h2)
theorem nj_10_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_53 (fun _ h1 h2 => treeBlockF_at nb_10_54 h1 h2)
theorem nj_10_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_54 (fun _ h1 h2 => treeBlockF_at nb_10_55 h1 h2)
theorem nj_10_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_55 (fun _ h1 h2 => treeBlockF_at nb_10_56 h1 h2)
theorem nj_10_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_56 (fun _ h1 h2 => treeBlockF_at nb_10_57 h1 h2)
theorem nj_10_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_57 (fun _ h1 h2 => treeBlockF_at nb_10_58 h1 h2)
theorem nj_10_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_58 (fun _ h1 h2 => treeBlockF_at nb_10_59 h1 h2)
theorem nj_10_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_59 (fun _ h1 h2 => treeBlockF_at nb_10_60 h1 h2)
theorem nj_10_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_60 (fun _ h1 h2 => treeBlockF_at nb_10_61 h1 h2)
theorem nj_10_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_61 (fun _ h1 h2 => treeBlockF_at nb_10_62 h1 h2)
theorem nj_10_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_62 (fun _ h1 h2 => treeBlockF_at nb_10_63 h1 h2)
theorem nj_10_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_63 (fun _ h1 h2 => treeBlockF_at nb_10_64 h1 h2)
theorem nj_10_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_64 (fun _ h1 h2 => treeBlockF_at nb_10_65 h1 h2)
theorem nj_10_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_65 (fun _ h1 h2 => treeBlockF_at nb_10_66 h1 h2)
theorem nj_10_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_66 (fun _ h1 h2 => treeBlockF_at nb_10_67 h1 h2)
theorem nj_10_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_67 (fun _ h1 h2 => treeBlockF_at nb_10_68 h1 h2)
theorem nj_10_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_68 (fun _ h1 h2 => treeBlockF_at nb_10_69 h1 h2)
theorem nj_10_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_69 (fun _ h1 h2 => treeBlockF_at nb_10_70 h1 h2)
theorem nj_10_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_70 (fun _ h1 h2 => treeBlockF_at nb_10_71 h1 h2)
theorem nj_10_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_71 (fun _ h1 h2 => treeBlockF_at nb_10_72 h1 h2)
theorem nj_10_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_72 (fun _ h1 h2 => treeBlockF_at nb_10_73 h1 h2)
theorem nj_10_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_73 (fun _ h1 h2 => treeBlockF_at nb_10_74 h1 h2)
theorem nj_10_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_74 (fun _ h1 h2 => treeBlockF_at nb_10_75 h1 h2)
theorem nj_10_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_75 (fun _ h1 h2 => treeBlockF_at nb_10_76 h1 h2)
theorem nj_10_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_76 (fun _ h1 h2 => treeBlockF_at nb_10_77 h1 h2)
theorem nj_10_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_77 (fun _ h1 h2 => treeBlockF_at nb_10_78 h1 h2)
theorem nj_10_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_78 (fun _ h1 h2 => treeBlockF_at nb_10_79 h1 h2)
theorem nj_10_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_79 (fun _ h1 h2 => treeBlockF_at nb_10_80 h1 h2)
theorem nj_10_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_80 (fun _ h1 h2 => treeBlockF_at nb_10_81 h1 h2)
theorem nj_10_82 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := block_join nj_10_81 (fun _ h1 h2 => treeBlockF_at nb_10_82 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 2636 (dagTraceF m_10 s_10 7 f_10) cur_10) i = true := nj_10_82
theorem lb_10 : LowerBin m_10 s_10 g_10 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff00ff00ff00ff00
def s_11 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_11 : Nat := 0x1500550055005700
def ep_11 : Nat := 0x4000020000004000000002000000000000000000040000000000020010000000000002001500550055005400
theorem epk_11 : ep_11 = edgePack 0xff00ff00ff00ff00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806403201900c026002f83781bc05d06d07680b405a02d01584ac05602909480a4052029013849c04e0270138094229840d0001 0x1e09803a1100701600d81c01624802c4900589200c23401726802a49004ca60091440112780204d003922006a3400424800609002c260050440090780100d0018a20029340042480060502192f04125207f4940fa9181e91d03c2360762bc0e45481b8a50359460672740c84d80309680112a06224c0c049413c9202705e04c0b40821580e82901904e02d09405811809c2100f83e01a0740320d80501900782e00c05a00e0780080ed1cb4fa226973fcd1e721a1cdaa4f99e4972f291e50921c85a3f8c44771328de13d19c1e14f825296ffe51df1ca1bc193f72f276dfe4ddac099b2c12f5ee256b5a49d51491a9904f51b0969e811d2ec21a3503f4090767a80dce001998c82f2a00564b409c7b4118b801f0df03611005c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8040201006b32590c86432190ba4aa412090481d0e06930980b2431c8e070381c0e05405 0x80131f8447c0f1e834780b1d81c6a051a928680a1ca38708d1b9386c0e19814620f180345e0b1701c524d14934524d15a4454511412444051113c42061324c4a9112128460a10014 9 511 3 7 10 1023 18 262143
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa028094e508ca21882027c5f07c1d2741d06c8de340d0304c02c4b0284a0280a0280a01cc0700000 0xbc4d2e92486052d924680514820b04d108142c042a83ca80b29134a2492f94eb850ad13ab24dab92aac49a684a84119983e500c9002e2a08a981ea007669248a05220148a9022140861025b5c94d424a5c9094239508c1421014 10 1023 4 15 10 1023 18 262143
def cc_11_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9041201007238188c0592c160b04a24120903a1c0e05428140a034180c02810048200200 0xb25138938fc1315830f89133134f64912024ac4d35128f20f0c020be533b844ea513a134e64923014e29138134de491b014b25136938d81315030d48d34944d04911814ac4d33128ca0f0b820c60b3082c 9 511 3 7 10 1023 18 262143
def cc_11_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045020890018004001e08f007803c01e00e046e0b701b80cc46603301788bc05e02b1054228010108004002000820400200004 0x502389f2713c102741c148109b48934532641614010974992c4a254184a02816021248d2449e4802c150211c132341e0182c0403916132281e0182c04039bc97b752d6b256d14a59893b252564246c7485848fafd1d5f236bd4657656ad8ab5914eaf285564faa0994492e0725b4c16a842b4e04e98085260fa3c194602e0f05b1807a240cb1012600229e0417ca64384485489088d20c922382481468da51200921b824 13 8191 6 63 10 1023 19 524287
def cc_11_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3f0f0e2e0e0e0e0c4c0c0c0a499987c7878785c515034302220202020040000 0x5512092040ac042f09626810ba6a172942e0a85b850b5471684e26820598382902162912c0964f04c280215c932b49448830ac0502c042a91a5492c950782a0429c1626810a56a1489428ca851050 8 255 3 7 10 1023 19 524287
def cc_11_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x98cc26130984c2613083401f2f878afd70b85c2e13898489b4a65028140a0501a0c05205 0xbe04371ae6db50da4b9b294360ae6b85c5e020ba04354a66a144d3279a44d2e0922e020a3029a08e33d1a67134cd068b60432c9e65134b4248b40827c0a589309b060b2043192662a44c42498609160086094cc02895a4915c104b014 9 511 3 7 10 1023 19 524287
def cc_11_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9444a025011848c0430e1810c07e23f01f80fc07e03c0de00f007413a01d00e807013801c00e006c12e21700b805422905402028 0x8714e851428393a831368192a811267f81d450157e84c7e04404034568240d8307502c7d0207c04c7b8440483c0281c7a240799407904078128778287613c758187403c7382c7a84a788467703e768327502e748227301e028127204c718440483c1181c0201002124b7a5eb5a52b424ab3a46b223ab1a36b115aaf156ad94eac942ab13eaa132a892ea712d4492501122a685ea405aa3856a1052a004e9f84d9704c9584a94846940458b8448a0428903e8783d7f03c7d83a7c8367b035728347103270826448257001e0101d 13 8191 6 63 10 1023 20 1048575
def cc_11_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x80200789e0781e070948501404110034cd034094240902409018c601804210040100220802008002 0x8f2791d062341e4642c938952311a401f47c328e05d1b08a300f0181205899160f22a1a0d81c81a71134d188924444c88088080d1141243534862490b05212924201482a6904052029a40124 10 1023 4 15 9 511 19 524287
def cc_11_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x842108421078de0781c2701c0701a2681a06818242100400c4300931505014050140230802000800 0x9e9349e1249d8149c9249c0149a9349a01498934981249f14e9d1429b93a9b1369992a991269781d45815050449683c960345a024170409003c950300584c8803c7b8340301c9324092940920409112890828 10 1023 4 15 10 1023 20 1048575
def cc_11_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xff7abb5b5d86530572a6d22591a85395a4c24ea45209048240da6130180c0601e8e04604 0xb0b50b0250af9503b85c918347882491034780249083477824aea38ae138900443603477024ad2449514476934170148f034760248e83475824ac24cab9288e0447503432824aaa348d9447d1340d8148d034740248c83473824a994ca913c8c04473034318149883c8082c9803c8002ca8244a7a349784c7f83c308241d848a604ca5844a503ca48342301c6c15ca304ca2844a203ca18345c0249b948a094467134050448883c7c03445824 9 511 3 7 10 1023 20 1048575
def cc_11_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62690b3859c0ce0650b281940c615e16f01780bc05a11950bc35a12b094848c64211f08d0a584281120868a2440c18408104002 0xc09306684cc003cbf82cbd834bc014bd034bb814bd83cbd02cbc03cbb82cbe94cbe13cbc844bb02448014ba120b984c6183cb902cf625af4256f2a4ef2242f0a3ef0232ef95eed15aec956ea152e994ee914de814ce694ae5946e5145de144dc942dc13eda93dd993cd813ad7136d5935ce934cd1327012e0612dcb85ec5852c104abf046ba83ab8836a882aa7029460260602146016708156c0449f03c8702c9e83c8682c9e03c8602c9d83c8582cb7244b6a34b61249d04c8503c5e0249c83c8482c9c03c8402cb5234b49249b84c8383c58024ad1306704ca083c8302c9a83c8282c9a03c8202cb3244b29249984c8183c54824aa9209904c6203c8982c939447a9341d814930347a02492834798249203479024 13 8191 6 63 10 1023 20 1048575
def cc_11_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82689826089220881f370d93641905c9705c152541504c8d62c892240901c8701c0520140000000 0x354a569946d1a7da24cb3e9767922a78320d04738a666d4408a78244b1ae226643ccc059940d3221263814c9869900931a0a6503cc9859910f320166383cc6859965332a9e64844c78698c0914e0a62024c282987093080a6203cc3859850f308166294cc4a79860d3061226414 10 1023 4 15 9 511 19 524287
def cc_11_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4ad0962509421478de0781a46812848120390e02ccb02c0741c0701c07010c40100220802008002 0xe013cdf818e494ae2946e113ee0932df12ede922a8019070110994cdd93cdd1341b92cbe038b903461824db94cdb1440813446814cc04eca842c483abf836be02ada026a901a46816d914cd8944081344b0140e130cf92cd7920d694cd61440893c0692cd4a40d4140d3840d2928d2028d093cd0018 10 1023 4 15 10 1023 20 1048575
def cc_11_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a09564190240902407d5c36118042100400c430093150501405014023080200080000000 0xef14cee944ee13ced9342392c6b85cec14ceb944eb13cea93451814c5048c00446683409144db93cd693447014cc84ecb042c503ae8836be82ab9826a981a4701609144e793ce71344f81417940e113ce61300994cdb13cd61340712ce4240e3940e3040e2128e1828 10 1023 4 15 10 1023 20 1048575
def cc_11_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25f02f816c4b40da02d01602a62d3029814c09e24f027813c09622a853869424612108d8c6422e112147083021410514088001 0x400931ff48812128310923fad11fc468f813400c1a3f0091f80787382c7e8a63f251011278fb83406c0c3e8131f30880e02c2b4123e2511f0268f792400c0a4b0d7a546a528b4a93da34988f64a46b2415e910a948052a3d28cfd93d7b89d4764da3926b149345509511e49a280bd1305a86c2b42814a0c09d0384a81823402109fe07cfd83d7d8171c40a9f504c0a0227c80f3dc075c9488d52340f0923904d1a9248e39346a09238c4d1a7248f5b507a92810e571c5268d31247a4283884d1a5248e1934690923ce8e1c22883f13468c923cc0e1cc488d12340bc92302111c0268d09246fc9a340491e3498df14467c9a0f2491e2050dea446bd1a038491740681e148 13 8191 6 63 10 1023 21 2097151
def cc_11_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x88441f6c76030180c0603012c9044a211088441e8aa5028140a034180a442200c80c0000 0x21f4810f1408742044ad72246a111a50888ae442542200a10e02486826432112180790b82c8581242a0720e04907928838144268e212271089348401c41a0920b0790502c824124100720326901a3480d1a40ad120428901134 9 511 3 7 10 1023 21 2097151
def cc_11_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1f47c1e1781d1741d0741a3681825c57054950541324c1304483e0c03008420044100400100000 0x4649123f4711f04c810184780f23a0791ba348d89243c092342490782480c104628d0e70491793c8b80c4588d22b2491c24e8d5214668ea3246d1812d24892c4e12a1c08d0683e8081945a0ba2a05afb81e05c0944e4d21f0490e824 10 1023 4 15 10 1023 21 2097151
def cc_11_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a24502281044410a000f047803c01e00d086803401610b0048424012007083801420a0040420010008002081000800400008000 0x13014c00c9e3e04b25f0312e84c00c1e4b80b1f00394fb5ea79ad52ed5a926a546b4ea29a5512d1a886854325aa052b4fa93a7a4852da3e7c91ecee4f5b02725f1359d898ce64a6712433785a9a82b4ca13a610852f03e7f81ecbc0ba5b0531d8228e410c520817103c320128e0a64b2112576892b2349549a4460d2534691f9449489a4260d232289219389402640a0c24e68926934244920220d092268aa92892c1e030082384992484491ca248c4d2452491001490da24844d24124908014 13 8191 6 63 10 1023 21 2097151
def cc_11_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x984521308763a1c2bd5c2e1709c4c1f0f06a341a0d068261209048240b04220100100000 0x2804713f93898c204fc0e2030413e3449ed1e4d013202041188209e5264f0910084691803030c124ea53008278330209d00c1548d272278ba02c05c084e00f227041373509b5284d85426b0a134a389a0a04ce4e26607101820991a24c69326207901020 9 511 3 7 10 1023 21 2097151
def cc_11_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8844221108844220e670365b0d14fa6130984c1f0f071268cc6030110804020100100000 0x29d6b94e350a6d2e534572992a14c05c8dc1046c082964994aa44a111a5284a2932491a8309b4125228d29027147934a381a4680828046946128a2c924660c2690493e230990184640828747913820a15a8508942832a141050 9 511 3 7 10 1023 21 2097151
def cc_11_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2051027073809814c026013009414a024050087a1bd01e80e447203901c80e406c1b601b00d026803401904c8054429040d0001 0x15f2346a09257a091a52495d824ae11a56e092b546880124afd2757890aba4755ca36ad896b3c496b405b2e02508c102ec070680215884cac0220380b1ef03956a40ab0a0556102a925154028a949e042062ae09555046a9c1f54c0caa405cf78225d80f546049f02698c35ec51a9622d2b1068d86a3dc311ae1656b072ad8214ec08a15fe4fafc27b2d9357b8992ea4b8672457d85ebd82d5ea15af00a57704ebb426db8132d90956b846b5822d92112c60856283696c1ad860bac005b5982c3ec1556409aaf04b5102406811542079ee03b1c020 13 8191 6 63 10 1023 21 2097151
def cc_11_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02e29a26098224881f36d1b06c1b06c183601805896058160508c8300c0210711c0431004001000 0xb7d1a5bc492ec49d74242b951d5c88dae125b70125b7416cba095f308940034b6c165b4092080816703cb60183e8132c1059580247c40e5a8902d328169040b409459e0a2cc27965818b54255a211ace07d66832b28173e20897903c348127d0265900b2c70490801c7c01056c8f2c446808134b08265821125c06856824 10 1023 4 15 10 1023 21 2097151
def cc_11_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x853e9aac96432190c852a6530984c260ea702d8f070381c0e04620100482010080080000 0x5be0f2b50596f03c400165fcd12fd4696e84c8e81a5680b2150917d04cbe4225f00b2f70491001ca6d2e5e8132f308942034bc8165e2092e549177a44a451a3e61125d0696102cac4125d68d2ea24974824b9c925cc092e346971024 9 511 3 7 10 1023 21 2097151
def cc_11_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xf42fa03d01e80ec24ea25872428e14509f8cf427613615908c025c129152888834011e08e04586281120868a3401220708284005 0x64c93325251910349881263e0531d4614714cc709e6360637f6b5bdb56de1a76eed0b764bdb8a5adc12b6d694b6a49db4a4dd9d266c892b6248db0a45d5d226a890aa147cfda3dd389ce984c4c225ba492ad2094e8c4a34324da0925cd892334487330bd93852c782563411aff0757e0399781b3f60c65e04d628255580d12605a9b0897603cafc165d60f2be0597503c6a0165d20f2bd0398bb44c591a62a4d2e809943834af0165ce0f1a50597303caec0e6268d3122697284c9ec1a5740b3032614884cbbc1e5720b2e30795c02cb881e56e0730f68987134b84264e40d2b605835120b80260200f2c40596a944ab89242a052d406956814b4c1a558052d206955814c29a8612943082a12485cb441a554052d006954814b3c1a5500530647182938b382247c0d2a702981b44b60a254c4920802966034a940a5960d02102980a4cc00945941123c04952014 13 8191 6 63 10 1023 21 2097151
def cc_11_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0293a42729c2709c252761d0741a35cd43501404892048102401003888618842100400882008002 0xcfd202185033e08084928cf0146724f338031a014acf4a36764fb3a2659b92e408915fa065fc0234c144cd49e6680633006996824ca80a65e0d32c04994814cc09e65e0632d27996018ca89e6520633249998928cb8226560d27004994014c90126420532304990014c909e6460632127990018 10 1023 4 15 10 1023 21 2097151
def cc_11_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360ccf30cc312c4298a4290952328c212841f2695a059160581243ccf01e0701c0340c00300000 0x35f481af140d74206b64a35a051b024ad71236b28fb58465a9929d3490dfc0a5fd0430024c84d1e6ac4a355249a913cd400c6a48d339249a8234ce0926a6d1337469a894c92c9a69e0634d689a12340249a12a0934b499a5244310924be091570504a0242580a66813b310859283ac6c1b6000aa5f04cab81ad1c0b68a533442881213c7f0960128c337251a1120 10 1023 4 15 10 1023 21 2097151
def cc_11_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4bb2e4b36c4af2a96649465094250942057c5f07c1f07c1a55cd344c0b82c0b01d07010c0400000 0x6be8d33f249af234430926ba8d33e249bf3509652e6b88d37d2a19e924df0286b68d109249ad234cf0926b291250469bd138cec926f20e36368905a34ce89a63a11218491baa4cdd1224468f373251b9124a602e6de9336e489b6928db0924da093260918e044a381a3fe9134b251a29249801266a13b320859303ada01b6020aa6004cac01a25c0b3fe91366251b29249a41241690359479b1a30801263fa8f34a251a2124 10 1023 4 15 10 1023 21 2097151
def cc_11_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21ca1e5012809404a0250128088340120010007823b05d80ec07213415a00cc16603301884b055802811400a0050024101c2003 0xe84903a0140e7c103a7350e98973a5250e90573a3150e881439e034e701339b03ce680d39902ce600939701c84c8e2912340dc4e0ce134e50d1393244e1051003044e3c0d2cc13ce3c0620024ce444a390124e3811208028e240d11a03ce240b01314ce2c4f38a134e201102e01882c0f2800340bc0b0b4024e1051383134e0849003014f4917bce452f2cd37c9345f18937c4245f0857bbe152e485378114aef051bba145eac5130213a9844d95912a26049baa05eea016b9d056e5814b9504ee481378d03eb180eb8c0368040cb8702e4500ab8602609c08b8501ee04077603448608d340134 13 8191 6 63 11 2047 22 4194303
def cc_11_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2783a3d0e0f0381c0c9e42e570a9542a132984c2243e180c04220100442001000000000 0x3c1289e0134efc92744053bd099dd84cee11a76e4d3a1069da934b301a7668d11a069d8928ec01475c8d3ad269dcb4eed9a17688f66446bd913d26c9af5212b9e08dd783eeb01ef1c0ba04045c401e0a809752513a0069cf834 9 511 4 15 10 1023 21 2097151
def cc_11_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045022810448204101e88f407a03910c426002c11600b0058024212009003841c00a105002800c206001080800010000000000 0x3df3507bc4a0f74541ee02800324c708478f684a1ec81400304c7ae078f580b1c200e40845e80e8b5001159fda293f935a7e86acf54d39c29a6bf124d6c8492a24915f8120bed2397d6462fa0534e68a48c81457ce282f904e5f1098be005a7b60acf60139ca826bd803e7aa072ef00c9dd018bab03063405c8f4088bf00f06b012772298f4c111e89a23d024479e288e9c111e69223cc1444c6268800111320a23031387940988140c1e41a23c714413424804c1104d8a215a12878a0980ac081dc9a63c3044 13 8191 6 63 11 2047 23 8388607
def cc_11_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0d82b3279044a211088441e8f074b1580c0602914084401e4aa502814068300a0400400 0x1dc030edc187f0d13ff471ff234ff49c7f84d3b6081ef834fe9a67520c3f86a1fba50fd8a87ea143b5060f9b44fcc9c7e44d3b4081470347cd267de4a23f061f70289f1a27d89331d07902020ecc10014d13ea471f4a34ec82019a0d00a299f313c1b4107ca060b1489f194c60416054043e1099d4830 9 511 3 7 10 1023 21 2097151
def cc_11_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0050028013829c04c0a2110438204101e88f407a03d01e80e837403809c00c085e087a03021800c006003001800c0060000c000 0x83a4690700d20d11a13113484869d084d0a0f91ec1e23583627a7044d60c81ebd603506c04060c0703780841603c82a0680bc0b1c100e4122408222810401020709403402882609503c11a0681f38203263e05c904088c180f40c0127082891a517a32a2946234d8c268b1789362e922c5c15a8b02ad15453a290a6bd5145702284c784f92009918212e0dc24514417a2602d44b05688c0a5114119ea822c4303e88407b0d40f16c81d43403686606b0a80d10381942802e84a05b0600b09581541702682804b02c0901681140a01e70203aee40c2031ae40525c8084a100c572010a840105c 13 8191 6 63 11 2047 23 8388607
def cc_11_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8ee0b82c2b02a2a82a0a0a0874d94641906419058d6050940320c024c9024054140501402308002 0x1afa348804d21f83487a4d21e0346a48d21d0345be8d21b934882d3a1f3428768f5ac2358724f61c13586c0f5eb8354200c19102c4840810583c84c0b20a82470607218a408605021784041e4a21682886412a170468580f9c18326440ba1582230c0783801283693214a44024511eb04484e0f21303416809211a343904d2110343804d210034 10 1023 4 15 10 1023 22 4194303
def cc_11_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6eb32782b958a6d22893b5b4ca52a6530984c260ea69341a0d068228e47023020000000 0x8c0d122f9447c61121c83c8360b0389200241321c03c8520b219134826491cb814862092090148600920881485e092080148b6d422d2508b2541e185c85c0920781441e0920701485a0901a0148ae8e22b13877a0d21602481a0516f83c8340b09883c86e0b22a3448a6911dd84486c0f20c82c72e1222803c89e0d22702c89a091d101c80cd71fc0448940f2248348900b2238247080c21db4c888d10ffa447ae1114003484e0b20b024 9 511 3 7 10 1023 22 4194303
def cc_11_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xce16703285940ba45d02e81683ae1d40ea01500a415202901402a0050027052064141d0cd846422e111187843421028410104002 0x48012c8fe0304d44f23e80c48424a90248d1f88f89b11947c1298f624314c0a5c9810c012448f22511e00a23a01a4710248dc0291cc0d23801246d0148e82511cc0a2388944700288dc2511b40a23b11c4751388e4088f840d23781246c0149748b52d915a5a9af4b035a95e6ad2a8d4a051a739234d94e4932989054691eca523a9484732888e25091b49f23592e468d508c6490a4c9014119827b2344ea4609cc8a13890e26d2144d63d09a1b91318ee0bd1ac14a2a8254520497b008ce48105ec01b445035608054994098ad80d09c01680c0891040f21201635f03c8460587200f22001643f02c8440391a0d12339224661447f40890f80f2108161c003c87a0590f00b21000e4642448c6288fb01121d81e41f02c4862607fc1322201e41e02c6a40790740b21d01641c01c 13 8191 6 63 11 2047 23 8388607
def cc_11_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4350d4323c8320c0a8898a4290222755d0651906415448d202a0a028064180330c0300c00300000 0x175a4093a5024e0409344a24c82893c92a4da469308f97223292c4a6489218a80a5ca0215c64f24a0185c68d2401349288d23f93492cd123f24478a5124a93c92606248b4490c9100594413c09247a3891c8d0671347b20d0ae02813a0904f8148f013a3a8428ac0e9ec83660a0a9330262b806a4581606e931c9a3c9124a244124016d023f13890c4c09ea4090650241040 10 1023 4 15 10 1023 22 4194303
def cc_11_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006803208fa6761b909b84d425e32e05700b805c02e0148aa015002801400a00462a108f846852c212107863c00e40310180003 0x97e1125f03497a090018149d65765e15a9de55a769558d6539df14264e4f9221323164b8391229d817a7585d9d413a7484d9d01322304a9ce11a730459c2111cb0429c00fa6e83d9b80f17803a9b60da6c0359a60d10a0329a40ba6682d9980b0a102a99609a630259820901d02298007a5e01d738d124f24490851175a349064d24ea3427a4d24e2349044d1e9b5c9729424da349705424093496e141ce34874ed325a2389668d2591389624d20085c95c8e256a349584e2559347be0d24d23426a4d24ca348fa4d24c3447949123e1449524a254028940d10fa2448f6511340345228d2479389124d1ed03460c0e1338344d20923c84e8ec10a2b83a7b40d98302a946098ae81a14005909a4c7288f247128910490fa3409308e250230 13 8191 6 63 10 1023 22 4194303
def cc_11_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82d5b42a3a82a091a4090213841986419064190641455011344110441102d8b02c0832000800000 0x9be1326f0445080d26782c990091100306560b1230209b41326c8444300f26702c98e0925f01c9ae9010f1409ac1025f04a9aa11a3783e7800c99582e9a8088c781e0e804a6884c9a01126783c99c0d05c02408c080c601c0e60426504c9921126403c98e0d01e02c97a07262a409885002184097a12a618468d80f9df8326500b92282231807a61012 10 1023 4 15 10 1023 22 4194303
def cc_11_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0611af07780ac45602b01580a4251055cca034a1a20d1006c73601a04d006413201414a004431630b005802031000020000000 0x1404d72801a84ff25c9fc4a03605727b82e15f02814404828c0527b8274f10428b2074f700d98401526b0262be0353ec058019ae4f92509f02a13dc1400182e4f545e9808bb468d7a8c9aed1835c9606b3000d568b9a9516351a286a144497a8812ed0f25c6e24b2a5c9568612950b251a124a141057a818aed0215c3b42b23585567e8a94fc1519f42a13d817a7602ecf604e9ea0933bc10a76820c5803a7b606cc1c0a93501315e01a14202ce840d26b8124c50149ca0688780926200a4e40349ac04810c052799a84f22509e22a13c01727181a4d50249860293b81700182a3f80449be0793680d2688164ca0247440811c80f1e081839c04c9bc0793640d2680164c902497e038e84902728a04e404097e09538c11a3901f4e203265c05c91c088c900f075012 13 8191 6 63 11 2047 23 8388607
def cc_11_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xa25a2096663a5855805804c64634603683603602c52c02c02c02c02061a31a00a80a00a00a00a0005000000000000000 0xa4453290944a404f28f934076061ce04c7f01110c03c5080d01e02c1700929895ea605767a95597854a2e14a7c05198593a4de4d8b112a14c49a978569ea1569504e89812a9484675010a9203e5ec0ea9183644c0ca8f02e2900aa8e82609808a8e01e978075d3b5ca2697287250a105728095080cd728925ca1a9428395ca005427c85c8b6121ef0447be0d27c84e9e610a2d83aa2a0d98502a4dc098b081a14a05911b5ca2697289250a0c5727f950a1cd7286b505369728295c9fc5427c05c6120e1360344da0927c04e9e410a2d03a7ba0d98482aa14098b001a14805823b5ca1097283a50a0c57282950 12 4095 5 31 10 1023 22 4194303
def cc_11_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b03606c0d8189710620c41883105854b488500946280500a014014a280500a01402800280000000000000 0x29e9ae53c350a762b94e85414c02e53735ca6c6a14d49729a1280d705ca388bd3ad176041a6d44349a7e68b2a8d054f926d3e249a7248adac9046f0a6d38149a6628a7505069882d5300599ec0ad3ac1467b02352f0458ee07cf080c99981724802232e03c1d804a780224ee05480c6b8e9cd414d92e2232501b02b811c5429711c52d234a582714ac4d1cb81c52824ca4e4894984a292892215028 11 2047 5 31 11 2047 23 8388607
def cc_11_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804306103080820be0df00f807423a01d00d846c03601908c806403201708b025802b055809854c005842801400a00500280005 0xab68d2ada34ab68d2aeb44ab8912ad234ab0932aba440460a061824aaad12a72340064d2aa034aa4532a89440360604b014a9e912a7234006492a6824a940f08002ca94492a5a34a92132a40440120f00e02cb56d7ad3b52b48d2ad1346b4097ace252b3092acaa46aa68f6a623ab268dac8a35b028d2c015eafc56ab9956ad854ab214eabe52aaf146ab250aab13eaa64f6a812ea984b5a603d4e20d4f002d150094cd01da8e066a3015028046a1a5ca84942a095ca805420085c 13 8191 6 63 10 1023 22 4194303
def cc_11_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xf1f0e9e8e8e8e8d3d0d0c9979090909090906660606052504948252020202004 0x2bfa34af2492bca40af0502ba840aea492beb5caf8d42bda50af4542bb924aec172ba050ae4532b8944ae04f2b792cadc062b6814ad24a2b3828ace492b5a38ad44e2b4124acc0e2b2834ac64f2b112cac2062b0014 8 255 3 7 10 1023 22 4194303
def cc_11_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0280912409024081200801c4701b16c1a1681a0681735c152505405012248120409003880e00000 0xb3e912cf234af4492ce824b36d12cd234ad4492cc824b14912cba38b2c532ae130b284f2c913cb1e8d2bc124b1c092b4924b18092ad920b124f2c4018b0c8d2c2824b068d080124b2093ac6a42b168eac5236afe52abb946ad04faad132b0e4bac212db040b455025a960640c011 10 1023 4 15 10 1023 22 4194303
def cc_11_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x90048022090c18604301f88fc07e03b11d80ec06e23701b02c4562010848003821c00e007002841400a003081800420200004000 0xb808e2df940b7c4e2de838ab6482ddb44b74932dc93cab4482db94c0064f2a712cb6c062da14c0064f2a712cb66062c1920b62d32d83440208d062134b04482f6b5ebd8d6af2b56bc0d4aedb4ebb0d2aebb46bacd0aea25ab9e95ae5a4eb9090ad923eaa08f6e315ab8255ade14eb7050ada93eaac4f6da92eb644a6c9922b22486c0920b5e0f47d83917c0d6d70316180a5250212c60643c011b20932d6144b54d12d4a34af64d2d4034b2e912d3234ad64d2d2834b14912cda38b46532ae930b20932d0944 13 8191 6 63 10 1023 22 4194303
def cc_11_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8844220f4783a58aab542a134984c261307c3c1e0f05c289406830110804020100100000 0xbbe8d2ef134bba0e2ee034b18082e7234b164c2e0124bb40a2ec824b948c2dd930b14482eaa3cafe482e9b50ba4942e8950ba0142e7238b74502e6938b980e2ad920b94d12e4a3cb7e532ad120b8e4f2bf920b8ad42e2250b86542e1050 9 511 3 7 10 1023 22 4194303
def cc_11_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xac14e22701380942470e3811c08e0440e2010828404202004e082140f047803c01e00f007803c01e00918480201100070400e000 0xbfe8d073824c0c93b01a42c028eb00236bfc4b6d992569e0b474825bf8132fd844a9a0b00d81c048480b28280f6082fba40bec50194840be84a190028be24f010818bf052afa946be64faf9132be04baa69222ca065a3811caed7b29b52ca0d2b27b46c9c96b25256c8e93b22a42c848fb1fa3db648d6a6232c7c57b1c95ac7055b19952c6253b1814dc465331014ac3c51b0e945c2051306942c184dad9135c164baa612d69c0f5398352c80a43d0213600770401ac0e066fe818bf405afc815bde0500d011b20482f5b5cbd4d42f4a5cbd0572f385cbcc142c7920b1c082f224cbc6912e9234b1a4c2e2124bc40a2f0824 13 8191 6 63 10 1023 22 4194303
def cc_11_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x94e14842108421078de0781c2701c0701a24a120480e4344c1300c02105314050140230800200000 0xac45030a93cc3e4c2a914ca9e4b304818bf60530da40c345030c840c2e4a30b028c264f309018c3852b0c146c2a4fb0a132c224baa79222cc0643e011aa4532b512cc1e06307014a9c482a7234c1453304944b664d04b01469e4f13a1340100d302a34c0849079824c0449078024 10 1023 4 15 10 1023 22 4194303
def cc_11_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x9465094250942057c5f07c1f07c1a5681734d1304c1304c10340100388e0380e0308481004001000 0xade5231e94cc78512bd12cc760631d014bd29731b94cc6c512e9134c6a0631a014c5092319244bbe8d2a8944b684d305018bf805317234c5a49316024c5449314824c4c8d312824c5e93b15a42c508eb13a36c484b6da1256a20b53a825aa2512e7134c4406310814 10 1023 4 15 10 1023 22 4194303
def cc_11_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07c0fe01e82f4072225511c38a1430a084ec6721370990ab84561a9093849423e31d08d845852c012108043821228708284005 0x32fa403205032f04030e4a32e028cc092b2ea46cb68fb2d23261c4a4da121c800a6aa021d5ed6b55b56d50d3b53b42d4c97b50a5ad4095b4da52d3493b4ca4dd2e9334a24ad2491b48a45d0e91342242c168faa9a3dd0457b3d152ce852b38946c844eb1f939b6a4daa9931b6a49b0612561a0e5260311840b73702acda0a732828cc409b30825cb2090710213c207455815bd25131793cc0c0631713cc0a0631693cc080631603c1e60b32b344caa8d31594cbaa4d32a034c060631513cc040631483c1e00b329234c50532e4934ca20d300818c8c8c2ef94cc644f300018c38912b7924bf00930d934bee0530d134bec0530c93465205326b50c98942d095cc304d325850bea0530b934be80530b13464005324a38c2a512cb134c900e2f9814c8cd130fa44ac4492f9024c264d2f8814c244d010814c8893308944b2849321828be00531313cbfe0631283c1ce0b320b44c48532c9134c800d2ff018 13 8191 6 63 10 1023 22 4194303
def cc_11_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0322c8302a9a82a0262982427d5f07c1b46c1b05d1435014050113440f23c0781c0700d00300000 0xcfc4f335018cf84f155818d029333f944cfa4d2e3924cd20a33d814cf04933b014cf04f334018cec4f154018cf29333b934b7249333828cea05339a30bbc5333913cccc0633824ccde912db124186090f112c15849056824cd64d335124556053341245500533614ecd250b3393accc4db2192ab6c498f101d5460573214ccc6512aa13c0464b008a3061c0e126830 10 1023 4 15 10 1023 22 4194303
def cc_11_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0380e0335c0ec4b0248902408120074d94641906419058d6058142500c8300c02108014c2308002 0xd3e9334f244b884934e828d380933c948ce4512ef134aae912db924ce00a332024d0653b40942cf24eb4c136c884aadb9263c607457015aae912e0124d2c0a34a824ac690344a3cd268c2ac24caaa8f337828cc609347a40d1c50346840d164a345028d2092b46246d128fb44232c824a6aa92161e0a527021ab0932b5a3cd0c0a342824bd05134193ccd806340134cfc4933e014d004f335818 10 1023 4 15 10 1023 22 4194303
def cc_11_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205416a01404a0050028013049414a02483240882c4011c28033c11c08d04506241100858a1c40c086003001800c00114002000 0x55824cd822895884a35f8146be024ac62797384d01700c09f014d74489ae48d0018926b8024262079ad40b35a89a6b6244016099ad00f35981a02f02cdfa8bdbe514b7b1a6ef4345de44bdbb894b61126eb724add848dba89176d92264523ab7046db6857b6c0ad6cd156d8c2a5b1453b610a6ebd13ec1a275af04daac8996bb12ed6e25b240135f10229e402d15e04a6e40775900ceb101504e023a40d12b811a660034d1e46997c0934711a65e024d1a468640093571a85ac25cd18469ab45435602865d024d164699700934511a187024d1248968c8d35509c6a9038cb6049a4cd12b191a673144cb40695c0923529266a4244af6479a8c0a3510125e815c 13 8191 6 63 11 2047 23 8388607
def cc_11_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8ae0b09ee781e0745d0741c1701c07019364190605174411044110441102d8741c0700d01204001 0xdc08d36f834dba8d098934dd2d3b73342dc88f6dda35db252b68946dc24fb6f13dd824baae122db80f458835d6c06415811db291369134da690369140d9e10367934daed436b25cdaa9436a150da24d36805cd9c1436614cd964f365134d924b364018d8e052b5a38bbe8d01b03819a0d362344d7491001944d861130993cd8006360134 10 1023 4 15 10 1023 22 4194303
def cc_11_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8bcb8b89c987c786a6868684c484140393838382320121010020000 0x374a4cdfc5137e344df69136b944df41137c244b748d2ac144dee112dda44c8c8e37a94caba4c374b4cde651378a44de08d36a124dde0937694cdd653374234da64d373834c264d372834dc64a371028 8 255 3 7 10 1023 22 4194303
def cc_11_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023811c08624302102f457a03d01e80e447203511a80cc26603301980cc05e22f01780ac45602b013889c04c0a115080021 0x1c78d438e92871c150e360a1b940c2a89a26e4140bbc269c640e38c01a55124cb2e261c544a38a0145ca344e244999cc4f2ae09071014cdb2261c38d438692870c150e160a000c9335d11e709128e1005000c5338309e6ba12ce0a031b74480091a2703248e044883385136e09872e45ee5a8b5c9915b90a2971f35ae346adc10d3b5d9a6f1724dd2849375c9178b120f13239e22463c3c56b850ab70714ed8a29bc1c4fb8209ceec132dd4263b6c4c338897595122e0209a4ac12464022f000418ba072f100c4b380c87d011 13 8191 6 63 11 2047 23 8388607
def cc_11_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802b053889c04e025091c38e047023811038804209d104a8220910088044022011008804401630b00502280120821c100002 0xe7a4684680d3a21a7741342e7e47bcf88d79e09ef0513592607a47c0d79d01e739034d700580b80701b890169028100041cd49039a0a046d040e642500d00a39b0a5733146e6227dae04cb3a8975991222d203322c047c122f77e452ef669bde8d17bc92d775256ee449ddbc93782122eb7242ce847d6608cbb70af76915aed02add8c54bb10a3704145ec027dd7c4f7aa89e62013aea826dd4c4d7a509a55f132e9225dadc4b649026be40452d00521fc084e680ef4601ae8a033cec0639c00b737015e600280b40477489872c35ce564b9ca8943948ae72805ce4e0a1ba04c37381871e344e4a471c908d3730a070e134e46071c880d3901a66d9130 13 8191 6 63 11 2047 23 8388607
def cc_11_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300c02d3b42d0acab0a4a1878da4681a0681a05cd7054950360c1300c021053140501402308002 0xd1e8d3ae934eb80d3ad134eb20d313234eae0d3af34eeb6d0bac23dd108d7ab13de0c4d64a83d7cc0d6b5130cee4b2cd120ac64f35c92ce8e0639c814ea2903a8140e9e102b4928e9a0a3a914ae9c51ba613ed724cb3b92ee96488b50191020475d244e0a513a413ce8e4d04f814926531f2944014113a1a34e844d093034e804d08f034 10 1023 4 15 10 1023 22 4194303
def cc_11_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x85a027c9cd6b1936097258936489123b4da328a52649826098260751a4681a0681a0450e43808c04 0xf02d13c0244e40513ad93cefe113a0818eb44b3a001823c0f3ac82cefa91389144eb04f3be044e7e062cda30aae533b093ce7c063a9234d924939b024ea24939a814ea04939a014e9e49236814ef0d43bba50de6573a7124eec14399814ad249399014e9a4901a014ee88e376934e98493b9838e620531313ce7a0608d03ceae0b3b8b44dd6513ab13cee01139e018d92523b693ced84d36a12ced6063b5014e58d738f144ece4f3b3134eca063b2014d744c3ac34cec2d12aba44e0c512e7134e900639d014 10 1023 3 7 10 1023 22 4194303
def cc_11_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xc216102f857c0ba1571ab815c0a62500e801400a004d0e2911408a04111f06f807c03e01d86ec072139018902680c18408104002 0x1e7c4a3c981479d128f24051e6c4a2080147a0238f3c289c404d3ce092791038f34029e608e3cb91a70813419a0687984b0598920b4024f26269e484920800a79414ef22285dcc4eb8409b64812ab7a24c7980760600aec324c06c479e3c4a3c70920133408be090f1c100ca12078a140f120805ec4f3c380c78b34af1068d17c8e4e8918f86139f0a263dc00e761818fc645af848adf04d7bde1ad7bb356f6c6a5d24d3b611a6fb3249f6448376c8f7d891d7b0239f5c471eb48dbd591afa3234d08463e8457bcc8a977214aede293c1c51b610a0f07136ec426b91c4aade09345e04978c0823300f7cb01d795039f20071e340dbc601af840342280627940745900af2c144ebc279d100634789e743018eba259d080609301e75c02c 13 8191 6 63 11 2047 23 8388607
def cc_11_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x821041e2bb1760ec1d83b06cad09912d552895111a20350590b01332604c098103200400710680c00cc01800 0x36bb4cf808e3dfa34f7c0e3de834e52573dd238f728d387134f700e3db834f4c8d3c3834f4a8d0bd834f48d137aa44f6a4a3c3044f680a3d6344aa4912df934f0a112efa34e124d3cc038f1e0d324938b7c4d2e0124f4453bd0142ee84eb84936c924abd79263ce0745a815ad69336223cf2e0a3c7024aa4d03d2238f588c317240f52503d4040f4c4a3d2828f5492bd3a46f488fb13a32ee24a7621218c00a5e4021e52913d1128f280a3cf934f3a493cd814 11 2047 4 15 10 1023 22 4194303
def cc_11_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6453029814c09e24f027813c09e04a165012809404a02501280883410e0810408203e0db104261a18b084841c20230004000000 0x3ed94afc051bce13ede04cb3e92efbe488b6819108047ee144fb64d001924f98053ec94cfb0513eb93cfac4d051814fa4133e8844fa00f3e7834f980b01d81c08e480b6028106083e5a40f9450021840f9852be4946f344fb77932cf64bace9222d80667d811fec977ed25aff495bfc255f3293b77242cf48face232fee57bfb15dfea53bfa14dfe6533b194afe451bf8945fd851363142fd64fbf413dfce4f31993afcc4dbf1935fbc4d2b6132fba4bbed12d2d60a4410213a8077ea81afa8067e9818f9c05be6815f900501d011d98d13d5244f1611317234f140d3d4a34f120d3d42343280d37f35cf8a943d3a34f88543e1850f100d366348 13 8191 6 63 10 1023 22 4194303
def cc_11_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4f63d8333b1ec0ac6b0a86a09565088dc6701c064d904611044110314c024c90240360c03000c00 0xda64d3f1124f96053f8134af0493e5014fde4d3f0924086053ff350ffa943fe15cfdc4d3f0124ff6143e4814ff257001954e3c513f513cfca4d3ec818fa40536a140f3c4f378930d98533f493cfc84d3ee12cfb0063e8814da6903f8140fde103ee14afdc51bcf13efda4cb3f92eb3e488b701910a047f514cfd2512e9134fae063e8014af44c33e92cb3c483f294cfc8512b813cfb64b3eb018f9e053f1240af0503f0840 10 1023 4 15 10 1023 22 4194303
def cc_11_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xae45702b81485a405202901480983490e4810488204101e88f017803c01e00f006e2b701b80dc06e03701b80c465c1ae01310026 0x81214e7fe14277813a81f13664d12a5c51261eb01d0ba01557b35c81d25c81c25080c05c80505081835c8173505e925c81115c80b05c80405064c1385c31345c412481114e7fd14277713a70c13664c12a8141261ea01d0b901500335c81225081115080105000315c04645c80e25c80d25080c15c80b15080735c80635080525c80425080115c0d705c1e912c0b71240b802480114e7fb14277613a70b13664b12a5c21261e901d4c201580f45e7dd45d82435e82335d82235c7bc35972635582135282035181e35081b25e81a25d81925c6a12595e525581625281525181325081015e7f715d81014e80f1497fa1427f814177513a70a13664a12a5c112680a05e80905d80805c1480590d60558030528020518000501e801d0b6015 13 8191 6 63 11 2047 24 16777215
def cc_11_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80be58ba8818617a67a07a07a07a07057007007007007006656605a65a05a05a05a05055001da125120120066003000 0x84134c84034083f24c83e2400d814c82c45e7f645d72e34d84e3498493457b63415ed24d84824984324569b24183b15a83a1598101567f61518101468391457a113e6f213268212e5a01220de04d84204983d04514204116f0190860117fc1447f915472c35c6d73505e925c57b2500d705c0460508382388372346c913883603883503483224c83124456f12883002882f0246cc14c71e14457013c5d213403b0180a301482b04c82a04482903c82803403c02c83b25e83a25d80f2557da25277924a70f24664e23a5c623683915680f15583414e76914a8331466d814282e13e63913a82d13657e13282c12e7da12d1ec02d0bb0251da01d82701982601504c0116d735c81d25c81825080e05c80705072c35c81c25c81725081215c80d05c80605077814870d14470e134 12 4095 5 31 11 2047 24 16777215
def cc_11_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0fc0ec4e42e40e01e00cc5cc0c42c40c01c00ac5ac02a1280280280280280145140140140140140005000000000000 0x85f34400323485e13485d03462613c85a01885a23485b34455214c56313c8590188580142df03c85402c8542348553441f404c20b03c85302c85202489745e89345289135e88d35286134d85c34a88b34688934587a34487925e87725a86c25686525286424e86124d86023e85c23d7b214d7111456a713d5c813568412d8571298561255591214a604d3eb04537703d27a03535402d85102985002520102184d25c84c25072915c84b05c84a05084735c8463505e815c84505c844050 12 4095 6 63 11 2047 24 16777215
def cc_11_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xc42f2bc2d27f9f07c1e1781e0781b36c1b0685a06819149d204812048120480c6210802004401000 0x31323487e0685be8d21f09a44434e8856850f092a1cd2344123e87f47b0fa4f57289ac2d92955d2430f60f49f01ac2a8292050430f0d121d12043894086e0810e28d21b91a43b3508754a10e68d21c8ae43815086f0b90da1421ad2643523c8692510d049219c1443302456a270bbc4d08401c14703485f68800691218ca2431044562250b8049082014134824 10 1023 4 15 10 1023 23 8388607
def cc_11_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f00ec1d85d805615404c24c04c04c03c43c03423403403402442402012001c11c01c01c0103100100082080080002 0x87c1201ff34429124487b23089d14889c1448c345e8c245a8bb4568b64528b435a8af3568a234e86034d8ad25a8a82568a524e86424d8a523e8a223988b23288923187a23089f14d6201495d714589e14177a1396f413164f1295a212189b04d2d904928904589a0414610393c903131002924f02188834c89824489634487624489514489404488834c89224489034487523488f13488e03488c24c88a24c874234887134886034884128883028881134880034 12 4095 6 63 11 2047 24 16777215
def cc_11_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4522911e8c44621096bb4184c06030180a450249209048240e87038150a0501a0c05205 0x460b5c8c04b917e5722f8a845e85c8bc0a110e4c221898459b448854811588d22e89c45c9348b807116e0d22d5a643c2308b36a11649422c4a84580508ae4990f08c22b1a8455a508aa2a115214000d2642fa3c8a725114c0a000d2642fa3c8a42511460a21f8902abb445df4890fa8c228424450044 9 511 3 7 10 1023 23 8388607
def cc_11_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61db02c85448a2051026892839404a025011c38e04509e90f407a03911b06d806c03601986cc062129200d00010000000000000 0x8e024079d1408df0405691288dd0288e124a8de2468dc23e85e2326521297af1213130292530218a32448da1288d91242690244a814c3ee1441f30448d52348d41342d40348d21342cc0348d634e8d33428d123d8a32357b413d7141354a803d2cd03585d13c20812c8cf0188ce0142132303120382520308ca2404711408c904020f1288c70288cb24a8c82468c623e85d2323121294a31216510295a502190a45e90645290535a9013568fe34e8fb34d8a234585c3428fa25e8f525a8f42568ef2528ee2468a22458ed23e85c23d7b314d7131456501395a413169412d8ec12a8eb1298e41288e31268e21258db12455f1214a704d3ed04531103925103136402d8d802a8d70298d00288cd0268cc0258c5024207021888230 13 8191 6 63 11 2047 24 16777215
def cc_11_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9702b8a95a0680a0280a02358862088220881d5705b15d1435014050113440f21e03400c0000000 0x11188d24009c46e1248ff07118c09184c9e4690182cc2791cc0622292247e9448e52511f8112344144352488754791f24a23e09247b8288f6049182d722cd224799288f22491e20a23c01242fa3085f6891489117009246d0288cf048f6a931c55222a89448e9468c364d23a01a3099348e60691d4d3a39da1472a3d8a446af6a4f58509aa5483d3ef06b0bc4f15889646c8188ce028ad68c19489c2d3130 10 1023 4 15 10 1023 23 8388607
def cc_11_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc46e03701a84ce1e7033819c0c81dc22e01700b02550ea81540aa0520e5108a83e19d08d84642263100c7043021410418104002 0x92234a91f34677d2396982318fd1398631314640393cd0318a623491d13891c13428e03437913c27e13428003491823491712443002491924e9162428ff23a8a62366a912d5cc12537902d42b02586224c21023c9140289130242003404630483cc04033024090f14090e04091034a90d3464632393682318fc13986213177c0396f703194145a93d45693c35e93735a9363569313528ed34e86134d93025e92c2528fe24a8fb2498a52468612418a52368ee23577b1496f61415db13d92b13a92a13992513892413692313591e13460d1316a812d5cb1254620493cb04128d03d91b03a91a03991503891203691103590c0342c603137802d27d0258c12448ea1288d60288e91288d502861b13c8d40182d413c8e80189093448b52449081448e71289070448d302886a2348e11348cb0348e01248ca02479d1248c90248df12447102490435089225c9031508de1249020508c80245691248c70248dd12420f024 13 8191 6 63 11 2047 24 16777215
def cc_11_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4b76d8760d8360d8315c0700c0300c02b5a0e6290a227198454d505415048ca8190330c0300c003 0x12404d0cc01a44c35c9404a127e54247c9a49f05090d0690d6d221d9a649d93893a2692720e24e01a46025c8ac46926a4e24d09a4998389320691809124a49448c8289282512300a1d409448b82843025124e0a24bd2245723492627125c4924581c4968248a7468bbc4d24741c48a0346aa478b9a8d17389a49423475024924e0924a52749324290047514e8d9aa896ba592537a05a4fe09618d262b523c91c051226091561a03be9486f8280d00902484a0490040 10 1023 4 15 10 1023 23 8388607
def cc_11_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02d01506a21d1028814409c1c6223011808c0460208b04082041020810408203b19c06e007003801a86b480f3040c104002 0x2574a64ae144959278ade4b25440c4a501457b460caa4e16a4984ac2405782812ae102565254ab24692e47d11e8c995494c0a1213160524ac086551264a9a449522512a24909b4124a694c94c28928e4f0854964a581894a0284468c0c541c12a83094648043c502514204a3a4a94448d25a8fa2391918a92950a242ca80a56a010cb835d9636b52e8d5a5c9aac9634e88d6852e297a5c12ecb7a4e96e49b2da9323bd254b624696b48b2cc912195214b2a3e96347aca64e569c98b4d92d9602552be4a6578944ad92695a24b2aa4915b09098a0392540626d60b6540154a782994e05129209a52012ca18242140430d6d12488a248804492126921e0d1a009a487034 13 8191 6 63 10 1023 23 8388607
def cc_11_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60651b107880b443499886c405c1ab0d20e900460a3011028803a29d00d06506280140088644012409004801440a0050000a000 0x98135c98035097b25c97f15c97e15029805c37c13c28213428403497b24e97524290223a8a92366ac12d5d012537c02d4d402599445e96545d99d35e99c35d99b35c9373598bb35599a35299935199735099525e97125d99524e99424997424297224190123a8a823699115e99015d98f15c6391595e515598c15298b1519891506ab12d5cf12598405e98305d98205c2f605929705597d05297c05197a05037b02d28102587423495812494602496a23457812494502496923495712421e02497835097725c96823497615095612497505094402497325c0032548b324496212895d12495402894d02487524092f23c89023086b24c96423c96112895c12495302894c02487424096a14096904096424a96824692f23e9672326561295aa12131702925702196424400323495912494702496224c9612445c412495202894b024 13 8191 6 63 11 2047 24 16777215
def cc_11_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb589710620acd40e80408800e11b0b606c0b15602c0580b01031a33402a0500a01402800280000000000000 0x9b435e9b335d99435596335290534a8ad3469b22569942559ad24e8f524a9ac2468772429ab23e96323d6af13d5d41356a112d9a61299a512557e12137f03d28603537102d9a002999f02522602187635c99315c98e15098805c9810508c135c99625c99215c98d15098705c9800509042488ab2448ac23499624e97824290423a9982366ae12d5d312537e02d28502500335c99625098a15097b05000325c57a45c99325c99225098605c97f05098e35c98d35098a25c5e815c98505c97e0506ad23c5d12345d213498a24e97624290323a8aa2366ad12d7df12537d02d28302522045c98825c98725098605c985050 11 2047 5 31 11 2047 24 16777215
def cc_11_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208207857807807807807806e53ba3813612a62a02a02a02a02052001461401401401400a50a00a00a00a00a0005000 0x9c034c9bf3405e924c9be04c9bd0409ba34c9b934029b24c9b814c9b71409ab45e97045d8c334d9c73499c23459313419b425a9b32599952569702519952469b224593023e8912325ed14d9c11499bc1456331416571295ab12129f04d9bb0499b60452f00413180292580219772449732548c135c8763505e815c57a15029805c22005086a2389b11389b01349af0389ae03486b24c8b324456f1285c412421502826d0249aa14c9a914457013c9a80189a70149a404c9a304421803c9a202c9a1024 12 4095 5 31 11 2047 24 16777215
def cc_11_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f0260710888044022011007e2bf01f80fc07e03f01f80e466c1b601b00d80661ab202cc1400a005002801400028000000000 0x6d32409de1409dd0409df34a9dc34678023981f2319081398951314670393d00319da2389d92349d81389d71343df0349cd24c39723c9d31289d21249d10289d00243a73404660483cf0403a12409cc1409cb0409cd34a9ca34646623951523190713989413177f0396fa0319f545d9f345a9f94569f74559f635e9f535d9f434e9f334d90624989324193123d9f223a9f12399f02389ef2369ee2359e923486523177e1496f91417b613d9e613a9e51399e41389e11369e01359db1346c61314650493ce0414aa03d9d603a9d50399d40389cf0369ce0359c90343960318c025c9c615c9c51509c405c9c3050 13 8191 6 63 11 2047 24 16777215
def cc_11_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xf66f40e83dc3d03b47b40b01b00ac1ac09c48858808807066436406406405833883803802452402402402400c6003000 0xa2045e9f445da2135e9f635da2134ea203499f93429f7341a1f25ea1e25da1d25c8f52598bb255a1c252a1b251a1925093d23d8af235a1615ea1515da1415c769159726155a11152a10151a0e1507c213d71a135a0905ea0805da0705c44c059400055a02052a010519ff0504b603d3f40358742349de1349cc0349ec2346d31349cb0349eb2349dd1343a10349fd35c9fc2509ea2349fb1509dc1349fa0509ca0349f835c0033540033449ed2349df1349cd0348ac2349e81389e31349da0389d30349ed24c86a23c9e71289e21249d90289d20248763409092488962408742409ec1409eb0409ed34a9ea3469092399982317811396fc1314680393d10319e82389e723470e1349d80389d10349df24c6c923c9e31289e21249d70289d00246d73407801486fb140 12 4095 6 63 11 2047 24 16777215
def cc_11_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43d0ddb43d02c8b02c09d6709c2709c21678de05a16058160581154411044110441102d88320008 0xa1a35c8c025ca1715ca12150a0c05ca0505094034c8b23448b3244a1a34e9fc34294023d9672357c513d71d1354b903d3f70356d445ca1815ca17150a0b05ca04050a0f35ca1325ca1225072915ca0a05ca030507c424c71c24471e144a0f34e9fb34293f23d8b12357c413d7ed1354b803d3f60353a245ca0d15ca0c150a0b05ca0a050a0035ca0625ca05250a0415ca0315040105c4b714c3f51443f8044a0034e9fa34293e23d8b02357c313d71b1354b703d4e2035 10 1023 4 15 11 2047 24 16777215
def cc_11_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xc00c00c00c00b6583a8017e17266666606606606605c55c05c05c05c05c052552052052052052048548015a0c40a1005 0x40634ca3e24ca3d240a3c14ca3b140a3545e9f545da3835aa37359a213569f5351a21346a363458c324da4b249a462458ef24190a23989723172e14da45149a401457631417821396fd13140804da3f049a3a0454460414690393d20319fd3449f83548c025c87525072915c6d415040105c3a205086a2388ac2346c913870e1343970383df03486b24ca34128a33124a32028a310246cc14ca2e13ca2d134a2c018a2b01439c04ca2803ca27034a2602ca25024a3845ea3745da204559f3452a36356a20355a3534e9f334d94124d8b424593723da30239a2f2358772317c614d71f1457bc13da2a139a291356d81314ba04d3f90454b003da24039a230353a803100335ca1a250a0f150a0005000335c87545ca1815ca13150a0d05ca06050 12 4095 5 31 11 2047 24 16777215
def cc_11_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x50a1428505aa142850a0280 0x2305a652514ca4928149013291c2039634ca4449948690290826520840 7 127 3 7 10 1023 23 8388607
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_11_82 (Nat.sub p 2624)) (cc_11_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_11_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_11_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_11_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_11_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_11_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_11_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_11_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_11_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_11_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_11_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_11_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_11_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_11_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_11_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_11_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_11_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_11_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_11_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_11_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_11_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_11_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_11_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_11_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_11_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_11_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_11_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_11_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_11_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_11_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_11_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_11_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_11_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_11_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_11_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_11_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_11_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_11_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_11_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_11_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_11_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_11_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_11_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_11_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_11_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_11_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_11_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_11_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_11_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_11_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_11_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_11_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_11_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_11_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_11_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_11_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_11_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_11_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_11_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_11_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_11_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_11_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_11_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_11_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_11_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_11_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_11_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_11_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_11_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_11_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_11_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_11_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_11_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_11_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_11_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_11_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_11_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_11_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_11_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_11_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa3a49348e53291ca052384ca470814749168e8a4d20a4ca414814821329042051d145a3a0934769328ed2051d94ca3b281474114005a7d11c5ea238bb446d5a88da7518928a312494620a28c412511a39a2346b4564f28ac9a515818a2b0294464e688c9ad1283ca2506944a0b289412511839a2306a002d2e7fda74ffb499ff4bd3fe9767fd2e4ffa529ff4a3434d3a7fd2850b95ca172a13fe57a7fcaecff95ca124b94249427fca94ff951a0f69d3fe542828ae505150a0a0b94141427fc2f4ff85d9ff0b940697280d2850195ca032a13fe14a7fc28d0034e9ff0a0002d1e7e9ae4fd2509fa2a13f41427262b4fc35c9c98ab392d7a725aece4b4e9c969b3928ea7251cce4a389c946d3928d67a9a54f59409eb0813d4d1a7251a4f3a389e74693924ea7249cce49389e22513c44927249b4e49359dc6953ba502774204ee3469c92693ae8e275d1a4eb9389d72693920ea7241cce48389d02513a0492740144e80249c906d3920d6729a54e59409cb081394d1a7241a000b439b669338657270ca84e185c9c30a136cd166d8a4cdeb4c9bd68137a1326f4204db1459b609336ed326dda04db94c9b728136c11400527ccfb5e99f6bb33e95a6b89c4d71349ae07135c0d267d274cfa4699f47d34e53269ca24d38189a702933e4a667c92cd084c9a10893420b2684124cf82999f04a00292e5e9af4bd35d97a6b92f4d4a5e9a8ccc23697a6a132c9425e9274bd2499924b93249425e8af4bd15d97a2b931ad72635a84bd15297a2a331493a5e8a84c2a5c9854a130a172614284bd05e97a0bb2f41725f9ae4bf35097e2b92fc5425e8294bd05197b49d2f414000523cbab509754b92ea5425d4284a1b569734b9286d5650d2f4a1a5d94349d28693650d264a1a4694348b2d25025a4204b3a4696746528691250d1f4b224494347b2c2932585224a192a9432532864a2570a64ae14494324d286496559254aba409570812ac91a50c924a8a4c9514892a24a2544924a182a9430532860a2528a64a514494a03129405250c134a182594449528a902514204a224694304800290e4322d49f25093e2a127c1424322b48635e9382712704d24e01c49c03490c6b5218d5a4c89c4991349320712640d2431a948625e92d48925a4924b41248625290c2752184e649927493a3492704924c90a4309c48613690c26b23ed2a480a049004091f68d2184d24709c48e13490c0752180e64592748ba3491724922c90a4301c4898289130492180da4301ac86b4a90e28121c102435a348603400147f18b17a41da248394490708918b14a315ad4813509022a1204142315ab47f9388ff07118ad3a3f0a247e0448c569b18a97a3d89447b1248f60511ec0923152d462a568f02511e04923c0144780248c54a518a91a3151f46292a8c52531cad3a3a11a4740348e56851cc0d23951ec629288c524d18a4963712546fa408df0811b891a3741446e23e8c52491b24a23649246282a8c50531a2d3a3511a46a1348d16851a44d23451ec628288ce03119c052314134628258c6495192902324204632468c705118c8fa31412000a3b89a8bd13516a2f1ae45e25c8bc2b91785422f02e45e05089a8ad16e4e22dc9a45b8388b706913514a2d5a644d35a8b06a11609422c0a845805089a6ad15c9322692d454b508a94a11525422a42844d2568a625114c0a22691f4519288a30511348e62802445004489a29b134506270a444e14489a09b1341040051bc4c2448508bd128d12250a244a0448508a5124912141af44734488e26911c0d2141a944624c85068d114932141a2c3db4e88626910c0d21eda14419288830510f68fa2009a44003487b47b0fc0d21ec9ec3e13487b07b0a0d121412f43c3448504b50dad421b52843a24086d4690da5721c51a43695086d0b90dc8d21b4284282568664990cc8f2198944331248660510cc0921412942824e8622890c411214126c2823e85d6890ba4d21741a42823d8586890b48d21600c42c0148502530a0496149a242a2348520590a409214014c2802500146707ad261292e42525084a0b90941420f5a2c1ea498446b9088d421102e42205083d48b07a1260f9a641f34083e49907c9020f42280094f8264bd04c976098ab41aa3883546906a0e20d41a41314e82628d05e9320bd2241782882f04904c4fa0989b41312e8280990501120a01e41403482603304c054004a5c0035e8006bb000d72001a940035181f26d000d420712e40e2508004bd0009760012e40bb5c8176a100094a00128c0a1268004a1022942044a840014e80029301697202d2840595c80b2a100017a0002ec0005c8046b9008d420112e4022508000a5000146004a740005000128eff6d41fed283fd95c7fb0a0f90959fe4ae3e42557c82bcf90575f20a73e414d7c8298f90519f20a2bf79407ef080fda519fb4993e41447c827cfd2531fa4a23e413d7c8278f904d9f90a63f21447c826afc2901f84203ef9467df244f904d1f20973ed9447db268f904b5f58a63eb1447d6278fac4d1f200d3e40197c8030f9e131f3c223e783c7cf068f90059f200abe494a7ca480f94501f24a33e4014001286f09169f0d283e19507c30a0f09159e11af3dea387bd468f7a0e1ef41a3c235a7846acf6e8e1edd1a3db8387b7068f08d49ed0943da028784492f08905e111d3c22397af24cf088e1e111b3d623078446af48929ea0a03d40407a448cf4a4a1e94143d223e784468f444a1e10af3cd23879f250f34511e74943cd12479b250f34051e10a93cba38797468f080e9e101cbc894e792268f24491e44a13c203878e250f1c491e101b3c2035785694f12501e24203c2b46787030f0a4e5e1498bc203400127ee61179dfda23bfa4477f088e61149df1223be04473069ae60d15cc12d3bb3507764a0eec141cc12b3b9a38773070e60939dc1a23b804473049ae60579da89e3b513476a030ed4051cc0ad398156764278ec84d1d900c3b20147302a4e60519d85a239813e73027aeacd39d709a3ae034756684eb24d1d641a3ab23d757068eac4f5cc09e39813673026ae96529d3d203a794074f080e96519d34143a593e74b244e604d1cc0973a393c747268e60069cc00cb9e34e742468e844d1cf1a13a013473c47ae788d5cf51a39e13d730030e720f1ce41a39801673002ae62529cd12039a14073128ce644a1cc49f398014001276e01179c022d393b5c7274b8e4e941c9cae39385c7270a0e01159c891c391234722070e440d1c022939034c7006b4e36d41c6d2838d95071b0a0e00d59c601c38c03470049ae00905c509438a028700472e24931c0118b8814c7002b4e16d41c2d2838595070b0a0e00559c209438402870027ce0a4f1c140c380139702490e04911c0026b8004100126edfc511ac62f37d3446fa488df4111ac62937ba446f7088d62d35bd4a6358b456f3288d62979bbd22377a346ef048d62949bb4a6358a466eb298d62915b71a7373a346e7068db8d09b941a36e23d6e2250dc40a1b709f36fa346df068db84f5b751a36e03d6b1488d62579b652235895a6ce6a0d9c971b39283671506d2480da4501b389a36705c6cf268d9c141ac4ab36394c6c7278d8e4d1b1c963638186c7028d62549ac4a7361b446c3088d62535af8a23601346be050d7c091ac49f3589366b125cd70911ae11a35c0246b125ad66911ad49a35983c6b3068d62065ac40a8009336596b4d58d41ab0a83560506596acd524e1aa41c32cb4e659684cb2979a89263512446a2050d440919652d32ca5669c498d38911a701434e0246594a4cb293996526b4c136659498d2a0a1a541232ca4a693460cb291996522b4424a68d480d1a501a342034424668a250d140a1a211f344232659488d0a0a1a141232ca42683278cb25799ed2634013c67b288cfc4f19ec9a33e13c67b028cb25499d52633c13c675268cec4f19d40a32c94a672460ce44f1964a3337a4c66f488cb20a996414b3314e66a268cd4491998a1334124666274ccc4d99641433194c663288cb209996412b2d24a65e480cbc1019692332e02865a47ccb48c99641200092f5ef6bcca8d119511a32a0345ef6a4ca28d19441a2f7b4a5ef68cbde96992da8325a5064b0a0bde9599211c3240385ef49cc8cd117bd21321a4c643050bde8f9901a23200345ef47abde5798e8a631d14463a030c740517bcad2f7956634298c685118d00c31a0145ef2a4c649117bca72f794d62449cc588d18b092316024624484c524918a41231223a62446cc4a8d18941231212d5ef298c420618840a2f794a61f260bde5197bca2b0894a619480c3250186420308946616250c2c0a18449f308932612278c24061844972f794460e030c1c0517bca12f79365ef25cc12531824a22f781a5ef032bfc9398111a3021245fe484c044917f91d2ff2365ff468bfc4b57bc0c2fd84c5fb088bde0597bc0aaf814a5f6480bec5017c0a32fa1285f027cbe04c97c49e2f812e5ef0280024ad6b9af2d735a5e66b8bccd417992e2f315c5e60b8bcc1416b9ab2f0a4c5e1488bc20a1784122d73525dc468bb84d17701c2ee0345ae69cbb20a1764122d734a5ae68cb5cd097551e2d725a5d06a0ba0941740a82e80505ae4acb988e17309c2e60385ae49cb92d117251e2d72425c7278b5c569709a82e12505c22a0b841416b8ab2dea385bd280b7a4e16f41c2d714e5b9688b729316e49e2d71425b6298b6c0616b8972d994c5b3030b5c4a56c1a62d83445ae07ab5c0c400493ad61445466bcb50d116a11a2d40345466a4b4a8d16941a2a334a5a3298a8cd19684a22a325e59d488b3a8d1674122a3252599688b328d1664122a324a596470b2c531519232ca13c54646cb244f15191aac124e58e468b1c091609212c6024582474b048d96209e2c401858225cb0a8d1614122c112d583468b040b55191a2a315e57f468a8c5695d1ae2ba3505744a0ae85415e1202bc140574248ae81715d4922ba0505462acada5315b4a22b693c56d258ada0615b40a2a3152565470aca4e15a4942b2924567248aca0e15941a2a314e560278ac04b15800c2b0014546294a8c519569a22ad24455b468ab48d1518a12aba4c557488a8c4f9551a22aa03454627aaa2531544a22a312e54d488a9a8d1534122a312d548468a94491520262a4044546032a8c05400491a99b495404b8a80941500ae2a015053368aa669254e9ae29d35053a2b8a745414cd22a999495346b8a68d414d12e29a25053328a00213d470af28e15d51c0aca568e14ad1a29593852b268a3813947023292a4c525488a4a4a14949228e03e51c06ca3e53147ca228f93c51f268a380b94701328e01e0010969ead793d5aea7ab5c4f56a49ead454541b27ab505124b8a249413d52f27aa5d4f54b8a1ad71435a827aa524f54a2a140993d528282a5c5054a0a0a571414a827a95e4f52ba9ea5713f9ae27f3504fe4b89fc9413d4a927a9514fb02c9ea5413dd2827b9504f70a09ea1393d4248008474f06a09e09413c0a827805c4bc2ac9dc1712f0aaa5e05e4bc0ba9781392f026a5e04c4bc08c978115390a02720404e208c9c40c92f02225e03e4de0989bc1112f01ea5e03c4bc06c9b21313642225e0354d64809ac1013502326a0224bc0689780b9338262670444ce07899c0d12f016a5e02c4bc04c98e13131c2226383c4c7068978095311202621404c208c9840492f01225e01e4bd08897a0d12f41225e01d0010868d71692dd2825b9504b70a08d71591adaf258a384b14689624e12c49a235b5a46b6ac9568e12ad1a2559384ab2688d6d492a09425402846b4928d69051ad1d235a394a304c8d68e11ad1b25023046b46a930929270a024e04049848c9324a12641424c23e46b468926d1124c9e24a2344930308d6525245a223594148e47091c8d11ac9d23593948b02c8d64e12209424412446b26c90c4c11ac9aa3da4a4822809041011ed2323f92c47f0308f68f91f40c23d92947b2428d64d11e09423c02846b0bc8d88e11b09c2399284730508d81111c09423802846c0488da4a11b41423601446b0a40020fd02a2f2333444664888cc51102a29231a44463288814d35029a2a2fb4445f28881493502922a0515a4596a08b2941164a82051564564708ac4e1028a7229b444534888145350282f22683c44d06889a0b11341220505a40a0ac88e0f111c1a22382c4470488141490282322234440a07c8140f50d9a721f93443f06886cd090f09a21e03443647a8740d10d89ea1b13543726886c0f50281e20503640a06a8561290bd2021794042f0808561190b41421583e42b0448140d10a52220502e42607884c0d102816a0cb4e4224688440d1065a121003441947a8328d50711a20e03441927a8348d10641ea0502c40a04c82a0f10541a20502540c094820901040a020804040c08c81c4a10301f20601240a0488140780041d9eac5e3d58b4802d710052e200a504012b88025410042e1eac563fc4707f88d0ff09c1fe1343d58a47f4d30f55ad1fab503f54a07ea540fd4281eab563f22707e44d0f55269eaa413ee2507dc0a0f551c9f624c3d54627d28e0fa51a1ea94d3d52827ca4f0f940c1ea9393e32987aa4c4f84261ea85a3dc6a07b8940f70a81ee0503d50ac7b24a0f64141ea83e3d60787ac0b0f541c8008373d3088703178f3da21e7a443cf288703148f31221e614438169a794130e05a29e3b443c7288702934f14261c0a453c3088702578efca21df9343bf248702548ef4261c09463bb098702514eb1a71dba343b7268758d08ed49a1d623d3b34687584f4ec0941d80283ac07c75a8d0eb49a1d603d381288702178ea4a21c085a39e6a073c970e79281cf15c39e2a073c140e7d201cf94039f08073c0d0e042b1cb84c39707872e0d0e5c161cb824397038702148e04271c9b44393488702134e38941c712438f03071c110e041f1c08363882787104d0e24161c404438105c702098e040f1c1144382268704490e040e80083331a6b46f8d40df0a81be05031a6ac6f24e0de41c18d34e31a684634978dc9261b92443722506e4490c692d18d25636c4986d8910db0941b612431a4a4634938c69269b403631a4986ca4a0d949218d24a363460634918c69229ac24a35d4806ba500d74201ac24635a2506b40a0d611f1ac23231a4886aa4a0d549218d24234f6886a48d0d3ca61a823434f0306344e4d35a218d13134a498694910c689518d12934702c6344a0d10a61a214431a24c684480c689299b94a33e48067c100cdca319e02833727c66e4c8ce09e19c01833725c634490cd09e19a01831a0bc650930ca09419793c32f030650110cb09e1960183280686524f0ca40c19401431a0a463e930c7c9419193c32303063e0d0c809e19001831f028634128c6d1818d93c31b03063411800417950b5e31568862a8d0c549a150b523124686244d0a85a5150b4630e68861c4d0a851e950a352a12b4610d40c21281841502a12ac60a8e0c149c15094e303688542508c01261801282a127c5fad10bf51a15093d2a10bc5ee130bdc2217b82c2f7048542168a842b17884c2f10885e20b0bc4121508522ef488542138a842696ea4e2e94685d2490ba41216ea422e62485cc090b751d16ea362e24685c4090b749696e9252de4685bc490b741695084c2da0585b4090a842516c0302a108c542114b28251692402d22805a4100b28231679282cf0505940f8b281916593c2cb0305940b8a842216382c2c7048542108a841b1622342a105c582130b042215082d2b449c57a8d0af41215a2422bb0485688e8ad11b15ba342b70485684b4ad51a15a02d2a1058542098ac0261580442a104a546128aad201559402ab080546118aa0941540282a307c5460c8a949e15182e2a3024542090a840f00082b25b6bc4b6d68a61ae14c3502984b8530570a60a814c05c25b6ac526930a4d221499282932484b6d48a391a14713828e26851c0d096da714592828b2484b6d2896da312db422874784b6968a09a81412502822a050414096d2b13f23827e2704fc0e096d2713db4427b4784b69089e12613c24425b27a4b64c49d0a613a01825b2524e44f096c9093803c25b0b44d6d409ad2813595026b0a04b61589991c1331402662704cc0e096c271313442624984c40f096c2112f94c25f0304b60b89702612e02c25b05200209c964220f735e2556884aa8d09549a0f73522524684a44d07b9a512804c1ee68c49ad109349a0f723d24b0783dc8d4924220f715e24528848a4d0914920f71522416884824d0904920f714a23e47047c1307b8a311e03c1ee26c4740f07b89a91524e23646846c4908a92111a12422a4744548d88c51a11512d22e27845c0608a817115a3422b2484540b47b89a0f705e2272683dc168871ae10e35021c4a0438570870a810e05021d48043a5008742010e0241ee0ac42a1308542210a83c21505842a0908540e0f705220d47041a4e08349a10683820e25041c0a0834120f704e2080784100b08201210401c1ee0943dc118809a21011442034684044d07b8210ffa4c1ff4883dc0f87f1a20fe2341ee07a3ee5307dca20fc03c1f70683dc0b87b8130f984c1f30883dc0787bca20f79341ef2483dc074004118b8a5a1e96a03d29407a4280b8a561e64703cc0e05c5270b8a421e24983c40a05c51f0b8a321712bc3b653076ca20ed93c1db2682e25685c4ab0ea94c1d52883aa4f07549a0b895217129c2e25347441b0b894c1ce27839c4d05c4a50e613017128c2e25146f4a50e32401c628038c1006f4a30e19281c305037a4f86f4990df93c1bf03037a4b86f4910b89441ba2783744d05c4a10b893e1b629836c5105c49e8da0261712783625306c4a20b893a1af2402e24d86b0a60d614417126a33c52869d200d39401a708033c518690940d202819e27c33c4c86809e0d001819e25c33c4885c49a0cd94c19b2882e24c86601e0cc02c1710bc3185306309e0c983c1930583181106401e0c802c18c06831a0f0634160c60241710a430653060c9e0c383c1870583060d06101e0c202c1830482e21285fc980bf83c17f0582e21185d8a60bb13c17a0782f40b05d8220bb83c1770582ec0905c41d0b91201720982e40b05c41b00081f0e04bc2d89105b11a0b61240e04a42d28d05a49207024a0e048c2ca9105949207023a0e046c1c056857da80afa5015f2a01c05585711c0ae1380e029c2b4910380a10aba4c1572501c04f85551a0701321522982a44f0380970a7a4414f4681c04b43802f0a484c1490882920f05241a07005a0e00ac28613050c220a183c1430681c0148504a207004e0e009a25e5384ec9a09d92413b02825e5084e09209c01412f27425e4d84d09a09a01412f25425e4984c09a09812412f03a1c01304b01e0960340e00942540c038023070045118094248900490a009204011808c2424a04841408c03e11806423a4f04740c08c02e1180442320f04641608c01e0e008822a0f04541a0700421132681c00f8440260880440e007a1fe53842c9a08592410b0281fe508420920840140ff2741fe4d84109a0820140ff2541fe4984009a0801240ff03a1c00f03f02607e0440e00741f40803801b07b84c0f70881c00d4398250792400f22801e4100398230779280ef0501cc0f83981907593c0eb0301cc0b83981107383c0e70581cc0783801a07184c0e30881c00c83801307001e0010361129782252d06bb5c0d76a01ae97035d2806b95c0d70b8112958348a60691440d22781a44d022529066a380cd46819a4d03341a044a4e0ca2781944d022525044a4608948418693030d220619240c30481128f8300a60601440894741128d82251905e12c0892b416ed402dd2805b9500b70a01125582cd1c0599380b30701125382c12205812c0892841589302b09405602808927c1528d02a4960449320a7058112168289a80512500a22a01441402242b04ea3809d27013a1002741c04484e099488132530264160448420944981284a02501804a02808907c1208d02409e04802c08906411a1302341e04481e08a0981140f02240c80081708708800497820d22041a340832480049482011a0401240024940fc1300092303da4407b2480048e81e41e0012360770880045781cca20399340732480045481bd2203793406f2480045281b09c03604c00228c0d08d01a0a20341240022740ca4a01941e0011360630580044981841600112505029c0ba4d01749202814205b2480a04e81409b02c1340502540a04981501e02a02c05003c0a24d01449202801d0022480041781349200105a0426b8084d401092e0212500422a008414010d200219400430800840500082b01d84c03b0880760f00ec1a01d82c03b0380041480cd1c019a340332700660e00d09401a0280330280041380b81e01703402e05805c070008250010460284880505100a49a014124002084040930081220101280200500424f00840c01001400207c03613006c2200d82c01b0380040e80081b00aa3401526802c490054920010320102980205100409e00813400205c01a9100351a00102d0080980101100201e00403400203c00651000c9a0019240030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 2636 bds_11 (dagTraceF m_11 s_11 7 f_11) (cur_11 0) s_11 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 64 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_2 : treeBlockF 64 96 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_3 : treeBlockF 96 128 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_4 : treeBlockF 128 160 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_5 : treeBlockF 160 192 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_6 : treeBlockF 192 224 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_7 : treeBlockF 224 256 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_8 : treeBlockF 256 288 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_9 : treeBlockF 288 320 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_10 : treeBlockF 320 352 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_11 : treeBlockF 352 384 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_12 : treeBlockF 384 416 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_13 : treeBlockF 416 448 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_14 : treeBlockF 448 480 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_15 : treeBlockF 480 512 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_16 : treeBlockF 512 544 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_17 : treeBlockF 544 576 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_18 : treeBlockF 576 608 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_19 : treeBlockF 608 640 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_20 : treeBlockF 640 672 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_21 : treeBlockF 672 704 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_22 : treeBlockF 704 736 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_23 : treeBlockF 736 768 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_24 : treeBlockF 768 800 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_25 : treeBlockF 800 832 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_26 : treeBlockF 832 864 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_27 : treeBlockF 864 896 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_28 : treeBlockF 896 928 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_29 : treeBlockF 928 960 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_30 : treeBlockF 960 992 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_82 : treeBlockF 2624 2636 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nj_11_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_1 (fun _ h1 h2 => treeBlockF_at nb_11_2 h1 h2)
theorem nj_11_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_2 (fun _ h1 h2 => treeBlockF_at nb_11_3 h1 h2)
theorem nj_11_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_3 (fun _ h1 h2 => treeBlockF_at nb_11_4 h1 h2)
theorem nj_11_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_4 (fun _ h1 h2 => treeBlockF_at nb_11_5 h1 h2)
theorem nj_11_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_5 (fun _ h1 h2 => treeBlockF_at nb_11_6 h1 h2)
theorem nj_11_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_6 (fun _ h1 h2 => treeBlockF_at nb_11_7 h1 h2)
theorem nj_11_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_7 (fun _ h1 h2 => treeBlockF_at nb_11_8 h1 h2)
theorem nj_11_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_8 (fun _ h1 h2 => treeBlockF_at nb_11_9 h1 h2)
theorem nj_11_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_9 (fun _ h1 h2 => treeBlockF_at nb_11_10 h1 h2)
theorem nj_11_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_10 (fun _ h1 h2 => treeBlockF_at nb_11_11 h1 h2)
theorem nj_11_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_11 (fun _ h1 h2 => treeBlockF_at nb_11_12 h1 h2)
theorem nj_11_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_12 (fun _ h1 h2 => treeBlockF_at nb_11_13 h1 h2)
theorem nj_11_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_13 (fun _ h1 h2 => treeBlockF_at nb_11_14 h1 h2)
theorem nj_11_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_14 (fun _ h1 h2 => treeBlockF_at nb_11_15 h1 h2)
theorem nj_11_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_15 (fun _ h1 h2 => treeBlockF_at nb_11_16 h1 h2)
theorem nj_11_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_16 (fun _ h1 h2 => treeBlockF_at nb_11_17 h1 h2)
theorem nj_11_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_17 (fun _ h1 h2 => treeBlockF_at nb_11_18 h1 h2)
theorem nj_11_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_18 (fun _ h1 h2 => treeBlockF_at nb_11_19 h1 h2)
theorem nj_11_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_19 (fun _ h1 h2 => treeBlockF_at nb_11_20 h1 h2)
theorem nj_11_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_20 (fun _ h1 h2 => treeBlockF_at nb_11_21 h1 h2)
theorem nj_11_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_21 (fun _ h1 h2 => treeBlockF_at nb_11_22 h1 h2)
theorem nj_11_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_22 (fun _ h1 h2 => treeBlockF_at nb_11_23 h1 h2)
theorem nj_11_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_23 (fun _ h1 h2 => treeBlockF_at nb_11_24 h1 h2)
theorem nj_11_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_24 (fun _ h1 h2 => treeBlockF_at nb_11_25 h1 h2)
theorem nj_11_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_25 (fun _ h1 h2 => treeBlockF_at nb_11_26 h1 h2)
theorem nj_11_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_26 (fun _ h1 h2 => treeBlockF_at nb_11_27 h1 h2)
theorem nj_11_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_27 (fun _ h1 h2 => treeBlockF_at nb_11_28 h1 h2)
theorem nj_11_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_28 (fun _ h1 h2 => treeBlockF_at nb_11_29 h1 h2)
theorem nj_11_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_29 (fun _ h1 h2 => treeBlockF_at nb_11_30 h1 h2)
theorem nj_11_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_30 (fun _ h1 h2 => treeBlockF_at nb_11_31 h1 h2)
theorem nj_11_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_31 (fun _ h1 h2 => treeBlockF_at nb_11_32 h1 h2)
theorem nj_11_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_32 (fun _ h1 h2 => treeBlockF_at nb_11_33 h1 h2)
theorem nj_11_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_33 (fun _ h1 h2 => treeBlockF_at nb_11_34 h1 h2)
theorem nj_11_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_34 (fun _ h1 h2 => treeBlockF_at nb_11_35 h1 h2)
theorem nj_11_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_35 (fun _ h1 h2 => treeBlockF_at nb_11_36 h1 h2)
theorem nj_11_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_36 (fun _ h1 h2 => treeBlockF_at nb_11_37 h1 h2)
theorem nj_11_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_37 (fun _ h1 h2 => treeBlockF_at nb_11_38 h1 h2)
theorem nj_11_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_38 (fun _ h1 h2 => treeBlockF_at nb_11_39 h1 h2)
theorem nj_11_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_39 (fun _ h1 h2 => treeBlockF_at nb_11_40 h1 h2)
theorem nj_11_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_40 (fun _ h1 h2 => treeBlockF_at nb_11_41 h1 h2)
theorem nj_11_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_41 (fun _ h1 h2 => treeBlockF_at nb_11_42 h1 h2)
theorem nj_11_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_42 (fun _ h1 h2 => treeBlockF_at nb_11_43 h1 h2)
theorem nj_11_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_43 (fun _ h1 h2 => treeBlockF_at nb_11_44 h1 h2)
theorem nj_11_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_44 (fun _ h1 h2 => treeBlockF_at nb_11_45 h1 h2)
theorem nj_11_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_45 (fun _ h1 h2 => treeBlockF_at nb_11_46 h1 h2)
theorem nj_11_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_46 (fun _ h1 h2 => treeBlockF_at nb_11_47 h1 h2)
theorem nj_11_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_47 (fun _ h1 h2 => treeBlockF_at nb_11_48 h1 h2)
theorem nj_11_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_48 (fun _ h1 h2 => treeBlockF_at nb_11_49 h1 h2)
theorem nj_11_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_49 (fun _ h1 h2 => treeBlockF_at nb_11_50 h1 h2)
theorem nj_11_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_50 (fun _ h1 h2 => treeBlockF_at nb_11_51 h1 h2)
theorem nj_11_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_51 (fun _ h1 h2 => treeBlockF_at nb_11_52 h1 h2)
theorem nj_11_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_52 (fun _ h1 h2 => treeBlockF_at nb_11_53 h1 h2)
theorem nj_11_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_53 (fun _ h1 h2 => treeBlockF_at nb_11_54 h1 h2)
theorem nj_11_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_54 (fun _ h1 h2 => treeBlockF_at nb_11_55 h1 h2)
theorem nj_11_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_55 (fun _ h1 h2 => treeBlockF_at nb_11_56 h1 h2)
theorem nj_11_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_56 (fun _ h1 h2 => treeBlockF_at nb_11_57 h1 h2)
theorem nj_11_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_57 (fun _ h1 h2 => treeBlockF_at nb_11_58 h1 h2)
theorem nj_11_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_58 (fun _ h1 h2 => treeBlockF_at nb_11_59 h1 h2)
theorem nj_11_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_59 (fun _ h1 h2 => treeBlockF_at nb_11_60 h1 h2)
theorem nj_11_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_60 (fun _ h1 h2 => treeBlockF_at nb_11_61 h1 h2)
theorem nj_11_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_61 (fun _ h1 h2 => treeBlockF_at nb_11_62 h1 h2)
theorem nj_11_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_62 (fun _ h1 h2 => treeBlockF_at nb_11_63 h1 h2)
theorem nj_11_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_63 (fun _ h1 h2 => treeBlockF_at nb_11_64 h1 h2)
theorem nj_11_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_64 (fun _ h1 h2 => treeBlockF_at nb_11_65 h1 h2)
theorem nj_11_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_65 (fun _ h1 h2 => treeBlockF_at nb_11_66 h1 h2)
theorem nj_11_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_66 (fun _ h1 h2 => treeBlockF_at nb_11_67 h1 h2)
theorem nj_11_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_67 (fun _ h1 h2 => treeBlockF_at nb_11_68 h1 h2)
theorem nj_11_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_68 (fun _ h1 h2 => treeBlockF_at nb_11_69 h1 h2)
theorem nj_11_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_69 (fun _ h1 h2 => treeBlockF_at nb_11_70 h1 h2)
theorem nj_11_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_70 (fun _ h1 h2 => treeBlockF_at nb_11_71 h1 h2)
theorem nj_11_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_71 (fun _ h1 h2 => treeBlockF_at nb_11_72 h1 h2)
theorem nj_11_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_72 (fun _ h1 h2 => treeBlockF_at nb_11_73 h1 h2)
theorem nj_11_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_73 (fun _ h1 h2 => treeBlockF_at nb_11_74 h1 h2)
theorem nj_11_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_74 (fun _ h1 h2 => treeBlockF_at nb_11_75 h1 h2)
theorem nj_11_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_75 (fun _ h1 h2 => treeBlockF_at nb_11_76 h1 h2)
theorem nj_11_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_76 (fun _ h1 h2 => treeBlockF_at nb_11_77 h1 h2)
theorem nj_11_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_77 (fun _ h1 h2 => treeBlockF_at nb_11_78 h1 h2)
theorem nj_11_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_78 (fun _ h1 h2 => treeBlockF_at nb_11_79 h1 h2)
theorem nj_11_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_79 (fun _ h1 h2 => treeBlockF_at nb_11_80 h1 h2)
theorem nj_11_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_80 (fun _ h1 h2 => treeBlockF_at nb_11_81 h1 h2)
theorem nj_11_82 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := block_join nj_11_81 (fun _ h1 h2 => treeBlockF_at nb_11_82 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 2636 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 2636 (dagTraceF m_11 s_11 7 f_11) cur_11) i = true := nj_11_82
theorem lb_11 : LowerBin m_11 s_11 g_11 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xffff0000ffff
def s_12 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_12 : Nat := 0x555700005777
def ep_12 : Nat := 0x22000000000000000000000000200000020000000020000020000000002000002220000555400005444
theorem epk_12 : ep_12 = edgePack 0xffff0000ffff g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_4, s_4, 5, g_4), (m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xffff0000ffff0000
def s_13 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_13 : Nat := 0x1557000055570000
def ep_13 : Nat := 0x4000000000000000000000000042000000020000040200000002000010020000000200001554000055540000
theorem epk_13 : ep_13 = edgePack 0xffff0000ffff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_13 : ∀ b ∈ bds_13, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 6 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xffffffff
def s_14 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_14 : Nat := 0x55575777
def ep_14 : Nat := 0x2200000000000020020000000000002020000000000000202220000000055545444
theorem epk_14 : ep_14 = edgePack 0xffffffff g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_6, s_6, 5, g_6), (m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xffffffff00000000
def s_15 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_15 : Nat := 0x1557555700000000
def ep_15 : Nat := 0x4000000000000042000200000000040200020000000010020002000000001554555400000000
theorem epk_15 : ep_15 = edgePack 0xffffffff00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_15 : ∀ b ∈ bds_15, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 6 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def g_16 : Nat := 0x1557555755575777
def ep_16 : Nat := 0x4000022000004000000002200042000200020020040200020002020010020002000202221554555455545444
theorem epk_16 : ep_16 = edgePack fullMask g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 8, g_10), (m_11, s_11, 8, g_11), (m_13, s_13, 7, g_13), (m_15, s_15, 7, g_15), (m_8, s_8, 6, g_8), (m_12, s_12, 6, g_12), (m_9, s_9, 6, g_9), (m_14, s_14, 6, g_14), (m_6, s_6, 5, g_6), (m_7, s_7, 6, g_7), (m_2, s_2, 5, g_2), (m_3, s_3, 5, g_3), (m_5, s_5, 5, g_5), (m_4, s_4, 5, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_13
  · exact lb_15
  · exact lb_8
  · exact lb_12
  · exact lb_9
  · exact lb_14
  · exact lb_6
  · exact lb_7
  · exact lb_2
  · exact lb_3
  · exact lb_5
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb727ac6ba6199fd99a95965188f6821b7b5b759770d364725c605a0951244e4b44e63c6232292cd5216e1b970fb004eb00520001 0x135bc9adc4d6d2635931a8d8d24c6726331318c98c24c57262b1b15492de496724af9257492ae595534a79a51c90de386b24338e18c90be485d1c2d8e16490ae78551c298e144d09e384b34238e10c7036881726b7935b8dada6d6736b29358c9ac46c6736331b19498be4c5e262e925bd52cea95f5cae9a55d52aaa94f2ca6aa51cb28a486f1c35a219c70c6885f642e8e16cd0aea8551c29a213cf09a384b1c24a211cf08a38431c208e06d102eac5f25af92d3cd6964b435cafae55c929ea947349f9a4dd10be385b442b8e14c909e384b44238e10cd07e383b341b8e0cc70368817562f92d7c969e6b4b25a1ae57d72ae494f54a39a4fcd26e885f1c2da215c70a6484f1c25a211c7086683f1c1d9a0dc7066381b440b9717cb8ae4c5325af96d5cb6a64b4f35a592d0cb0be385b2c2b8e14c909e384b44238e10cd07e383b341b8e0ccf8be3c5b3e2b9314c96be3b5b35ab9ad4c969e6b4b25a19e17cf0ae484f54239a0fcd06e6d6f36b72b5b498de4c6e26369317c98bc6c5b362c9314c98a46c5135b758db0d4dd526c34b79a5b8b2db416c34b396594d2c4495f54ab9a53d729a694734a29a1bcd0dc786d98360e1ac70d2686734328e18cd0c438611c301217c70b688571c299a13d109a384b34239a1147086381b440b9317c98b64c5a262b9315896beab4f24af9255d529e69475c9fae4dc90be385b242b8e14d109e384b34238e10d107e383b441b8e0cc70368817262f9316c98b44c57262b12d7d569e495f24abaa53cd28eb93f5c9b9217c70b648571c29a213c709668471c21a20fc707688371c198e06d102e4c5f262d9316898ae4c5625af92d5c96a65b4f2da396d0c90be385b242b8e14d109e384b34238e10cb07e383b2c1b8e0cc98be4c5b262d1315c98ac4b5f1dad92d5c96a67b4f1da59ad1cf686485f242ba213cd08e783f3c1b935bc9ada4d6b26b51359c9acc6d652637931b898da4c5f562f13174968d134425234091092de496754af9a55c929e494d24a51251c928c594578a2121bc70d648671c31a217c70b668571c299213c909a384b24250e1247090484724231e115c08838431c208e06d102e4c6f26359319c98c64c5f262e9316d58b24c57362a9314c98a2496624ab1653890de386b24338e18c90be485d1c2d8e16490ae78551c298e145309e384b4c238e10c70323c5b3daf9ed6cf6ae7b5325a7a2d2d168e4b432e379b1b4b8d65c692e3397194b8c6dc61262fab16d58ae4c5324b712578b28c586f2c371e1b560d8386b1c349619cb0ca38632c310e18470c0485f1c2da615c70a6984f1c25a611c70865815362fa316d78b46c57462b2314cf6be7b5b3dab9ed4c76966d6f56b5af5a8dacebd6656b1971bc98dc5c6b2e351719d78cc5c632631165b8b2ac594644378e1ad10ce3863442f8e16cd0ae38532c27961347096584a1c248e120b08e58463c22a4110708638412c0a975bc9adc5d6b56b51759cbacc5d6326b11b1bcd8d6ac6a36339b198d8c659662caf1653910de386b44338e18cb0be785d1c2d8e164b0ae58551c298e144d09e384b34238e10c70323d6f1eb70f5b498de4c6b26339318c98be4c5d262da316498ae6c5526299314492de496724af9257492ae595544a7a251c70d6386a1c348e19c90cc38631c308e15c90ac38551c279e138709638471c218e108703638171e2d8f15c78a64b5f45ada2d5c96a65b4f2da596d1cb686385f1c2d8e14c709e38471c218e0fc707638371c198f5bc7adc3d6d3e379b1b4f8d67c693e339b194f8c68c61262fa316d18ae4c533cb79e5b8b2da516c3cb396594f2c4495f4caba253d128e386f24370e1b470be485e1c2d8e16470a638521c288e13c7096384a1c239e1187086381b1c0d0e05cf02c5c5f2e2d9715cb8a66b5f45adaed68d6ae8b5645a98ed2c768e3b431c2f8e16c70ae38531c278e12c708e383b1c1b8e0ccdade8d6b66b51b59d1acc8d633e37931b8f8d67c6a3e33b3198f8c64c621e2f8f17878ba996f4cb3a257cd2ae794f2ca69e528f28e79462ca28c51070de786e1c358e19c70c638621c2d8e16870b23857342b0e14c70a2384734230e1147036381a1c0b9e058dade4d6e36b5ab5a8dace6d6636b193588d8de6c6b56351b19cd8cc6c631e2f8f17878ba996f4cb39a57cb2ba69572caa9a53cd28e386f1c358e1a870ce78661c318e17cd0bc385d1c279a138709638491c218e1087082381b1c0be117ee8b724576a29b057d42ae814f38a39817c70b640571c298813c709610471c218e06d302e003f 16 65535 6 63 11 2047 17 131071
def f_16 : Nat → Nat × Nat := unpackForestF 0xc5f0c5b9b6c9a6c996c986c0c5773447244714470440c53095f586c09574844094f0947085f296c08571944084f0847003f 5 11
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 fullMask g_16 ep_16 25 bds_16 (dagTraceF fullMask rootStock 9 f_16) (cur_16 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16 : treeBlockF 0 25 (dagCheckNodeV4 fullMask g_16 ep_16 bds_16 25 (dagTraceF fullMask rootStock 9 f_16) cur_16) = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 25 → (dagCheckNodeV4 fullMask g_16 ep_16 bds_16 25 (dagTraceF fullMask rootStock 9 f_16) cur_16) i = true := fun _ h1 h2 => treeBlockF_at nb_16 h1 h2
theorem lb_16 : LowerBin fullMask rootStock g_16 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def wg : List Gate := [⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [12, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3936922280 * 2 ^ 32 + 2863179912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3936922280 * 2 ^ 32 + 2863179912)) (11 - 1) := by
  rw [show canon fullMask (3936922280 * 2 ^ 32 + 2863179912) = g_16 by decide]
  exact lb_16

end PEqualNP.Outside.L_meta_84101

theorem PEqualNP.Outside.L_meta_84101 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936922280 * 2 ^ 32 + 2863179912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936922280 * 2 ^ 32 + 2863179912) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_84101.table2_from_lowerBin (3936922280 * 2 ^ 32 + 2863179912) 11 PEqualNP.Outside.L_meta_84101.root_lb PEqualNP.Outside.L_meta_84101.wg 16 rfl PEqualNP.Outside.L_meta_84101.wfits PEqualNP.Outside.L_meta_84101.weval
