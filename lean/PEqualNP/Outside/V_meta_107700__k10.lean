import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107700__k10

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

theorem size_from_lowerBin_plain (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k) :
    ∀ s : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      Nat.testBit target (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) s → k ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hshort : binaryCost C.gates ≤ C.gates.length := by
    unfold binaryCost
    exact List.length_filter_le ..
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


def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xee000000, 0xe000e000, 0xffffe0c0])
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20200000, 0x20200000, 0x20200000, 0x20200000])
def m_388 : Nat := packedNum_0
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200000, 0x200000, 0x200000, 0x200000])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20200000, 0x0, 0x20200000])
def s_388 : List Nat := [packedNum_1, packedNum_2, 0x2020000020200000]
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20200000, 0x200000, 0x200000])
def g_388 : Nat := packedNum_3
def bds_388 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_388 : KnownBin bds_388 := by intro b hb; simp [bds_388] at hb
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by intro b hb; simp [bds_388] at hb
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_388] at hb
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 1 (dagTraceF m_388 s_388 3 f_388) l_388 0) s_388 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_0 : treeBlockF 0 1 (dagCheckNodeF m_388 g_388 bds_388 1 (dagTraceF m_388 s_388 3 f_388) l_388) = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_388 g_388 bds_388 1 (dagTraceF m_388 s_388 3 f_388) l_388) k = true := fun _ h1 h2 => treeBlockF_at nb_388_0 h1 h2
theorem lb_388 : LowerBin m_388 s_388 g_388 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388

set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x20202020, 0x0, 0x20202020])
def m_389 : Nat := packedNum_4
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x200020, 0x0, 0x200020])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2020, 0x0, 0x2020])
def s_389 : List Nat := [packedNum_5, packedNum_6, 0x2020202000000000]
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x202020, 0x0, 0x20])
def g_389 : Nat := packedNum_7
def bds_389 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_389 : KnownBin bds_389 := by intro b hb; simp [bds_389] at hb
theorem sub_389 : ∀ b ∈ bds_389, m_389 &&& b.1 = b.1 := by intro b hb; simp [bds_389] at hb
theorem gl_389 : ∀ b ∈ bds_389, canon b.1 g_389 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_389] at hb
set_option maxRecDepth 10000 in
def f_389 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_389 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_389 : dagCheckRootsF m_389 g_389 bds_389 (dagRefF 1 (dagTraceF m_389 s_389 3 f_389) l_389 0) s_389 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_389_0 : treeBlockF 0 1 (dagCheckNodeF m_389 g_389 bds_389 1 (dagTraceF m_389 s_389 3 f_389) l_389) = true := by decide +kernel
theorem nc_389 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_389 g_389 bds_389 1 (dagTraceF m_389 s_389 3 f_389) l_389) k = true := fun _ h1 h2 => treeBlockF_at nb_389_0 h1 h2
theorem lb_389 : LowerBin m_389 s_389 g_389 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_389 sub_389 gl_389 rc_389 nc_389

set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x30000000, 0x30000000, 0x30000000])
def m_397 : Nat := packedNum_8
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10000000, 0x10000000, 0x10000000, 0x10000000])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x0, 0x30000000])
def s_397 : List Nat := [packedNum_9, packedNum_10, 0x3000000030000000]
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000000, 0x10000000, 0x10000000])
def g_397 : Nat := packedNum_11
def bds_397 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_397 : KnownBin bds_397 := by intro b hb; simp [bds_397] at hb
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by intro b hb; simp [bds_397] at hb
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_397] at hb
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 1 (dagTraceF m_397 s_397 3 f_397) l_397 0) s_397 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_397_0 : treeBlockF 0 1 (dagCheckNodeF m_397 g_397 bds_397 1 (dagTraceF m_397 s_397 3 f_397) l_397) = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_397 g_397 bds_397 1 (dagTraceF m_397 s_397 3 f_397) l_397) k = true := fun _ h1 h2 => treeBlockF_at nb_397_0 h1 h2
theorem lb_397 : LowerBin m_397 s_397 g_397 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397

set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30003000, 0x0, 0x30003000])
def m_398 : Nat := packedNum_12
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10001000, 0x0, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000, 0x0, 0x3000])
def s_398 : List Nat := [packedNum_13, packedNum_14, 0x3000300000000000]
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10003000, 0x0, 0x1000])
def g_398 : Nat := packedNum_15
def bds_398 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_398 : KnownBin bds_398 := by intro b hb; simp [bds_398] at hb
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by intro b hb; simp [bds_398] at hb
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_398] at hb
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 1 (dagTraceF m_398 s_398 3 f_398) l_398 0) s_398 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 1 (dagCheckNodeF m_398 g_398 bds_398 1 (dagTraceF m_398 s_398 3 f_398) l_398) = true := by decide +kernel
theorem nc_398 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_398 g_398 bds_398 1 (dagTraceF m_398 s_398 3 f_398) l_398) k = true := fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2
theorem lb_398 : LowerBin m_398 s_398 g_398 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x40400000, 0x40400000, 0x40400000])
def m_407 : Nat := packedNum_16
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400000, 0x400000, 0x400000, 0x400000])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x0, 0x40400000])
def s_407 : List Nat := [packedNum_17, packedNum_18, 0x4040000040400000]
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x400000, 0x400000])
def g_407 : Nat := packedNum_19
def bds_407 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_407 : KnownBin bds_407 := by intro b hb; simp [bds_407] at hb
theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by intro b hb; simp [bds_407] at hb
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_407] at hb
set_option maxRecDepth 10000 in
def f_407 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_407 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 1 (dagTraceF m_407 s_407 3 f_407) l_407 0) s_407 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_0 : treeBlockF 0 1 (dagCheckNodeF m_407 g_407 bds_407 1 (dagTraceF m_407 s_407 3 f_407) l_407) = true := by decide +kernel
theorem nc_407 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_407 g_407 bds_407 1 (dagTraceF m_407 s_407 3 f_407) l_407) k = true := fun _ h1 h2 => treeBlockF_at nb_407_0 h1 h2
theorem lb_407 : LowerBin m_407 s_407 g_407 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407

set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50000000, 0x50000000, 0x50000000, 0x50000000])
def m_416 : Nat := packedNum_20
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50000000, 0x0, 0x50000000])
def s_416 : List Nat := [packedNum_9, packedNum_21, 0x5000000050000000]
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50000000, 0x10000000, 0x10000000])
def g_416 : Nat := packedNum_22
def bds_416 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_416 : KnownBin bds_416 := by intro b hb; simp [bds_416] at hb
theorem sub_416 : ∀ b ∈ bds_416, m_416 &&& b.1 = b.1 := by intro b hb; simp [bds_416] at hb
theorem gl_416 : ∀ b ∈ bds_416, canon b.1 g_416 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_416] at hb
set_option maxRecDepth 10000 in
def f_416 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_416 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_416 : dagCheckRootsF m_416 g_416 bds_416 (dagRefF 1 (dagTraceF m_416 s_416 3 f_416) l_416 0) s_416 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_416_0 : treeBlockF 0 1 (dagCheckNodeF m_416 g_416 bds_416 1 (dagTraceF m_416 s_416 3 f_416) l_416) = true := by decide +kernel
theorem nc_416 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_416 g_416 bds_416 1 (dagTraceF m_416 s_416 3 f_416) l_416) k = true := fun _ h1 h2 => treeBlockF_at nb_416_0 h1 h2
theorem lb_416 : LowerBin m_416 s_416 g_416 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_416 sub_416 gl_416 rc_416 nc_416

set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50005000, 0x0, 0x50005000])
def m_417 : Nat := packedNum_23
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000, 0x0, 0x5000])
def s_417 : List Nat := [packedNum_13, packedNum_24, 0x5000500000000000]
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10005000, 0x0, 0x1000])
def g_417 : Nat := packedNum_25
def bds_417 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_417 : KnownBin bds_417 := by intro b hb; simp [bds_417] at hb
theorem sub_417 : ∀ b ∈ bds_417, m_417 &&& b.1 = b.1 := by intro b hb; simp [bds_417] at hb
theorem gl_417 : ∀ b ∈ bds_417, canon b.1 g_417 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_417] at hb
set_option maxRecDepth 10000 in
def f_417 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_417 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_417 : dagCheckRootsF m_417 g_417 bds_417 (dagRefF 1 (dagTraceF m_417 s_417 3 f_417) l_417 0) s_417 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_417_0 : treeBlockF 0 1 (dagCheckNodeF m_417 g_417 bds_417 1 (dagTraceF m_417 s_417 3 f_417) l_417) = true := by decide +kernel
theorem nc_417 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_417 g_417 bds_417 1 (dagTraceF m_417 s_417 3 f_417) l_417) k = true := fun _ h1 h2 => treeBlockF_at nb_417_0 h1 h2
theorem lb_417 : LowerBin m_417 s_417 g_417 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_417 sub_417 gl_417 rc_417 nc_417

set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x80800000, 0x80800000, 0x80800000])
def m_426 : Nat := packedNum_26
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800000, 0x800000, 0x800000, 0x800000])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x0, 0x80800000])
def s_426 : List Nat := [packedNum_27, packedNum_28, 0x8080000080800000]
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x800000, 0x800000])
def g_426 : Nat := packedNum_29
def bds_426 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_426 : KnownBin bds_426 := by intro b hb; simp [bds_426] at hb
theorem sub_426 : ∀ b ∈ bds_426, m_426 &&& b.1 = b.1 := by intro b hb; simp [bds_426] at hb
theorem gl_426 : ∀ b ∈ bds_426, canon b.1 g_426 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_426] at hb
set_option maxRecDepth 10000 in
def f_426 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_426 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_426 : dagCheckRootsF m_426 g_426 bds_426 (dagRefF 1 (dagTraceF m_426 s_426 3 f_426) l_426 0) s_426 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_426_0 : treeBlockF 0 1 (dagCheckNodeF m_426 g_426 bds_426 1 (dagTraceF m_426 s_426 3 f_426) l_426) = true := by decide +kernel
theorem nc_426 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_426 g_426 bds_426 1 (dagTraceF m_426 s_426 3 f_426) l_426) k = true := fun _ h1 h2 => treeBlockF_at nb_426_0 h1 h2
theorem lb_426 : LowerBin m_426 s_426 g_426 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_426 sub_426 gl_426 rc_426 nc_426

set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0, 0xf0f0])
def m_542 : Nat := packedNum_30
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0])
def s_542 : List Nat := [packedNum_31, packedNum_32, packedNum_33, packedNum_34]
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10f0, 0x1030])
def g_542 : Nat := packedNum_35
def bds_542 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_542 : KnownBin bds_542 := by intro b hb; simp [bds_542] at hb
theorem sub_542 : ∀ b ∈ bds_542, m_542 &&& b.1 = b.1 := by intro b hb; simp [bds_542] at hb
theorem gl_542 : ∀ b ∈ bds_542, canon b.1 g_542 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_542] at hb
set_option maxRecDepth 10000 in
def f_542 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_542 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_542 : dagCheckRootsF m_542 g_542 bds_542 (dagRefF 1 (dagTraceF m_542 s_542 3 f_542) l_542 0) s_542 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_542_0 : treeBlockF 0 1 (dagCheckNodeF m_542 g_542 bds_542 1 (dagTraceF m_542 s_542 3 f_542) l_542) = true := by decide +kernel
theorem nc_542 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_542 g_542 bds_542 1 (dagTraceF m_542 s_542 3 f_542) l_542) k = true := fun _ h1 h2 => treeBlockF_at nb_542_0 h1 h2
theorem lb_542 : LowerBin m_542 s_542 g_542 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_542 sub_542 gl_542 rc_542 nc_542

set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020, 0x20202020, 0x20202020])
def m_606 : Nat := packedNum_36
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200020, 0x200020, 0x200020, 0x200020])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020, 0x2020, 0x2020, 0x2020])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x0, 0x20202020])
def s_606 : List Nat := [packedNum_37, packedNum_38, packedNum_39, 0x2020202020202020]
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x202020, 0x200020, 0x20])
def g_606 : Nat := packedNum_40
def bds_606 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 4, g_388)]
theorem kn_606 : KnownBin bds_606 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_388

theorem sub_606 : ∀ b ∈ bds_606, m_606 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_606 : ∀ b ∈ bds_606, canon b.1 g_606 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_606 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_606 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_606 : dagCheckRootsF m_606 g_606 bds_606 (dagRefF 0 (dagTraceF m_606 s_606 4 f_606) l_606 0) s_606 4 = true := by decide +kernel
theorem nc_606 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_606 g_606 bds_606 0 (dagTraceF m_606 s_606 4 f_606) l_606) k = true := by omega
theorem lb_606 : LowerBin m_606 s_606 g_606 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_606 sub_606 gl_606 rc_606 nc_606

set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
def m_611 : Nat := packedNum_41
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000, 0x10001000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000, 0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x0, 0x30003000])
def s_611 : List Nat := [packedNum_42, packedNum_43, packedNum_44, 0x3000300030003000]
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x10003000, 0x10001000, 0x1000])
def g_611 : Nat := packedNum_45
def bds_611 : List (Nat × List Nat × Nat × Nat) := [(m_397, s_397, 4, g_397)]
theorem kn_611 : KnownBin bds_611 := by
  intro b hb; simp only [bds_611, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_397

theorem sub_611 : ∀ b ∈ bds_611, m_611 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_611, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_611 : ∀ b ∈ bds_611, canon b.1 g_611 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_611, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_611 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_611 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_611 : dagCheckRootsF m_611 g_611 bds_611 (dagRefF 0 (dagTraceF m_611 s_611 4 f_611) l_611 0) s_611 4 = true := by decide +kernel
theorem nc_611 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_611 g_611 bds_611 0 (dagTraceF m_611 s_611 4 f_611) l_611) k = true := by omega
theorem lb_611 : LowerBin m_611 s_611 g_611 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_611 sub_611 gl_611 rc_611 nc_611

set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000, 0x30300000, 0x30300000])
def m_612 : Nat := packedNum_46
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x10100000, 0x10100000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300000, 0x300000, 0x300000, 0x300000])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x0, 0x30300000])
def s_612 : List Nat := [packedNum_47, packedNum_48, packedNum_49, 0x3030000030300000]
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x10300000, 0x10300000])
def g_612 : Nat := packedNum_50
def bds_612 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 4, g_388)]
theorem kn_612 : KnownBin bds_612 := by
  intro b hb; simp only [bds_612, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_388

theorem sub_612 : ∀ b ∈ bds_612, m_612 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_612, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_612 : ∀ b ∈ bds_612, canon b.1 g_612 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_612, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_612 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_612 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_612 : dagCheckRootsF m_612 g_612 bds_612 (dagRefF 0 (dagTraceF m_612 s_612 4 f_612) l_612 0) s_612 4 = true := by decide +kernel
theorem nc_612 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_612 g_612 bds_612 0 (dagTraceF m_612 s_612 4 f_612) l_612) k = true := by omega
theorem lb_612 : LowerBin m_612 s_612 g_612 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_612 sub_612 gl_612 rc_612 nc_612

set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030, 0x0, 0x30303030])
def m_613 : Nat := packedNum_51
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x300030, 0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030, 0x0, 0x3030])
def s_613 : List Nat := [packedNum_52, packedNum_53, packedNum_54, 0x3030303000000000]
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10303030, 0x0, 0x1030])
def g_613 : Nat := packedNum_55
def bds_613 : List (Nat × List Nat × Nat × Nat) := [(m_389, s_389, 4, g_389)]
theorem kn_613 : KnownBin bds_613 := by
  intro b hb; simp only [bds_613, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_389

theorem sub_613 : ∀ b ∈ bds_613, m_613 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_613, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_613 : ∀ b ∈ bds_613, canon b.1 g_613 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_613, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_613 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_613 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_613 : dagCheckRootsF m_613 g_613 bds_613 (dagRefF 0 (dagTraceF m_613 s_613 4 f_613) l_613 0) s_613 4 = true := by decide +kernel
theorem nc_613 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_613 g_613 bds_613 0 (dagTraceF m_613 s_613 4 f_613) l_613) k = true := by omega
theorem lb_613 : LowerBin m_613 s_613 g_613 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_613 sub_613 gl_613 rc_613 nc_613

set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040, 0x40404040, 0x40404040])
def m_621 : Nat := packedNum_56
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400040, 0x400040, 0x400040, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040, 0x4040, 0x4040, 0x4040])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x0, 0x40404040])
def s_621 : List Nat := [packedNum_57, packedNum_58, packedNum_59, 0x4040404040404040]
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x404040, 0x400040])
def g_621 : Nat := packedNum_60
def bds_621 : List (Nat × List Nat × Nat × Nat) := [(m_407, s_407, 4, g_407)]
theorem kn_621 : KnownBin bds_621 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_407

theorem sub_621 : ∀ b ∈ bds_621, m_621 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_621 : ∀ b ∈ bds_621, canon b.1 g_621 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_621 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_621 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_621 : dagCheckRootsF m_621 g_621 bds_621 (dagRefF 0 (dagTraceF m_621 s_621 4 f_621) l_621 0) s_621 4 = true := by decide +kernel
theorem nc_621 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_621 g_621 bds_621 0 (dagTraceF m_621 s_621 4 f_621) l_621) k = true := by omega
theorem lb_621 : LowerBin m_621 s_621 g_621 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_621 sub_621 gl_621 rc_621 nc_621

set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000, 0x50005000, 0x50005000])
def m_626 : Nat := packedNum_61
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000, 0x5000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x0, 0x50005000])
def s_626 : List Nat := [packedNum_42, packedNum_62, packedNum_63, 0x5000500050005000]
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x10005000, 0x10001000, 0x1000])
def g_626 : Nat := packedNum_64
def bds_626 : List (Nat × List Nat × Nat × Nat) := [(m_416, s_416, 4, g_416)]
theorem kn_626 : KnownBin bds_626 := by
  intro b hb; simp only [bds_626, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_416

theorem sub_626 : ∀ b ∈ bds_626, m_626 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_626, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_626 : ∀ b ∈ bds_626, canon b.1 g_626 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_626, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_626 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_626 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_626 : dagCheckRootsF m_626 g_626 bds_626 (dagRefF 0 (dagTraceF m_626 s_626 4 f_626) l_626 0) s_626 4 = true := by decide +kernel
theorem nc_626 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_626 g_626 bds_626 0 (dagTraceF m_626 s_626 4 f_626) l_626) k = true := by omega
theorem lb_626 : LowerBin m_626 s_626 g_626 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_626 sub_626 gl_626 rc_626 nc_626

set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000, 0x50500000, 0x50500000])
def m_627 : Nat := packedNum_65
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500000, 0x500000, 0x500000, 0x500000])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x0, 0x50500000])
def s_627 : List Nat := [packedNum_47, packedNum_66, packedNum_67, 0x5050000050500000]
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x10500000, 0x10500000])
def g_627 : Nat := packedNum_68
def bds_627 : List (Nat × List Nat × Nat × Nat) := [(m_407, s_407, 4, g_407)]
theorem kn_627 : KnownBin bds_627 := by
  intro b hb; simp only [bds_627, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_407

theorem sub_627 : ∀ b ∈ bds_627, m_627 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_627, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_627 : ∀ b ∈ bds_627, canon b.1 g_627 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_627, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_627 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_627 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_627 : dagCheckRootsF m_627 g_627 bds_627 (dagRefF 0 (dagTraceF m_627 s_627 4 f_627) l_627 0) s_627 4 = true := by decide +kernel
theorem nc_627 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_627 g_627 bds_627 0 (dagTraceF m_627 s_627 4 f_627) l_627) k = true := by omega
theorem lb_627 : LowerBin m_627 s_627 g_627 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_627 sub_627 gl_627 rc_627 nc_627

set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050, 0x0, 0x50505050])
def m_628 : Nat := packedNum_69
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x500050, 0x0, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050, 0x0, 0x5050])
def s_628 : List Nat := [packedNum_52, packedNum_70, packedNum_71, 0x5050505000000000]
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10505050, 0x0, 0x1010])
def g_628 : Nat := packedNum_72
def bds_628 : List (Nat × List Nat × Nat × Nat) := [(m_417, s_417, 4, g_417)]
theorem kn_628 : KnownBin bds_628 := by
  intro b hb; simp only [bds_628, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_417

theorem sub_628 : ∀ b ∈ bds_628, m_628 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_628, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_628 : ∀ b ∈ bds_628, canon b.1 g_628 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_628, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_628 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_628 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_628 : dagCheckRootsF m_628 g_628 bds_628 (dagRefF 0 (dagTraceF m_628 s_628 4 f_628) l_628 0) s_628 4 = true := by decide +kernel
theorem nc_628 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_628 g_628 bds_628 0 (dagTraceF m_628 s_628 4 f_628) l_628) k = true := by omega
theorem lb_628 : LowerBin m_628 s_628 g_628 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_628 sub_628 gl_628 rc_628 nc_628

set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x80808080, 0x80808080, 0x80808080])
def m_636 : Nat := packedNum_73
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800080, 0x800080, 0x800080, 0x800080])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080, 0x8080, 0x8080, 0x8080])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x0, 0x80808080])
def s_636 : List Nat := [packedNum_74, packedNum_75, packedNum_76, 0x8080808080808080]
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x808080, 0x800080])
def g_636 : Nat := packedNum_77
def bds_636 : List (Nat × List Nat × Nat × Nat) := [(m_426, s_426, 4, g_426)]
theorem kn_636 : KnownBin bds_636 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_426

theorem sub_636 : ∀ b ∈ bds_636, m_636 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_636 : ∀ b ∈ bds_636, canon b.1 g_636 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_636 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_636 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_636 : dagCheckRootsF m_636 g_636 bds_636 (dagRefF 0 (dagTraceF m_636 s_636 4 f_636) l_636 0) s_636 4 = true := by decide +kernel
theorem nc_636 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_636 g_636 bds_636 0 (dagTraceF m_636 s_636 4 f_636) l_636) k = true := by omega
theorem lb_636 : LowerBin m_636 s_636 g_636 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_636 sub_636 gl_636 rc_636 nc_636

set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0xa0a00000, 0xa0a00000, 0xa0a00000])
def m_642 : Nat := packedNum_78
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00000, 0xa00000, 0xa00000, 0xa00000])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0x0, 0xa0a00000])
def s_642 : List Nat := [packedNum_0, packedNum_79, packedNum_80, 0xa0a00000a0a00000]
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0xa00000, 0xa00000])
def g_642 : Nat := packedNum_81
def bds_642 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 4, g_388)]
theorem kn_642 : KnownBin bds_642 := by
  intro b hb; simp only [bds_642, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_388

theorem sub_642 : ∀ b ∈ bds_642, m_642 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_642, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_642 : ∀ b ∈ bds_642, canon b.1 g_642 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_642, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_642 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_642 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_642 : dagCheckRootsF m_642 g_642 bds_642 (dagRefF 0 (dagTraceF m_642 s_642 3 f_642) l_642 0) s_642 3 = true := by decide +kernel
theorem nc_642 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_642 g_642 bds_642 0 (dagTraceF m_642 s_642 3 f_642) l_642) k = true := by omega
theorem lb_642 : LowerBin m_642 s_642 g_642 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_642 sub_642 gl_642 rc_642 nc_642

set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def m_643 : Nat := packedNum_82
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a0, 0x0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0, 0x0, 0xa0a0])
def s_643 : List Nat := [packedNum_4, packedNum_83, packedNum_84, 0xa0a0a0a000000000]
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0, 0x0, 0x20])
def g_643 : Nat := packedNum_85
def bds_643 : List (Nat × List Nat × Nat × Nat) := [(m_389, s_389, 4, g_389)]
theorem kn_643 : KnownBin bds_643 := by
  intro b hb; simp only [bds_643, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_389

theorem sub_643 : ∀ b ∈ bds_643, m_643 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_643, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_643 : ∀ b ∈ bds_643, canon b.1 g_643 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_643, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_643 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_643 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_643 : dagCheckRootsF m_643 g_643 bds_643 (dagRefF 0 (dagTraceF m_643 s_643 4 f_643) l_643 0) s_643 4 = true := by decide +kernel
theorem nc_643 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_643 g_643 bds_643 0 (dagTraceF m_643 s_643 4 f_643) l_643) k = true := by omega
theorem lb_643 : LowerBin m_643 s_643 g_643 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_643 sub_643 gl_643 rc_643 nc_643

set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000000, 0xf0000000, 0xf0000000, 0xf0000000])
def m_661 : Nat := packedNum_86
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000000, 0x0, 0xf0000000])
def s_661 : List Nat := [packedNum_20, packedNum_8, packedNum_87, 0xf0000000f0000000]
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000000, 0x10000000, 0x10000000])
def g_661 : Nat := packedNum_88
def bds_661 : List (Nat × List Nat × Nat × Nat) := [(m_397, s_397, 4, g_397)]
theorem kn_661 : KnownBin bds_661 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_397

theorem sub_661 : ∀ b ∈ bds_661, m_661 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_661 : ∀ b ∈ bds_661, canon b.1 g_661 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_661 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_661 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_661 : dagCheckRootsF m_661 g_661 bds_661 (dagRefF 0 (dagTraceF m_661 s_661 4 f_661) l_661 0) s_661 4 = true := by decide +kernel
theorem nc_661 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_661 g_661 bds_661 0 (dagTraceF m_661 s_661 4 f_661) l_661) k = true := by omega
theorem lb_661 : LowerBin m_661 s_661 g_661 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_661 sub_661 gl_661 rc_661 nc_661

set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f000, 0x0, 0xf000f000])
def m_662 : Nat := packedNum_89
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000, 0x0, 0xf000])
def s_662 : List Nat := [packedNum_23, packedNum_12, packedNum_90, 0xf000f00000000000]
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1000f000, 0x0, 0x1000])
def g_662 : Nat := packedNum_91
def bds_662 : List (Nat × List Nat × Nat × Nat) := [(m_398, s_398, 4, g_398)]
theorem kn_662 : KnownBin bds_662 := by
  intro b hb; simp only [bds_662, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_398

theorem sub_662 : ∀ b ∈ bds_662, m_662 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_662, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_662 : ∀ b ∈ bds_662, canon b.1 g_662 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_662, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_662 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_662 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_662 : dagCheckRootsF m_662 g_662 bds_662 (dagRefF 0 (dagTraceF m_662 s_662 4 f_662) l_662 0) s_662 4 = true := by decide +kernel
theorem nc_662 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_662 g_662 bds_662 0 (dagTraceF m_662 s_662 4 f_662) l_662) k = true := by omega
theorem lb_662 : LowerBin m_662 s_662 g_662 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_662 sub_662 gl_662 rc_662 nc_662

set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
def m_693 : Nat := packedNum_92
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
def s_693 : List Nat := [packedNum_93, packedNum_94, packedNum_95, packedNum_96, 0xf0f00000f0f0]
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0x10f0, 0x1030])
def g_693 : Nat := packedNum_97
def bds_693 : List (Nat × List Nat × Nat × Nat) := [(m_542, s_542, 4, g_542)]
theorem kn_693 : KnownBin bds_693 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_542

theorem sub_693 : ∀ b ∈ bds_693, m_693 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_693 : ∀ b ∈ bds_693, canon b.1 g_693 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_693 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_693 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_693 : dagCheckRootsF m_693 g_693 bds_693 (dagRefF 0 (dagTraceF m_693 s_693 4 f_693) l_693 0) s_693 4 = true := by decide +kernel
theorem nc_693 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_693 g_693 bds_693 0 (dagTraceF m_693 s_693 4 f_693) l_693) k = true := by omega
theorem lb_693 : LowerBin m_693 s_693 g_693 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_693 sub_693 gl_693 rc_693 nc_693

set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
def m_716 : Nat := packedNum_98
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
def s_716 : List Nat := [packedNum_99, packedNum_100, packedNum_94, packedNum_101, 0x3030303030303030]
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x10303030, 0x10301030, 0x1030])
def g_716 : Nat := packedNum_102
def bds_716 : List (Nat × List Nat × Nat × Nat) := [(m_606, s_606, 5, g_606)]
theorem kn_716 : KnownBin bds_716 := by
  intro b hb; simp only [bds_716, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_606

theorem sub_716 : ∀ b ∈ bds_716, m_716 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_716, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_716 : ∀ b ∈ bds_716, canon b.1 g_716 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_716, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_716 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_716 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_716 : dagCheckRootsF m_716 g_716 bds_716 (dagRefF 0 (dagTraceF m_716 s_716 5 f_716) l_716 0) s_716 5 = true := by decide +kernel
theorem nc_716 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_716 g_716 bds_716 0 (dagTraceF m_716 s_716 5 f_716) l_716) k = true := by omega
theorem lb_716 : LowerBin m_716 s_716 g_716 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_716 sub_716 gl_716 rc_716 nc_716

set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
def m_722 : Nat := packedNum_103
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050, 0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x0, 0x50505050])
def s_722 : List Nat := [packedNum_99, packedNum_104, packedNum_93, packedNum_105, 0x5050505050505050]
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x10505050, 0x10501050, 0x1010])
def g_722 : Nat := packedNum_106
def bds_722 : List (Nat × List Nat × Nat × Nat) := [(m_621, s_621, 5, g_621), (m_626, s_626, 5, g_626), (m_627, s_627, 5, g_627), (m_628, s_628, 5, g_628)]
theorem kn_722 : KnownBin bds_722 := by
  intro b hb; simp only [bds_722, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_621
  · exact lb_626
  · exact lb_627
  · exact lb_628

theorem sub_722 : ∀ b ∈ bds_722, m_722 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_722, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_722 : ∀ b ∈ bds_722, canon b.1 g_722 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_722, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_722 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_722 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_722 : dagCheckRootsF m_722 g_722 bds_722 (dagRefF 1 (dagTraceF m_722 s_722 6 f_722) l_722 0) s_722 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_722_0 : treeBlockF 0 1 (dagCheckNodeF m_722 g_722 bds_722 1 (dagTraceF m_722 s_722 6 f_722) l_722) = true := by decide +kernel
theorem nc_722 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_722 g_722 bds_722 1 (dagTraceF m_722 s_722 6 f_722) l_722) k = true := fun _ h1 h2 => treeBlockF_at nb_722_0 h1 h2
theorem lb_722 : LowerBin m_722 s_722 g_722 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_722 sub_722 gl_722 rc_722 nc_722

set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0])
def m_728 : Nat := packedNum_107
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0, 0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0, 0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def s_728 : List Nat := [packedNum_36, packedNum_108, packedNum_109, packedNum_110, 0xa0a0a0a0a0a0a0a0]
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0, 0xa000a0, 0x20])
def g_728 : Nat := packedNum_111
def bds_728 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 4, g_388), (m_606, s_606, 5, g_606), (m_636, s_636, 5, g_636), (m_642, s_642, 4, g_642), (m_643, s_643, 5, g_643)]
theorem kn_728 : KnownBin bds_728 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_388
  · exact lb_606
  · exact lb_636
  · exact lb_642
  · exact lb_643

theorem sub_728 : ∀ b ∈ bds_728, m_728 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_728 : ∀ b ∈ bds_728, canon b.1 g_728 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9086601f, 0x43741a20, 0xdd932a98, 0x43f21])
set_option maxRecDepth 10000 in
def f_728 : Nat → Nat × Nat := unpackForestF packedNum_112 3 10
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x870a8601, 0x489121d3, 0x24])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x710cc01f, 0x3f70ed03, 0xc3420920, 0x1a4c5530])
set_option maxRecDepth 10000 in
def l_728 : Nat → Nat → Option Nat := unpackLinksF packedNum_113 packedNum_114 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_728 : dagCheckRootsF m_728 g_728 bds_728 (dagRefF 9 (dagTraceF m_728 s_728 6 f_728) l_728 0) s_728 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_728_0 : treeBlockF 0 9 (dagCheckNodeF m_728 g_728 bds_728 9 (dagTraceF m_728 s_728 6 f_728) l_728) = true := by decide +kernel
theorem nc_728 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_728 g_728 bds_728 9 (dagTraceF m_728 s_728 6 f_728) l_728) k = true := fun _ h1 h2 => treeBlockF_at nb_728_0 h1 h2
theorem lb_728 : LowerBin m_728 s_728 g_728 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_728 sub_728 gl_728 rc_728 nc_728

set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0])
def m_733 : Nat := packedNum_115
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0, 0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0, 0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0x0, 0xc0c0c0c0])
def s_733 : List Nat := [packedNum_56, packedNum_116, packedNum_117, packedNum_118, 0xc0c0c0c0c0c0c0c0]
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0, 0xc000c0])
def g_733 : Nat := packedNum_119
def bds_733 : List (Nat × List Nat × Nat × Nat) := [(m_621, s_621, 5, g_621)]
theorem kn_733 : KnownBin bds_733 := by
  intro b hb; simp only [bds_733, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_621

theorem sub_733 : ∀ b ∈ bds_733, m_733 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_733, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_733 : ∀ b ∈ bds_733, canon b.1 g_733 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_733, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_733 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_733 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_733 : dagCheckRootsF m_733 g_733 bds_733 (dagRefF 0 (dagTraceF m_733 s_733 4 f_733) l_733 0) s_733 4 = true := by decide +kernel
theorem nc_733 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_733 g_733 bds_733 0 (dagTraceF m_733 s_733 4 f_733) l_733) k = true := by omega
theorem lb_733 : LowerBin m_733 s_733 g_733 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_733 sub_733 gl_733 rc_733 nc_733

set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000, 0xf000f000, 0xf000f000])
def m_738 : Nat := packedNum_120
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000, 0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x0, 0xf000f000])
def s_738 : List Nat := [packedNum_61, packedNum_41, packedNum_121, packedNum_122, 0xf000f000f000f000]
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x1000f000, 0x10001000, 0x1000])
def g_738 : Nat := packedNum_123
def bds_738 : List (Nat × List Nat × Nat × Nat) := [(m_611, s_611, 5, g_611)]
theorem kn_738 : KnownBin bds_738 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_611

theorem sub_738 : ∀ b ∈ bds_738, m_738 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_738 : ∀ b ∈ bds_738, canon b.1 g_738 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_738 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_738 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_738 : dagCheckRootsF m_738 g_738 bds_738 (dagRefF 0 (dagTraceF m_738 s_738 5 f_738) l_738 0) s_738 5 = true := by decide +kernel
theorem nc_738 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_738 g_738 bds_738 0 (dagTraceF m_738 s_738 5 f_738) l_738) k = true := by omega
theorem lb_738 : LowerBin m_738 s_738 g_738 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_738 sub_738 gl_738 rc_738 nc_738

set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000, 0xf0f00000, 0xf0f00000])
def m_739 : Nat := packedNum_124
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000, 0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0x0, 0xf0f00000])
def s_739 : List Nat := [packedNum_65, packedNum_46, packedNum_125, packedNum_126, 0xf0f00000f0f00000]
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0x10f00000, 0x10f00000])
def g_739 : Nat := packedNum_127
def bds_739 : List (Nat × List Nat × Nat × Nat) := [(m_612, s_612, 5, g_612)]
theorem kn_739 : KnownBin bds_739 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_612

theorem sub_739 : ∀ b ∈ bds_739, m_739 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_739 : ∀ b ∈ bds_739, canon b.1 g_739 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_739 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_739 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_739 : dagCheckRootsF m_739 g_739 bds_739 (dagRefF 0 (dagTraceF m_739 s_739 5 f_739) l_739 0) s_739 5 = true := by decide +kernel
theorem nc_739 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_739 g_739 bds_739 0 (dagTraceF m_739 s_739 5 f_739) l_739) k = true := by omega
theorem lb_739 : LowerBin m_739 s_739 g_739 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_739 sub_739 gl_739 rc_739 nc_739

set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0, 0x0, 0xf0f0f0f0])
def m_740 : Nat := packedNum_128
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0, 0x0, 0xf0f0])
def s_740 : List Nat := [packedNum_69, packedNum_51, packedNum_129, packedNum_130, 0xf0f0f0f000000000]
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10f0f0f0, 0x0, 0x1030])
def g_740 : Nat := packedNum_131
def bds_740 : List (Nat × List Nat × Nat × Nat) := [(m_613, s_613, 5, g_613), (m_628, s_628, 5, g_628), (m_643, s_643, 5, g_643), (m_662, s_662, 5, g_662)]
theorem kn_740 : KnownBin bds_740 := by
  intro b hb; simp only [bds_740, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_613
  · exact lb_628
  · exact lb_643
  · exact lb_662

theorem sub_740 : ∀ b ∈ bds_740, m_740 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_740, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_740 : ∀ b ∈ bds_740, canon b.1 g_740 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_740, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd082601f, 0x41742620, 0xdd902c70, 0x41f20])
set_option maxRecDepth 10000 in
def f_740 : Nat → Nat × Nat := unpackForestF packedNum_132 3 10
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7104c01f, 0x1f706d01, 0xc4c20d20, 0x1a4058e0])
set_option maxRecDepth 10000 in
def l_740 : Nat → Nat → Option Nat := unpackLinksF packedNum_113 packedNum_133 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_740 : dagCheckRootsF m_740 g_740 bds_740 (dagRefF 9 (dagTraceF m_740 s_740 6 f_740) l_740 0) s_740 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_740_0 : treeBlockF 0 9 (dagCheckNodeF m_740 g_740 bds_740 9 (dagTraceF m_740 s_740 6 f_740) l_740) = true := by decide +kernel
theorem nc_740 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_740 g_740 bds_740 9 (dagTraceF m_740 s_740 6 f_740) l_740) k = true := fun _ h1 h2 => treeBlockF_at nb_740_0 h1 h2
theorem lb_740 : LowerBin m_740 s_740 g_740 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_740 sub_740 gl_740 rc_740 nc_740

set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0, 0xf0f0f0f0])
def m_741 : Nat := packedNum_134
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0])
def s_741 : List Nat := [packedNum_135, packedNum_136, packedNum_137, packedNum_30, packedNum_138]
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10f010f0, 0x1030])
def g_741 : Nat := packedNum_139
def bds_741 : List (Nat × List Nat × Nat × Nat) := [(m_542, s_542, 4, g_542)]
theorem kn_741 : KnownBin bds_741 := by
  intro b hb; simp only [bds_741, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_542

theorem sub_741 : ∀ b ∈ bds_741, m_741 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_741, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_741 : ∀ b ∈ bds_741, canon b.1 g_741 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_741, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_741 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_741 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_741 : dagCheckRootsF m_741 g_741 bds_741 (dagRefF 0 (dagTraceF m_741 s_741 4 f_741) l_741 0) s_741 4 = true := by decide +kernel
theorem nc_741 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_741 g_741 bds_741 0 (dagTraceF m_741 s_741 4 f_741) l_741) k = true := by omega
theorem lb_741 : LowerBin m_741 s_741 g_741 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_741 sub_741 gl_741 rc_741 nc_741

set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0])
def m_757 : Nat := packedNum_140
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
def s_757 : List Nat := [packedNum_103, packedNum_98, packedNum_141, packedNum_92, packedNum_142, 0xf0f0f0f0f0f0f0f0]
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x10f0f0f0, 0x10f010f0, 0x1030])
def g_757 : Nat := packedNum_143
def bds_757 : List (Nat × List Nat × Nat × Nat) := [(m_611, s_611, 5, g_611), (m_612, s_612, 5, g_612), (m_621, s_621, 5, g_621), (m_661, s_661, 5, g_661), (m_693, s_693, 5, g_693), (m_716, s_716, 6, g_716), (m_722, s_722, 7, g_722), (m_728, s_728, 7, g_728), (m_733, s_733, 5, g_733), (m_738, s_738, 6, g_738), (m_739, s_739, 6, g_739), (m_740, s_740, 7, g_740), (m_741, s_741, 5, g_741)]
theorem kn_757 : KnownBin bds_757 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_611
  · exact lb_612
  · exact lb_621
  · exact lb_661
  · exact lb_693
  · exact lb_716
  · exact lb_722
  · exact lb_728
  · exact lb_733
  · exact lb_738
  · exact lb_739
  · exact lb_740
  · exact lb_741

theorem sub_757 : ∀ b ∈ bds_757, m_757 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_757 : ∀ b ∈ bds_757, canon b.1 g_757 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_757 : Nat → Nat × Nat := unpackForestF 0x7befaf3bf 1 6
set_option maxRecDepth 10000 in
def l_757 : Nat → Nat → Option Nat := unpackLinksF 0xa28a28301 0x13b7baacce3f 6 3 6 3 4
set_option maxHeartbeats 0 in
theorem rc_757 : dagCheckRootsF m_757 g_757 bds_757 (dagRefF 5 (dagTraceF m_757 s_757 8 f_757) l_757 0) s_757 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_757_0 : treeBlockF 0 5 (dagCheckNodeF m_757 g_757 bds_757 5 (dagTraceF m_757 s_757 8 f_757) l_757) = true := by decide +kernel
theorem nc_757 : ∀ k, 0 ≤ k → k < 5 → (dagCheckNodeF m_757 g_757 bds_757 5 (dagTraceF m_757 s_757 8 f_757) l_757) k = true := fun _ h1 h2 => treeBlockF_at nb_757_0 h1 h2
theorem lb_757 : LowerBin m_757 s_757 g_757 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_757 sub_757 gl_757 rc_757 nc_757

set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
def m_762 : Nat := packedNum_144
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
def s_762 : List Nat := [packedNum_145, packedNum_146, packedNum_147, packedNum_148, packedNum_149, packedNum_150, 0xffffffffffffffff]
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x11ffffff, 0x1fff1fff, 0x1f3f])
def g_762 : Nat := packedNum_151
def bds_762 : List (Nat × List Nat × Nat × Nat) := [(m_757, s_757, 9, g_757)]
theorem kn_762 : KnownBin bds_762 := by
  intro b hb; simp only [bds_762, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_757

theorem sub_762 : ∀ b ∈ bds_762, m_762 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_762, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_762 : ∀ b ∈ bds_762, canon b.1 g_762 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_762, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_762 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_762 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_762 : dagCheckRootsF m_762 g_762 bds_762 (dagRefF 0 (dagTraceF m_762 s_762 9 f_762) l_762 0) s_762 9 = true := by decide +kernel
theorem nc_762 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_762 g_762 bds_762 0 (dagTraceF m_762 s_762 9 f_762) l_762) k = true := by omega
theorem lb_762 : LowerBin m_762 s_762 g_762 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_762 sub_762 gl_762 rc_762 nc_762

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 10 := by
  exact lb_762

def wg : List Gate := [⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [11, 15]⟩]
def witness : Circuit := ⟨wg, 16⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_107700__k10
theorem PEqualNP.Outside.V_meta_107700__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049375897024656071196672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733164964049375897024656071196672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_107700__k10.witness, PEqualNP.Outside.V_meta_107700__k10.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_107700__k10.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_107700__k10.size_from_lowerBin_plain PEqualNP.Outside.V_meta_107700__k10.targetTable 10 PEqualNP.Outside.V_meta_107700__k10.root_lb
