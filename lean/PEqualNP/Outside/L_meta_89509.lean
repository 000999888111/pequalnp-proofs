import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89509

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

def m_0 : Nat := 0xa000a000a000a0
def s_0 : List Nat := [0x20002000200020, 0xa0000000a0, 0xa000a0]
def g_0 : Nat := 0x20002000a0
def ep_0 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa000a000a000a0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa000a000a000a0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa000a000a000a00
def s_1 : List Nat := [0x200020002000200, 0xa0000000a00, 0xa000a00]
def g_1 : Nat := 0x20002000a00
def ep_1 : Nat := 0x200080000000200000008000000000000000000000000000000000000000200020000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x2222000022220000
def s_2 : List Nat := [0x202000002020000, 0x22000000220000, 0x22220000]
def g_2 : Nat := 0x2000002220000
def ep_2 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x2222000022220000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x2222000022220000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x2222222200000000
def s_3 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_3 : Nat := 0x2022200000000
def ep_3 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x2222222200000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x2222222222222222
def s_4 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_4 : Nat := 0x2022202220222
def ep_4 : Nat := 0x220000000000220000000000002002000200020000202000200020000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x2222222222222222 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_4 : ∀ b ∈ bds_4, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := fun _ => []
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xa0a0a0a0a0a0a0a
def s_5 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_5 : Nat := 0x2020202020a0a
def ep_5 : Nat := 0x200080800000200000008080002000000000000000000000000000000020202020200000000000000000000
theorem epk_5 : ep_5 = edgePack 0xa0a0a0a0a0a0a0a g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_5 : ∀ b ∈ bds_5, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xa0a0a0a0a0a0a0a0
def s_6 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_6 : Nat := 0x20002000a0
def ep_6 : Nat := 0x200080000000200000008000000020002000a0000000000000000000000020002000000000000000000000
theorem epk_6 : ep_6 = edgePack 0xa0a0a0a0a0a0a0a0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xc0c0c0c0c0c0c0c0
def s_7 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_7 : Nat := 0x404040404040c0
def ep_7 : Nat := 0x4000008000004000000000800040000000000080000000000000000000000000000000000040404040404000
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c0c0c0c0c0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xaa00aa00aa00aa
def s_8 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_8 : Nat := 0x20022002200aa
def ep_8 : Nat := 0x20008800000020000000880000000000000000000200000000000000020022002200000000000000000000
theorem epk_8 : ep_8 = edgePack 0xaa00aa00aa00aa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaa00aa00aa00aa00
def s_9 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_9 : Nat := 0x20002000a00
def ep_9 : Nat := 0x2000800000002000000080000000000000000000000020002000a0000000200020000000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc00
def s_10 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_10 : Nat := 0x400440044004c00
def ep_10 : Nat := 0x4000080000004000000008000000000000000000040000000000080000000000000000000400440044004000
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_10_2 (Nat.sub p 64)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 64 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f0
def s_11 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_11 : Nat := 0x500070007000f0
def ep_11 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000050004000400000
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f00
def s_12 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_12 : Nat := 0x500070007000f00
def ep_12 : Nat := 0x200080000000200000008000000000000000000000000000000000000000200020000000500040004000000
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaa0000aaaa0000
def s_13 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_13 : Nat := 0x2000002220000
def ep_13 : Nat := 0x220000000000000000000000002000000200000000200000200000000020000022200000000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaa0000aaaa0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x3333000033330000
def s_14 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_14 : Nat := 0x1113000013330000
def ep_14 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000001110000010000000
theorem epk_14 : ep_14 = edgePack 0x3333000033330000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f00000
def s_15 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_15 : Nat := 0x1050000050700000
def ep_15 : Nat := 0x4020000000000000000000000040000000200000000000000000000010000000002000001050000050400000
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f00000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_15_2 (Nat.sub p 64)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 64 bds_15 (dagTraceF m_15 s_15 5 f_15) (cur_15 0) s_15 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff000000
def s_16 : List Nat := [0x5500000055000000, 0x3300000033000000, 0xf0000000f000000, 0xff000000]
def g_16 : Nat := 0x1500000057000000
def ep_16 : Nat := 0x4200000000000000000000000000000000000000040000000200000010000000020000001500000054000000
theorem epk_16 : ep_16 = edgePack 0xff000000ff000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_16_2 (Nat.sub p 64)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 64 bds_16 (dagTraceF m_16 s_16 5 f_16) (cur_16 0) s_16 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 64 (dagTraceF m_16 s_16 5 f_16) cur_16) i = true := nj_16_1
theorem lb_16 : LowerBin m_16 s_16 g_16 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa00000000
def s_17 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_17 : Nat := 0x2022200000000
def ep_17 : Nat := 0x220000000000002002000000000000202000000000000020222000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x3333333300000000
def s_18 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_18 : Nat := 0x1113133300000000
def ep_18 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_18 : ep_18 = edgePack 0x3333333300000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f000000000
def s_19 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_19 : Nat := 0x1050507000000000
def ep_19 : Nat := 0x4020000000000040002000000000000000000000000010000020000000001050504000000000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_19_2 (Nat.sub p 64)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 64 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff0000000000
def s_20 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_20 : Nat := 0x1500570000000000
def ep_20 : Nat := 0x4200000000000000000000000000040002000000000010000200000000001500540000000000
theorem epk_20 : ep_20 = edgePack 0xff00ff0000000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_20_2 (Nat.sub p 64)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 64 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff000000000000
def s_21 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_21 : Nat := 0x1557000000000000
def ep_21 : Nat := 0x42000000000000040200000000000010020000000000001554000000000000
theorem epk_21 : ep_21 = edgePack 0xffff000000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 64 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaaaaaaaaaaaaaa
def s_22 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_22 : Nat := 0x2022202220aaa
def ep_22 : Nat := 0x2200888000002200000088800020020002000a00002020002000a0000020222022200000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaaaaaaaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_13, s_13, 5, g_13), (m_6, s_6, 5, g_6), (m_5, s_5, 5, g_5), (m_9, s_9, 5, g_9), (m_8, s_8, 5, g_8), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_13
  · exact lb_6
  · exact lb_5
  · exact lb_9
  · exact lb_8
  · exact lb_17
  · exact lb_3
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x28a0cc01 0x1f2f3e523c94791931f2e3a5c6c98c9a9734193e9eb93d3219e3b3c6f153ce9ba52f5a4ef13da219c3b386e90bd615ac274846d06c40b801f 10 1023 5 31 10 1023 15 32767
def f_22 : Nat → Nat × Nat := unpackForestF 0xddf 1 5
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 2 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 2 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 2 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 2 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccccccccccc
def s_23 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_23 : Nat := 0x444444444444ccc
def ep_23 : Nat := 0x4000088800004000000008880040000000000080040000000000080000000000000000000444444444444000
theorem epk_23 : ep_23 = edgePack 0xcccccccccccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_10, s_10, 6, g_10)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_10
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 6 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f0
def s_24 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_24 : Nat := 0x10505070507050f0
def ep_24 : Nat := 0x40200080000040200000008000400020002000a0000000000000000010000020002000001050504050405000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f0 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_15, s_15, 6, g_15), (m_19, s_19, 6, g_19), (m_6, s_6, 5, g_6), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_15
  · exact lb_19
  · exact lb_6
  · exact lb_11
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee0370188cc4062031017c3a07d0028013c19e04f027033809c04d066813409a04c06601300980490e4812406c994880a6001 0x1f0400a0d2826346094928232460604e4221310184a4211210801281e0460740781c0120689001914c0604e03a45a0e115836356040924352410cc8e43215a0c05582f1390b84b82c1220a81582904e06c0d01702e050540060440125300a15c0209000714c0184e01535a04cd581225a0449581024a03c9180395e00e5480e14a0345180493a0304e40493602c4c404926024158050460100f80302641517d024573f0d7cfb35b3d4d5cef3533b0d2ce734739097c03a5e38896cdd25a35c95cc32562f094c03a522ec92cb524a2c891ca52462848fc8e23e2248ec04a3a2188dc04a3620c8cc6e232198558551461204f83b0560581180203ef34d3fb6347eb093fab24be4891f73243d448ef4c237d1c53f27147ab04de5c12f95c49e4b04f87811d7903745c0bd0b02700405c0001f 13 8191 6 63 11 2047 22 4194303
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0540270ad1542a0521240404708e0163282484710e018230041080084100200400420801000100000000000 0x7ed411a547a5723b5d70d5492598c9441d5e0753a29490750a2141864ea1136094a825268217a00467c0d9e02e4a11120347294118346e541305442110d03c5a4c1a128300b101343e09189503c090e8345a8e0e13456d4132544e5012140 11 2047 5 31 10 1023 18 262143
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb87686c0d42a81486904e29c0c3d803005c2b81702c1580b0150aa0540a80298400420801002000200000000 0x58130be250180b1001a1f024b82a078090e81a58238380699516b1a2b613569e49380906f11cdd15ab62ad684e6c897571227c0ad58138d81a0502ea62a06011024a65435aa46ad4496a812b4f24a9c48c0e5781ca94d14a9828c124ea589c849369426212499e02b170460807d24098249c03b50 11 2047 5 31 11 2047 19 524287
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41892f15e0bc1782f05a2b41682d0581b01602c05236dcd81a0b40680d0190b202223846088210010801000 0x403447f468f04d1f81a2c2442d088f2d71e1283a24472688e28d1c01a40b5e7d6a4f8d29eda32ba4603abcf4569dcab01d5276294ea519cc9f3793d2c08c094e00fa836b5d636aaa2965b12881d5e03a9cd65240ea13514169274d04d8129502526670bc80118a81b0482e280884e0d1912813034622a04615088220403c 11 2047 5 31 10 1023 19 524287
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b205e3bc1782c1d80ac3582b0522a4138a704a2522a0121240480618c01801ca3806082504000400000 0x9e488f08f1d1224912490048e891268924c824724792a92a51234914c7125920531c09e5035a9f6ac0797a752d4e25603ca53693661254ba469648b26912291f37a3d5928d22498b823478268d6890a4d231a6027444b49916552289e0604c73498098e211184414c870990a4f1bda6423444a498094f02c2641144 11 2047 5 31 10 1023 19 524287
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e07e878376174174072170152f5205204c34c04c04c04c04c04254014004003e13e03e01d1182161141086042002 0x3b6cc13646a264c0154bf14cbe144bd13c44064aa3545a2542f054b01447414cb035c74244ba45eb9345692564d23e0395eb815ab715603952aa145b613e0493a0493676132430560e03eaa248b415cb305cb035c04a5caf250ae15cad05c03b5004a4c03c5eb145aac45603c52ab356aa34e04a4d9824904a45a9241a823968156a714e4c12e42056a604e0d02e8d238722307112070130a43548c2486f24004a34a3134a20349534403a348225c94234 12 4095 5 31 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec38ab10620c4188310528a4138a704e088b102203e37c0f81a2b40604c01802c2580b014103304000400000 0xdf2445d246e1156d6155b814ae0146de13e0493a049367a13232046dc46cdb36cda36003a6cd6258c1250d916cd806cd125cce250b035cd025ccd250c915cc605c7835cd125cd0250ce35ccd35004a5cc815cc505c5c13631036c9250c8150c6250c5150d645ebd45dd535ed435dd335cac355d2352cf25e04a5d04a5c9d25904a55cc252cb251ca250c715e5b136c405e30036c215c 11 2047 5 31 11 2047 20 1048575
def cc_24_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xac15827444a88110209c10820dada1340662c49792694668c0c59712e05c0b80e91c03804a88106a00c00000 0x74b9012587f92a00e94009470812307f0aa3f41514049804a444e91e0168e00b4687a2302a0a61444f02a0981203c2991e00e4d028078fa46c7c9360129a0094c8f82604f91e0128d1ee2d85213c7b03604c0f009470802303c1180124e0fe260049383f0983d0d50094907d24001d1e3cc8e1e446803a307889a3c00d0be488049441a0222a0950094907c2404c11e3b88e1da468762302f0aa13c4f0660a81003c3a1a23ac970094b004a54751282e4920094707b230748ae3a0171c64d003a607092a398551ca0a8c2154719b6358d90d64c80393c228322c0d70094b878250 11 2047 4 15 11 2047 21 2097151
def cc_24_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b026c09b026c0980e600854d86461014ce53014c05301481492520148012003a386221800600150c54015003870e002c302240800200002 0x470902362981d01c01e2f00f14a4e6ad2625a9212b48c9380949a04a45911214848e6402b51f156024a2c784d63a09a0d0458d01a8b80763202a05c5fbaa2b812d7c0b6b77435a025abdc8d580b6a77134b025a381697c074bd6f25bb592d5a495eca4ac05a5301d2958492e984954b247a092301657e7a2af381479b89f8124de6625e8e12d99093ca44940b0bd180460241b0120980402c05c5e02dad012d580968a03a5e02d2d016958074a404a45898a2c3c4b62c24a058560241f264920096b90f358025aa450d422669004a5c891284344f2220b89902402dad012d58074bc05a5a02d2b00e94a1e4950e24602caf4345180926c0492602c2b0120f80b8be05c57025af80ed78096b605b5a025ab812d58096a603b52025a5c54d280968e04b460252f81296c0b4b404a570252b01294c0949604a4702caf81655e2028e0493f8609e8124dc0926a0492f024938161580907c0482e581a60129321248003a5c8512c420950074a0ba248838aa418150c4488039441b8224109b1704d0ac264819302ac910c62c8611441c0320d81120069804a4c 14 16383 6 63 11 2047 21 2097151
def cc_24_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc6c7a8a739c2616ed83601715c13440d003c4f03c0f03c0e13802c0801104010004000000000000 0x2554a026c4ea68982649fa60959249f06c048148e044040148d8440243403814030140275c9e3509da5c4c258972549d2509ca482c92c068548d04402814951349a0240201438a349b2549aa4c489349a0244892c02444018140245c01e5001f5e98b5a9835601f5297b4a9734696a5a96256959564893e9512e8c8469415c92b50 10 1023 4 15 10 1023 20 1048575
def cc_24_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590320602c01802d1da0a8750290d20a41482714e09c128948a23440804f09e0382700e01c038013010801 0xaf92e544492ba4795c124a39a25544d29e069572444d092538092aa2795224aa892353c4f29c0316035aaf1ab00e97ab64b55a25601d29518916b247d5823d9c8a2a604b6ac25554126a9892d404929a04c10016a31240121523c0880485c01da851c8f0078bd4a45aa4a2b00f14a906ad4634ea292d51095a864734214d970a283c0581402803924 11 2047 5 31 11 2047 21 2097151
def cc_24_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x96025809602502834586260057c15e055c747411c0344cc433100ac62b00ac02b0078d1d04587160058016001cf060418006000840008000 0x5f0d401e05400ed7803b4e614d2403b42610d058325e608919201596045440493d0124d57f1295f8174300555f40f4420355ec0961b45f00f17a1945b85116a0e4577e9159f345300f149ed35679c97de625b78095dda25376093c04a4d74892d4c24973c91c04a4573090dc12416dc8e5b115f6b855dad14f698535a3147294515961356344bd861275e81591802e0580592803400e910049545e09b15b268524991772605209117606c49c11003b5e016d756a35500ed496034a514d1804a5601295403a3d2804f52d13500e179260460120d80582605405804c5e01717404b5e012d4804a5e5cc97403a4e00e9095e23a5108d80495e0125489f12d4b04940485e00e139240360120981301650cd512105458809005b6c5a0d917024c00e8f00483401609005a565a09555b24a5b891805a3e5b48f49d12d5b04940385e48011804836016098120160120d16a35800e9b1682580169400486c016170048245a117805c5d59cd754935500e97405a490169056615d4c05540585e0121700384e47c0d80482604405947344518d516424c58c4916202400e8d152134 14 16383 6 63 11 2047 22 4194303
def cc_24_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0762d0b22c8302c030087df270dc0701b16c1b060cdb304c0300c02c4b00a420080200801104001 0x24014cf12808c0523807822014c809e084053344a01e054d122d68115b3e6b59d356c8924e70906724739b231cc8ab6604fb1c25d7b056cb8274680b836029901440d00a63c51009268190140c00a6408c31e2781d01c025ae654d43284b898258c992a648943224904c154c70a20b80b02e0289a1244d11c012d73186b004b54c59a8628d20094b989250c40ae61c0f0094998015c 10 1023 4 15 11 2047 21 2097151
def cc_24_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c18c08c08c08c08c08c06736606606036006005275204c33a93433403403213203012e110f1001000a3081061022001 0x6fcd40078bc03c52e01ad6f8d5b7a69c04b4d025a2ef0d0b764b5ba25602522ea45355028b9112ddc892dfc15a4207db80261980b0129736a4a0ae15c01e2e6d9163688a803c50d99aa69c533640a99a14401c9a0ac053608d9ab468562326bd183406c868144cc89a0c019054028a7154cc0a20a40515c2b89a124571226b1158076bdab35ad51ab00ed4b5249204a3dd411c8128d724463a715e5389b62049afa0ad1d02ed29ae29c533480b8280141380a6849404c02825014 12 4095 5 31 11 2047 21 2097151
def cc_24_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x843009f13c2672cc16b2b2542a814127142c841081c53806c4b29512a0540a8114220440790e11c003800000 0x57490009479ca2300252672490009499c8240025ae71cd43be4b803a58ef12a00e943ba489dc124ed812564d73ae4b004a54de9247644d246059ce234ea89251c8c3aa49955240a792075cd72b06a004a54eb122750493a6049c345ce89ae0129339a481d005ce7126560d639a6a9bc3480252e4880f2be489ca344ae91a7244d3900695d250e28ae268493966bdc735201d2f71896b884ac03a52e191f5608f73628b9513dc489ae484b78424a35016 11 2047 4 15 11 2047 21 2097151
def cc_24_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45a40a40a027b37a07817807807807806886806806616606604514404404024004003081ca1c016316016016000b000 0x20135c800971ff2502b8571fc05c7f4541fc050835179f745d830d7a0b25e01297404a5c56c96404a5582494a0825181c9420415e80c5760215c2b0555fe1526744d5fb05e0e0059f935c00f5b1f85647c5191f735c7d88e1f52347d04d184064012d3003b5e00ed39f234900ed09f13416ec965f02510128f404a357bc575a01556b04f4ab1357b81798204649c0b836016012971eb15c00f171ec4587a915003c507a4d5004a4c72c901e8054580d6004b54700d2005a5c56c96005a54718941bb2484980f12002c6fc92003a344940b1e546c0131a004c64791181e336c57892004a446f88e1e216c7841b12402c 12 4095 5 31 11 2047 22 4194303
def cc_24_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2bc0bc0a85a4190584384080180058a580580580580580388380302243240105100082080080002000000000000000 0x24a35f91cd76433577e8d5403b4f900d1c05a5f0129763e25b5ac96405a570129563d2538e894403a4f01692c05a4700e90e3423b0168de3315f8c05762c15730c5540394f8a451e2513787c4bc0592700e1780384e5e80d8058260ec05a1a46800f18218454874d521c0547e4d521a56c835591f246400ed71850640129715d2502b857217124860d5a0d3550128f6162390128d5c623167c515ab13d8544d43a01600f1b20d4587e11421336c8489b2112608405b20f06c828942011505751720615c8005420a35c0129720515c7fc541fd05c6784d43901681857205150 12 4095 6 63 11 2047 22 4194303
def cc_24_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0d29a504a077ee85c8b816e2d857bac3580b0115220440844db1b036060cc01802a6324588a112220438807 0x16db16d3600129923f25400e1b0058245b4da005b640129b00386c0160d003824016d6805b5600e97a3624a8f091805a3e5b48f62212d8ec4940385e604118048360160980382411805804a446000d004b5c00e090039508e51b23826c56c9a2372648d89817f0448d4090c716400e130410148a0d363234501293631249012916222418ac558c71468844b97e0363205722f46c8b8db005a6c8b4980c715c8a81b22b15c8a81b0400145f0110038340fc0522846c89d1a0ac4648991819d36416c590420445ec0d03e0140f40500495c00e0900494400e5422426c2749a2232648889822116c8800903c014 11 2047 4 15 11 2047 22 4194303
def cc_24_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc802f0c98926008a3a2807c396a25a0138c4e0108c42010803f0cfc03f00f81371c5e0140c500140028a0a0024109000c603000c0000c000 0x988d6a6135600e97a6025a88c95803a5297c9299324697851a200564d00f88f02e01717ea8457012d7c05b5ba9cd6804b57a94d5805b53a90d2c04b4701697c03a5ea8896e9e25aa7095e9825601694c03a52a5092e7f24a9f891e7424601657a671460124d80492601617e1f05763411d3703f0120de6402f2380b6630279740944801501717805b5a012d5804b4500e97805a5a01695803a52012914059560124f98a0456300b65b02500ed7805b5a016d5803b52630d2a5934601696804a560165580492e016179870460120d80482601717c05c57012d7c03b5e012d6c05b5a012d5c04b56012d4c03b52012d2e5a34a012d1c04b4601297c04a5b01696804a5701295804a5301292c04a470165580493e0124b80585f01615d860470120fe5803d0120dc048350120bc0482700ed7803b4e01297405a5901295405a510168d65615d9405564f13500e1180582e950d765035501297405a5901295405a5100e5780394e9384d80592600e1180582e012972512502b4170ad34400f1725245894115003c5093cd524e15493413003b5f00ed5c03b4f00ed3403b47954d1403a5f00e96c03a5700e94c03a4f00e93403a4b01692403a4701291403a4300e90405a3b0168dc0395f00e55c0394f00e5340394794c5164c1370164bc0592700e158038460160ba0c36400e13183034908d5a0c34601293649249012916362418e48e62814d92051447016828d724646c830d7005a6c9149824416c9041b24235c9041b182034 14 16383 6 63 11 2047 22 4194303
def cc_24_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb07602b0d41a8148690520a41481d63a0702e01c03616c0d81b03606c0d81b01132003843200300000000000 0x2792480125526914401257003b509e88f003c5e9f516a7c45600f14a7b3569e4d3a7825a9dc95a762399d4135930451380567315c9c0d4003c5e00f14a723569c496a6f2569b893804a4d0129166d2429b08e66b15a9a8558049459a44d66804d1301158e0351640765e0151c00d2662549949312a12423c0d00493423c0b049014 11 2047 5 31 11 2047 22 4194303
def cc_24_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9be8763ec0d81b0277cc198130222402800f09e03c0704e01c0323640b89702e0506a0130a604c098111011 0x5a56a6c9568e24aa8491805a3ea808f40395e9ac518049360164989d02da7c094510150124d29d35800e9b29b2580169400496c01657004924a6d17805c5da68d767c35500e97405a490169040595e0125700394e9a84d804926a64176230551400567a3449e4d529724ca584929502400e8d282034a4897281024a408f28f0249e8d128a134a140d28a13ca1c06288244a1c49099024a144f28224aa0491a9335aa44d5803a5ea3896a8d25600e94a79245a308fa8b23da24499910452600b68602aa1009a83025a000904f015 11 2047 5 31 11 2047 22 4194303
def cc_24_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8202080820204181020018001bd16c0dac16b01a816a01a805b3d6c05b016033688d413404cc12c1c7101c00253060c18000180000000000 0x12932ba15c00ed7803b4eafcd2403b42af8d06bd25eaf091a6b159aec5440493d0124d6b9129ae01745b055ac40f468035664094a605465c0d0560142b41709902400f17a2745aad515803c52ad0d5804a4dacc92404a454e8906b2239ac455a6812e934178a604644409aaf35cab8570a604cc9117c03c5ec8916f1d45ac5d15f03456bf114c03c52bd8d5af025fbbc96ee9257b8c94ee124f012936db24b9fc926d8247012916d5243b28906c0239adc55a6712e93017e25057ad813eb004dab411ca50456580d53802f44009c550159cc4d003a44012552ab26ca389a27c264aa89827b244aa45b27214400ed7805b5da74d5403b52a4cd2a7834601295804a5500e8f40395e9c451804936016498a003d9880d45401501317805c5d012d7804b5201297aa625d00e93803a42a448ea772360125780394e9bc4d8049260121780485227c0b661025148056763549b055296124016db29b364a8c93003a3c0124d005924 14 16383 6 63 11 2047 22 4194303
def cc_24_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43e83b16a6d41a8302e00bc351690d20a41482524a094118a20c4051ca01402614c0981302604c098009800 0xa28902dd24ca14902e035ca2cd4004a54b7c912de124b70092cc45cb68d7004a4cb58902d915cb5c9328b358b58d52c53480129726d13ca48912d3344a408d2d2134b440d290250b3817099024b50d7ad035200e97acf25ab3495803a52b308fa8b23d6701153c03d4480d53a02db2c09460015b20d4003c5e00f14ac935ab1cd5ac634e012d3404b45b14d0ac425ab0c95804a45ae455a6c13eb0849ab204d2a01153902db040945e015 11 2047 5 31 11 2047 22 4194303
def cc_24_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa09a89a09a09819809807717607607227207206284ea4e048348048048032b3203012c2282242129120066022001 0x3d6cc05592fa464c00d72ff238bf88d2be164bf40d004b4c00ed7803b4ebecd2403b42be8d06c4259be494404a3d0128d6f815eaf051a7212ebdc1759d055ad00f4ab03518405404a5cbd017003c5cbd5162f345400f142f2354012932d4240bc455293358012d52c93480169728e258016952cf250b109227113c9ac4b2c824800e8d27012cbb91b004c68013192ed460bb0db291248012912c7238bac5b26f12cba81b2902400128f2d3230012932d2240012932d1240012d72d0350ba097003a58b9c95003a50b98912e5124b900928c35cb8096004a54b189226e12cb880d2d7234b740927a230 12 4095 5 31 11 2047 22 4194303
def cc_24_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xec18ab10620c4188310528a4138a41c807caf81d13a06c4d81b0322640c8190320640c814283304000400000 0x321356c58d5404a3dc7c8e404a35b3c8c5a204589c0f71e03519405403c6cc5916301450c70db31b26cc689831916cc601b313250c201429045cc3417307050c4cd7004a5cc3c5730c05cc18141a10351900570f150c141430d15cc305430835cc1c97306250c14570ad05cc5917b0045dc54d7b1425e01297404a5ca3896404a55c4894b11251c409430e15ec2c17b0a05dc24170ac055c10149a003518c0570235c 11 2047 5 31 11 2047 22 4194303
def cc_24_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06f03607b00cc3601b001800a27d0067833819a0cc0628f0838404201c14e00700370588c3e21e00f0050a241082810c080001 0x33e35ccf45b2bc134016db2a03600129933b25400e5b005924a80da005b640129b00396c0164d003924016d6805b5600e97b3224ace091805a3ea808f40395eaec51804936016498039244fc0b7370251b005404a44ae84d004b5c00e49003950cd51b33426ca389a333264cc8982b9144cc44900395c310190670146c0d772e3550129772d2590129553f251ae04d8c40568a81193e02e3141732b46cca8db005a6cca49822b16c3101734635fd0cd773f357c0cd5403b4fcf0d1c05a5f0129773a25ba7896405a5701295739253cd894403a4f01692c05a4700e90f3023b0168dc0395e00e53ab713601649b2f05fcb01772805730c1540384f8a411dae0374f40bc058271980572346800f18321454c98d5325154c08d532356cc59592fb46400ed72bf164012972902502b417320024 13 8191 6 63 11 2047 22 4194303
def cc_24_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xce03380ce0308cc107040bd12e83ba02e80ba02e80ae322a48a01f0e7c01b8e4c8930040310003430520110c44011001ca07001810600006 0xd7cd6b5e35600e97b5d25accc95803a52cc455a9613ea244b9b9045d700b4ed02553c0d143254d68933591245340d004b546e01514d02cd58d6b5535600e97b5425a8dc95803a52b045175312d3b4496350565880f94d02e01717804b5f016d6f7235a012d5f70356016d4c04b4501697c03a5edb896f6a25ada095f6425601694c03a520129140595fcc055ec0145a904fc04937d844be7f12dd8049f5b12501617e340576dc1157103f0120df5802f5300b757027d48094ec01700f17805c5a01715803c52016d5805a5a01295804a3901657804946012498eb04dd40114e901500f17805c5a01715803c52016d5805a5a01295804a393ac5374e14501617804846012098e801601317c03c5e01316c05c5a01315c04c5601314c03c52016d5804b4e01297c04a5b01696804a5701295804a530128e40595f01655c0494fd3c534049470125140492f01249c0585f01615c0484fd34134048470121140482f01209ce701700ed7803b4e01297405a5901295405a510168d4039460164bb4b05d6d0155b3035d24d35b434501293405a4901291405a4100e5580592e00e1780384e6c80d80582600ed7c03b5700ed3c03b4d00ed1f4a34500e97c03a5b00e95c03a5300e93c03a4d00e92c05a4900e91c04a4500e90c03a410168ec05a3700e558039460164b80385f00e15c0384f00e13403847d20115b10370160bc05827c54d900394caf44d33e356c54d1804a4dd1492404a45cc8907352396c0137440451b40571335cd091b31535c0169b341260cf45b34006c 14 16383 6 63 11 2047 22 4194303
def cc_24_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb266c80b2028cfa3028c0a10a840a1027c286655714541140324cc802c18b002c00b001f34781171c5c017005c0083c1c107000c4000c000 0x3b4f00ed1c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc0394f00e51c03943e104ef821370164bc0492701648c0384f00e11ddc0370160bc04827e0407f7f01700ed6803b5600e97b7d24a77891805a3edf04b4f212500e1780385676c1180583e0120d80382e3c005804a4cde490004a38dd88c003b4f00ed1c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc0394f00e51c03943de84ef781370164bc0492701648c0384f00e11ee40370160bc04827ddc07f7501700f17c03c5700ed7c03b5d00ed6c03b5a00ed5c03b56012d5405b4b012d1c03a5f00e97803a5d00e93403a4b00e92803a47e3c91803a45e2091003a3f0168f803a3d00e57c03957b8c51c0593f0124dc0392f00e4b40392a00e49c03926e144977e12400e17c0385776811c0583f0120dc0382f00e0b40382a00e09c03826dec097740243bc05c03c5e00ed7805b5dda4d5403b52012d1404a5601295405a4500e8f6c9145a4c4f75f1357001156003dd580d404c5e01717404b5e00ed3804a5edc497403a4e00e90804a3501257804952b1c4d69112dd784940485e012149be0355780b755025016db367364012d5005a54dbc93003a3c00f17804b4501695b6725501691405a3edb48f6c4145a384b76c1256ec1155b02ddac09404b440131b005c5cda4d6003a6cd9c96005a500129136745e01717405b5e012d7003b4e00e97405a4901690404a35d9857733155b0c4d76505d8dc155ba035a284d276254d8c93289134d8809004b54b085528912c 14 16383 6 63 11 2047 22 4194303
def cc_24_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb102c40b1026979a026808d363408d023408d01d973fdcfc03f00c0f3000c002e08b802e00b0213644c0130010f040010002080800200002 0x5b4f016d1c03b43e7c93f9e24700e8fc05a3700e53c0494701250c0393f0124ec0493700e4cc0492b01249f9d04fe7011c0383f0160dde202701207c04817017175e535de68d5403a5d3e4577991550121580384e016119e10360120b8048263d805805b4f016d1c03b43e5c93f9624700e8fc05a3700e53c0494701250c0393f0124ec0493700e4cc0492b01249f9504fe5011c0383f0160deea02701207c0481701317c04c5e01717404b5f012d7ba835de8cd7004b57012d5404b5200ed3c05b4700e97c03a5e00e97403a4f00e93804a4b01292403a4300e90804a410128ef7023a0128dc04a3601257c0495ee805779b15c01255c049550125480394f01651ee91370124bea512d01249c0492501217c0485ee601779305c01215c048550121480384f01611de00370120bd7202d01209c048253d405c03c5e00ed7803b5600ed3803a5a00e95805a490168e404a35e44536e7145b984d79004d778115dd0350129338d2400129338a24000ed3c03b4700ed0c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc05a3300e53c03947e384ff8c1370164bc0492700e13c03847e2c0ff890370160bc048273d005c03b5a00ed5803a5ee1c92ae72460168f80395e00e55ae51460164f80493600e4bb8602d3c8094f1015012933832400128e380230 14 16383 6 63 11 2047 22 4194303
def cc_24_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe10f840e1035cad703581d603406ae8ab80ae0284da102840943650094021cd5fa0c6e3100c402434900240090024003570d003400034000 0xed71fb0647b80d004a5def496404a555dc9450415def0556f71357ec15a410465d80b9fd05cee91b24236c0169b3b9260ee05b1fb05c00ed7803b4e01697c04a5df2c96f6a25901695c04a55f2894fc725100e93c05a4b01691c03a430168d7c615ff0c577bf157c0c5540394fcf051ef6135aa04bc05927ef817fbb05dedc15dfa05500e13e400477b40d57502f01609d0201700f16403b5e00ed3804a5500e92803a460128d7b515dbcc556f2135ed0175ea0557a40d403c5eec8d36f334500e96803a560129140395e00e53af113601249bb104d3fc114fe01500f17baf34d7a8d1403a5a00e95804a45eb8534ff14500e1780384e7a00d8048263f405803c5f00f17803c5d00ed7c03b5700ed3c03b4d00ed1fb334500e96c03a5a01296403a5700e95803a5300e94403a4700e91804a450128ec04a3700e57c0395700e53c0394d00e51fb0145bc04dc0492f01249c0385f00e15c0384f00e13403847eb4115e70370120bc048273f005c03c5f01715c03b5f00ed7804b5d012d5c04b5500ed4c03b52016d2f7234a012d1c05b4601295c04a5601295405a4bda892805a4701691803a3f00e8f803a3d00e57c05957bbc51c0593fa9c4f4049370164d40592fa784b4059270164940385f01615de60470160fd7403d0120dc058350160bd6b02d01609c058253ec05c05c5a00ed7805b56012d1803a4d0128e404a35bb8537aa145bb04d5e504dea4115e3035016d2c05b4700ed0c03a4f01292c04a4700e90c03a3f0128dc04a3300e53c05947e9c4ffa61370124bc0492700e13c05847e940ffa40370120bc048273e805c05c5dbb8d77a235500e9740495600e53805946bac4d80492e012498f905de84154f7015 14 16383 6 63 11 2047 22 4194303
def cc_24_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x6702d996c09e62f81780a46463230118050f22191008801ca0e00604300006 0x3b5601293405a4901291405a410168e40395e00e53805926f441350804541c05403b5601293405a4901291405a410168e7cf14d4205140385e00e1380582641805803b5600ed1803a5f00e96c03a5700e94c03a4f00e93403a4b01692403a4701291403a4300e90405a3900e57c0395700e53c0394d00e51fd01450164bc0592700e17c0385700e13c0384d00e11fce0450160bc0582741405c03c6c016db36d360012993cc25401691003c6cdb4da005b64016d1004a6c00e91003c5e016d6805b56012d1403a5e01691403a440168fb6d23dbe4516aa12df24495f00455dc0b7c802500ed730e164be04d004a5df1496404a55aa89470e156cf451aa912e410177c40557bc0d70f15cf091b33e36c0169b3c1260c38573c006c 13 8191 6 63 11 2047 22 4194303
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_30 (Nat.sub p 960)) (cc_24_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_24_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_24_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_24_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_24_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_24_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_24_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_24_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_24_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_24_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_24_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_24_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_24_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_24_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_24_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_24_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_24_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_24_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_24_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_24_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_24_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_24_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_24_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_24_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x3d109be7145f3ca6f9c1140169fe6254edd2df6e94fc824be4025edd28f6e57fc44b3e2055edcaef811b3c04c1e006cedcabf6e17fbc4b3de155edc2ef711b3b84c1dc16cedc2b802d1fb42bbda05deb5a2f62d37b109bd6945eb9a6f5c537ad08a00a4f00525f52517a908bc9b5de909ff484dfa407fd2037e4dae742d57a10abc995de7127f3891f9c09fce047e4cae732d57992abc985de5127f2891f9409fca047e4c2e00291f9029bc804ddd1237124ff8d481c4937e241ff149038906fba244e192570c0b77424bbf93be0d206fe4df7f03fc0230dfc0bee84937c495be12ddd012eea4ef79481ba937dd40feec8c37502fba02400521ea4d6b714bba9356dbd266a496f6b47bb5925dac12ea496b696b1a9257d962f6ca577650bba9256d89266c40935225fa9127d71ad6b8d5b5c4b5ae02dd4892eb293359249a902fd4813ea6d6b536ada9a5ad4c96ea409401477a8045d34a6e9c5174d09a00a37d2c2ee90d174969ba4045004a7e50d7f44493a2045ca1aee811b3404c1a006cca1abe7ad733d2d994347ced2a65096f284a79ba46cdc12e50947318d998a6ccc532662983312499423bca02fe5ad572d4b39405dca636652db3294c194057004a3e4ad53252a956c5fc8eb655b16f1e6ad90024c791ce3c0d6ad8b58c36cc6136630983182d98c06cab62be0917b046bd8225ec4dae60894b044a382250c3ca860857b0c2b986150c102f608177040b982b5cc152e60a943052b982052ab62b604d72fdac97eb5cbf51c5fa8d2fd06956c53bdda4deed06f74a37b95ebdc2ed5ad5af18b17a05cbc62a5e2d52f12a956a5fab52ddd51b2ea8c17536cba8b65d41b2ad4af7225cb912a5c8912e424972024ab529dc40d2ad49f6e35cb71225b8492dd4996e024ab525db2d72d92b956a47b5d265acd52ad48765b5eb45a25a24d2d106965b52b2d2d59c172cb4ad65a3eb2c12d5a906c16b564350b05ab582d3ac168560a5ab052b58249ac104b56a39ae1a4d70d06b84bd5c246ae0a8d74572b82535c05dab4ab55a13eb18ad58b56ac524d628e6b12ad5684dab9ae55c572ad08e00937aa536552982a92d92ec57975ad54c9765d6ad2eb4ba8d264ba96e9f48d4fa3da7c12cba96a9d6b12ea57a662f532d76990bb2ea56a552652a492950492ea4ba01ad524972806ad47a3ca3c1250096a804ad4023ea011ed144f28024d43a44a1c925000aa8527940026a0012d0292a8148d40024975254ba91e758b53ac569d5ab4f48f27569d3aa5a9d52b4ea8e67509b2ea469ccae4d0d5a684b5383509a12b4d093a68485342399a0ad4d055a6826b3404d974a34ca952654992e82f97413cbcd6a5e6ad2f25a979254bc51a5d04a0092f96c12cb0d2a5968d2c03d00493cac5764c68b2a35d930a2c9b162514a126c54935aa49a5524d0992613700427c3ed7e484932414587daec891b2444c12216c87dabc82d72410d90fb478fd2a43e96e1f4a71da468ec92c3e946358d91aa6c8d53246a982350490fa3b87cafc62d16314930f95d8b63645adb22d4c10f9578a8ae4541b21f28f1346c89a3444d1821f26f1026c88132440982202d91002487c9780211e1c6a90e0545ea2fc355b17a8b70ab5685c9242a8e61526abd45a83db641e9b20f4c10796c83c362f515dfb8bcfdb5e7ed2f414d71fb4a4fda517ed2840a572052a0fd95e7ecaebf6571ff6b8ffa5c7fd283f6549fc2a0fe0507ec2f2f5159f96b8fa5647d1ae3e88e1f4468fa1345ea29bdcd25ee682f72517b8aebdc1797a6acf44587acae3d1151e86a8f40545e92faf496de18d8f0c60785b63c25b1e10d8bd25776d2e3b6951db488ed92476c122f494dd9268bd24f74dae3a6911d5498e992474c122f492dd06b8e805c5e923b9c931cd6a8bd243709af390d11c8268e4034709a9384969c52b8e12567091f3844957a482dc35a6fda8370d59b869cdc3426e12d370959b824adc0265e91cb65161b54a0d94546c9aa3641517a2bed7c6c6be302f455d7a29ed3c5669dad34ed59a7492d3a3969caf2f4535a46b8d205c5e8a3b2f169a14a0cbc5665dad33c941976accba4165d18b34941972accb93e65c272f44d58e6a0c725c6392a31c9418e490c7a3063c9e31c5117a25ec3b5861da830ed21874a0c395c61c1e2f449d7b692bdb415ed2f2f69197b2a2c015c5ec94af61757b07abe3505ec12af41580106ebb26c5d9302ec1b1188ae8c35a5cd2ea30d5918696b824c4612dad89196c47ab61254612d2d4d61184aeb345e599aeacc575184acb124c588922c409118496a6b5a57d2e29ad595c478ae1245352d29a9594d47ca6a3d55d2229a4a955278a692653492aa29295148ca69245389e29c0614d04c8c24a46123a85169428aca135651d1e284d39424b4a12565091ca845351848c9f26c4f93027c1b1182ae9cb504e52e272941394908c1474609fa68951344989a02446097a3049d2a6b4953564a9a5254d192a4b4952564a8ab2544b91824a9415c465ab232969256a08ca5646527232909194728c95a464ab2324d51909a8da4046ca62320d51902a8c04600417a2c4950c69488b50445a4222941110b8861474352521a9190d28c8613d00413a0c9610948083254418aa20c150028be81a6c40d3000515cfd4b08034c3f52a1fa550fd0a80135f009ad9ed1b0f64d87b2603d8b61ec1b0026ae783543c11c1e08d0f026878034009a99da8e0ed4680134b3a12e1d0940e82b87405c009a39ca550e50a80125f38db600496cde2ac6f14637d221bc4f8024b46c46c361b61b0d80d82d86c06c0092b989178c46bc6235d311ae188d48d04b8682503112f19ad70cd6a06225231128988940c84a064150310af18a940c52a06205e0092b184570bd6c85e9542f4a617a510bd278012530092596d178b668a5b15a2d8ab16c4f8024945995c2cc2e00491ca68b456b5c2b52815a570ad0b853456299ab14cd38a648253239298a714c1380248c513542889a1440d00247e47b5a23dab13c9108f4b447a5623d269324909904847a4a23d2311e914944944a24623d221245308f24c4814c23c130048f88d6884534c228aa1144f0024764394c21c260048dc8527842344009199045106f6bc3f3441f91a0fc0d06f6a437b4a1bda30de568786b83c2501bcab0de5286f28c3a2441bc9f0e0d1070468380341bc9e8048c8676ba33a5119ca48ce504672743393619c2f004558568b43225015a2b0c4540566ac2b24117c940ac8e4562b42e150158ab0ac4e45625c2c238158910ac1380228c24b5a14ca8092d58494b424a561252509291849294249461249c8924c44904c0113e0f1ae8789443c2921e1410f09d0784d83c0bc1e0460fda80780d83d2b81e02e0082b02f168394a00bc560dca802ed58174821a12805d1c82e568312a00b95605c9c82e4b82d4700b9220ada802e1581709c0e34a09ca0038d181c49412140071230384c41c2420e04a07c200381181c03c0e01205c1a030900182980c13805c17004118036b40a15000dab006968034ac01a4a00d230065280328c0193900c98814570030ac03240018a600c4e00308c0183e00c130040f80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 978 bds_24 (dagTraceF m_24 s_24 8 f_24) (cur_24 0) s_24 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 224 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_7 : treeBlockF 224 256 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_8 : treeBlockF 256 288 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_9 : treeBlockF 288 320 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_10 : treeBlockF 320 352 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_11 : treeBlockF 352 384 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_12 : treeBlockF 384 416 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_13 : treeBlockF 416 448 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_14 : treeBlockF 448 480 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_15 : treeBlockF 480 512 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_16 : treeBlockF 512 544 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_17 : treeBlockF 544 576 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_18 : treeBlockF 576 608 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_19 : treeBlockF 608 640 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_20 : treeBlockF 640 672 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_21 : treeBlockF 672 704 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_22 : treeBlockF 704 736 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_23 : treeBlockF 736 768 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_24 : treeBlockF 768 800 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_25 : treeBlockF 800 832 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_26 : treeBlockF 832 864 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_27 : treeBlockF 864 896 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_28 : treeBlockF 896 928 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_29 : treeBlockF 928 960 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_30 : treeBlockF 960 978 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nj_24_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_6 (fun _ h1 h2 => treeBlockF_at nb_24_7 h1 h2)
theorem nj_24_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_7 (fun _ h1 h2 => treeBlockF_at nb_24_8 h1 h2)
theorem nj_24_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_8 (fun _ h1 h2 => treeBlockF_at nb_24_9 h1 h2)
theorem nj_24_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_9 (fun _ h1 h2 => treeBlockF_at nb_24_10 h1 h2)
theorem nj_24_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_10 (fun _ h1 h2 => treeBlockF_at nb_24_11 h1 h2)
theorem nj_24_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_11 (fun _ h1 h2 => treeBlockF_at nb_24_12 h1 h2)
theorem nj_24_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_12 (fun _ h1 h2 => treeBlockF_at nb_24_13 h1 h2)
theorem nj_24_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_13 (fun _ h1 h2 => treeBlockF_at nb_24_14 h1 h2)
theorem nj_24_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_14 (fun _ h1 h2 => treeBlockF_at nb_24_15 h1 h2)
theorem nj_24_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_15 (fun _ h1 h2 => treeBlockF_at nb_24_16 h1 h2)
theorem nj_24_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_16 (fun _ h1 h2 => treeBlockF_at nb_24_17 h1 h2)
theorem nj_24_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_17 (fun _ h1 h2 => treeBlockF_at nb_24_18 h1 h2)
theorem nj_24_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_18 (fun _ h1 h2 => treeBlockF_at nb_24_19 h1 h2)
theorem nj_24_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_19 (fun _ h1 h2 => treeBlockF_at nb_24_20 h1 h2)
theorem nj_24_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_20 (fun _ h1 h2 => treeBlockF_at nb_24_21 h1 h2)
theorem nj_24_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_21 (fun _ h1 h2 => treeBlockF_at nb_24_22 h1 h2)
theorem nj_24_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_22 (fun _ h1 h2 => treeBlockF_at nb_24_23 h1 h2)
theorem nj_24_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_23 (fun _ h1 h2 => treeBlockF_at nb_24_24 h1 h2)
theorem nj_24_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_24 (fun _ h1 h2 => treeBlockF_at nb_24_25 h1 h2)
theorem nj_24_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_25 (fun _ h1 h2 => treeBlockF_at nb_24_26 h1 h2)
theorem nj_24_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_26 (fun _ h1 h2 => treeBlockF_at nb_24_27 h1 h2)
theorem nj_24_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_27 (fun _ h1 h2 => treeBlockF_at nb_24_28 h1 h2)
theorem nj_24_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_28 (fun _ h1 h2 => treeBlockF_at nb_24_29 h1 h2)
theorem nj_24_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_29 (fun _ h1 h2 => treeBlockF_at nb_24_30 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 978 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := nj_24_30
theorem lb_24 : LowerBin m_24 s_24 g_24 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff00
def s_25 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_25 : Nat := 0x1500570057005f00
def ep_25 : Nat := 0x42000800000042000000080000000000000000000400020002000a0010000200020000001500540054005000
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff00 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10), (m_16, s_16, 6, g_16), (m_20, s_20, 6, g_20), (m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_16
  · exact lb_20
  · exact lb_9
  · exact lb_12
  · exact lb_1
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee0370188cc4062031017c3a07d0028013c19e04f027033809c04d066813409a04c06601300980490e4812406c994880a6001 0x1f0400a0d2826346094928232460604e4221310184a4211210801281e0460740781c0120689001914c0604e03a45a0e115836356040924352410cc8e43215a0c05582f1390b84b82c1220a81582904e06c0d01702e050540060440125300a15c0209000714c0184e01535a04cd581225a0449581024a03c9180395e00e5480e14a0345180493a0304e40493602c4c404926024158050460100f80302641517d024573f0d7cfb35b3d4d5cef3533b0d2ce734739097c03a5e38896cdd25a35c95cc32562f094c03a522ec92cb524a2c891ca52462848fc8e23e2248ec04a3a2188dc04a3620c8cc6e232198558551461204f83b0560581180203ef34d3fb6347eb093fab24be4891f73243d448ef4c237d1c53f27147ab04de5c12f95c49e4b04f87811d7903745c0bd0b02700405c0001f 13 8191 6 63 11 2047 22 4194303
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0540270ad1542a0521240404708e0163282484710e018230041080084100200400420801000100000000000 0x7ed411a547a5723b5d70d5492598c9441d5e0753a29490750a2141864ea1136094a825268217a00467c0d9e02e4a11120347294118346e541305442110d03c5a4c1a128300b101343e09189503c090e8345a8e0e13456d4132544e5012140 11 2047 5 31 10 1023 18 262143
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb87686c0d42a81486904e29c0c3d803005c2b81702c1580b0150aa0540a80298400420801002000200000000 0x58130be250180b1001a1f024b82a078090e81a58238380699516b1a2b613569e49380906f11cdd15ab62ad684e6c897571227c0ad58138d81a0502ea62a06011024a65435aa46ad4496a812b4f24a9c48c0e5781ca94d14a9828c124ea589c849369426212499e02b170460807d24098249c03b50 11 2047 5 31 11 2047 19 524287
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41892f15e0bc1782f05a2b41682d0581b01602c05236dcd81a0b40680d0190b202223846088210010801000 0x403447f468f04d1f81a2c2442d088f2d71e1283a24472688e28d1c01a40b5e7d6a4f8d29eda32ba4603abcf4569dcab01d5276294ea519cc9f3793d2c08c094e00fa836b5d636aaa2965b12881d5e03a9cd65240ea13514169274d04d8129502526670bc80118a81b0482e280884e0d1912813034622a04615088220403c 11 2047 5 31 10 1023 19 524287
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b205e3bc1782c1d80ac3582b0522a4138a704a2522a0121240480618c01801ca3806082504000400000 0x9e488f08f1d1224912490048e891268924c824724792a92a51234914c7125920531c09e5035a9f6ac0797a752d4e25603ca53693661254ba469648b26912291f37a3d5928d22498b823478268d6890a4d231a6027444b49916552289e0604c73498098e211184414c870990a4f1bda6423444a498094f02c2641144 11 2047 5 31 10 1023 19 524287
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e07e878376174174072170152f5205204c34c04c04c04c04c04254014004003e13e03e01d1182161141086042002 0x3b6cc13646a264c0154bf14cbe144bd13c44064aa3545a2542f054b01447414cb035c74244ba45eb9345692564d23e0395eb815ab715603952aa145b613e0493a0493676132430560e03eaa248b415cb305cb035c04a5caf250ae15cad05c03b5004a4c03c5eb145aac45603c52ab356aa34e04a4d9824904a45a9241a823968156a714e4c12e42056a604e0d02e8d238722307112070130a43548c2486f24004a34a3134a20349534403a348225c94234 12 4095 5 31 11 2047 20 1048575
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec38ab10620c4188310528a4138a704e088b102203e37c0f81a2b40604c01802c2580b014103304000400000 0xdf2445d246e1156d6155b814ae0146de13e0493a049367a13232046dc46cdb36cda36003a6cd6258c1250d916cd806cd125cce250b035cd025ccd250c915cc605c7835cd125cd0250ce35ccd35004a5cc815cc505c5c13631036c9250c8150c6250c5150d645ebd45dd535ed435dd335cac355d2352cf25e04a5d04a5c9d25904a55cc252cb251ca250c715e5b136c405e30036c215c 11 2047 5 31 11 2047 20 1048575
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xac15827444a88110209c10820dada1340662c49792694668c0c59712e05c0b80e91c03804a88106a00c00000 0x74b9012587f92a00e94009470812307f0aa3f41514049804a444e91e0168e00b4687a2302a0a61444f02a0981203c2991e00e4d028078fa46c7c9360129a0094c8f82604f91e0128d1ee2d85213c7b03604c0f009470802303c1180124e0fe260049383f0983d0d50094907d24001d1e3cc8e1e446803a307889a3c00d0be488049441a0222a0950094907c2404c11e3b88e1da468762302f0aa13c4f0660a81003c3a1a23ac970094b004a54751282e4920094707b230748ae3a0171c64d003a607092a398551ca0a8c2154719b6358d90d64c80393c228322c0d70094b878250 11 2047 4 15 11 2047 21 2097151
def cc_25_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b026c09b026c0980e600854d86461014ce53014c05301481492520148012003a386221800600150c54015003870e002c302240800200002 0x470902362981d01c01e2f00f14a4e6ad2625a9212b48c9380949a04a45911214848e6402b51f156024a2c784d63a09a0d0458d01a8b80763202a05c5fbaa2b812d7c0b6b77435a025abdc8d580b6a77134b025a381697c074bd6f25bb592d5a495eca4ac05a5301d2958492e984954b247a092301657e7a2af381479b89f8124de6625e8e12d99093ca44940b0bd180460241b0120980402c05c5e02dad012d580968a03a5e02d2d016958074a404a45898a2c3c4b62c24a058560241f264920096b90f358025aa450d422669004a5c891284344f2220b89902402dad012d58074bc05a5a02d2b00e94a1e4950e24602caf4345180926c0492602c2b0120f80b8be05c57025af80ed78096b605b5a025ab812d58096a603b52025a5c54d280968e04b460252f81296c0b4b404a570252b01294c0949604a4702caf81655e2028e0493f8609e8124dc0926a0492f024938161580907c0482e581a60129321248003a5c8512c420950074a0ba248838aa418150c4488039441b8224109b1704d0ac264819302ac910c62c8611441c0320d81120069804a4c 14 16383 6 63 11 2047 21 2097151
def cc_25_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc6c7a8a739c2616ed83601715c13440d003c4f03c0f03c0e13802c0801104010004000000000000 0x2554a026c4ea68982649fa60959249f06c048148e044040148d8440243403814030140275c9e3509da5c4c258972549d2509ca482c92c068548d04402814951349a0240201438a349b2549aa4c489349a0244892c02444018140245c01e5001f5e98b5a9835601f5297b4a9734696a5a96256959564893e9512e8c8469415c92b50 10 1023 4 15 10 1023 20 1048575
def cc_25_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590320602c01802d1da0a8750290d20a41482714e09c128948a23440804f09e0382700e01c038013010801 0xaf92e544492ba4795c124a39a25544d29e069572444d092538092aa2795224aa892353c4f29c0316035aaf1ab00e97ab64b55a25601d29518916b247d5823d9c8a2a604b6ac25554126a9892d404929a04c10016a31240121523c0880485c01da851c8f0078bd4a45aa4a2b00f14a906ad4634ea292d51095a864734214d970a283c0581402803924 11 2047 5 31 11 2047 21 2097151
def cc_25_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x96025809602502834586260057c15e055c747411c0344cc433100ac62b00ac02b0078d1d04587160058016001cf060418006000840008000 0x5f0d401e05400ed7803b4e614d2403b42610d058325e608919201596045440493d0124d57f1295f8174300555f40f4420355ec0961b45f00f17a1945b85116a0e4577e9159f345300f149ed35679c97de625b78095dda25376093c04a4d74892d4c24973c91c04a4573090dc12416dc8e5b115f6b855dad14f698535a3147294515961356344bd861275e81591802e0580592803400e910049545e09b15b268524991772605209117606c49c11003b5e016d756a35500ed496034a514d1804a5601295403a3d2804f52d13500e179260460120d80582605405804c5e01717404b5e012d4804a5e5cc97403a4e00e9095e23a5108d80495e0125489f12d4b04940485e00e139240360120981301650cd512105458809005b6c5a0d917024c00e8f00483401609005a565a09555b24a5b891805a3e5b48f49d12d5b04940385e48011804836016098120160120d16a35800e9b1682580169400486c016170048245a117805c5d59cd754935500e97405a490169056615d4c05540585e0121700384e47c0d80482604405947344518d516424c58c4916202400e8d152134 14 16383 6 63 11 2047 22 4194303
def cc_25_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0762d0b22c8302c030087df270dc0701b16c1b060cdb304c0300c02c4b00a420080200801104001 0x24014cf12808c0523807822014c809e084053344a01e054d122d68115b3e6b59d356c8924e70906724739b231cc8ab6604fb1c25d7b056cb8274680b836029901440d00a63c51009268190140c00a6408c31e2781d01c025ae654d43284b898258c992a648943224904c154c70a20b80b02e0289a1244d11c012d73186b004b54c59a8628d20094b989250c40ae61c0f0094998015c 10 1023 4 15 11 2047 21 2097151
def cc_25_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c18c08c08c08c08c08c06736606606036006005275204c33a93433403403213203012e110f1001000a3081061022001 0x6fcd40078bc03c52e01ad6f8d5b7a69c04b4d025a2ef0d0b764b5ba25602522ea45355028b9112ddc892dfc15a4207db80261980b0129736a4a0ae15c01e2e6d9163688a803c50d99aa69c533640a99a14401c9a0ac053608d9ab468562326bd183406c868144cc89a0c019054028a7154cc0a20a40515c2b89a124571226b1158076bdab35ad51ab00ed4b5249204a3dd411c8128d724463a715e5389b62049afa0ad1d02ed29ae29c533480b8280141380a6849404c02825014 12 4095 5 31 11 2047 21 2097151
def cc_25_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x843009f13c2672cc16b2b2542a814127142c841081c53806c4b29512a0540a8114220440790e11c003800000 0x57490009479ca2300252672490009499c8240025ae71cd43be4b803a58ef12a00e943ba489dc124ed812564d73ae4b004a54de9247644d246059ce234ea89251c8c3aa49955240a792075cd72b06a004a54eb122750493a6049c345ce89ae0129339a481d005ce7126560d639a6a9bc3480252e4880f2be489ca344ae91a7244d3900695d250e28ae268493966bdc735201d2f71896b884ac03a52e191f5608f73628b9513dc489ae484b78424a35016 11 2047 4 15 11 2047 21 2097151
def cc_25_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45a40a40a027b37a07817807807807806886806806616606604514404404024004003081ca1c016316016016000b000 0x20135c800971ff2502b8571fc05c7f4541fc050835179f745d830d7a0b25e01297404a5c56c96404a5582494a0825181c9420415e80c5760215c2b0555fe1526744d5fb05e0e0059f935c00f5b1f85647c5191f735c7d88e1f52347d04d184064012d3003b5e00ed39f234900ed09f13416ec965f02510128f404a357bc575a01556b04f4ab1357b81798204649c0b836016012971eb15c00f171ec4587a915003c507a4d5004a4c72c901e8054580d6004b54700d2005a5c56c96005a54718941bb2484980f12002c6fc92003a344940b1e546c0131a004c64791181e336c57892004a446f88e1e216c7841b12402c 12 4095 5 31 11 2047 22 4194303
def cc_25_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe2bc0bc0a85a4190584384080180058a580580580580580388380302243240105100082080080002000000000000000 0x24a35f91cd76433577e8d5403b4f900d1c05a5f0129763e25b5ac96405a570129563d2538e894403a4f01692c05a4700e90e3423b0168de3315f8c05762c15730c5540394f8a451e2513787c4bc0592700e1780384e5e80d8058260ec05a1a46800f18218454874d521c0547e4d521a56c835591f246400ed71850640129715d2502b857217124860d5a0d3550128f6162390128d5c623167c515ab13d8544d43a01600f1b20d4587e11421336c8489b2112608405b20f06c828942011505751720615c8005420a35c0129720515c7fc541fd05c6784d43901681857205150 12 4095 6 63 11 2047 22 4194303
def cc_25_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0d29a504a077ee85c8b816e2d857bac3580b0115220440844db1b036060cc01802a6324588a112220438807 0x16db16d3600129923f25400e1b0058245b4da005b640129b00386c0160d003824016d6805b5600e97a3624a8f091805a3e5b48f62212d8ec4940385e604118048360160980382411805804a446000d004b5c00e090039508e51b23826c56c9a2372648d89817f0448d4090c716400e130410148a0d363234501293631249012916222418ac558c71468844b97e0363205722f46c8b8db005a6c8b4980c715c8a81b22b15c8a81b0400145f0110038340fc0522846c89d1a0ac4648991819d36416c590420445ec0d03e0140f40500495c00e0900494400e5422426c2749a2232648889822116c8800903c014 11 2047 4 15 11 2047 22 4194303
def cc_25_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc802f0c98926008a3a2807c396a25a0138c4e0108c42010803f0cfc03f00f81371c5e0140c500140028a0a0024109000c603000c0000c000 0x988d6a6135600e97a6025a88c95803a5297c9299324697851a200564d00f88f02e01717ea8457012d7c05b5ba9cd6804b57a94d5805b53a90d2c04b4701697c03a5ea8896e9e25aa7095e9825601694c03a52a5092e7f24a9f891e7424601657a671460124d80492601617e1f05763411d3703f0120de6402f2380b6630279740944801501717805b5a012d5804b4500e97805a5a01695803a52012914059560124f98a0456300b65b02500ed7805b5a016d5803b52630d2a5934601696804a560165580492e016179870460120d80482601717c05c57012d7c03b5e012d6c05b5a012d5c04b56012d4c03b52012d2e5a34a012d1c04b4601297c04a5b01696804a5701295804a5301292c04a470165580493e0124b80585f01615d860470120fe5803d0120dc048350120bc0482700ed7803b4e01297405a5901295405a510168d65615d9405564f13500e1180582e950d765035501297405a5901295405a5100e5780394e9384d80592600e1180582e012972512502b4170ad34400f1725245894115003c5093cd524e15493413003b5f00ed5c03b4f00ed3403b47954d1403a5f00e96c03a5700e94c03a4f00e93403a4b01692403a4701291403a4300e90405a3b0168dc0395f00e55c0394f00e5340394794c5164c1370164bc0592700e158038460160ba0c36400e13183034908d5a0c34601293649249012916362418e48e62814d92051447016828d724646c830d7005a6c9149824416c9041b24235c9041b182034 14 16383 6 63 11 2047 22 4194303
def cc_25_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb07602b0d41a8148690520a41481d63a0702e01c03616c0d81b03606c0d81b01132003843200300000000000 0x2792480125526914401257003b509e88f003c5e9f516a7c45600f14a7b3569e4d3a7825a9dc95a762399d4135930451380567315c9c0d4003c5e00f14a723569c496a6f2569b893804a4d0129166d2429b08e66b15a9a8558049459a44d66804d1301158e0351640765e0151c00d2662549949312a12423c0d00493423c0b049014 11 2047 5 31 11 2047 22 4194303
def cc_25_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9be8763ec0d81b0277cc198130222402800f09e03c0704e01c0323640b89702e0506a0130a604c098111011 0x5a56a6c9568e24aa8491805a3ea808f40395e9ac518049360164989d02da7c094510150124d29d35800e9b29b2580169400496c01657004924a6d17805c5da68d767c35500e97405a490169040595e0125700394e9a84d804926a64176230551400567a3449e4d529724ca584929502400e8d282034a4897281024a408f28f0249e8d128a134a140d28a13ca1c06288244a1c49099024a144f28224aa0491a9335aa44d5803a5ea3896a8d25600e94a79245a308fa8b23da24499910452600b68602aa1009a83025a000904f015 11 2047 5 31 11 2047 22 4194303
def cc_25_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8202080820204181020018001bd16c0dac16b01a816a01a805b3d6c05b016033688d413404cc12c1c7101c00253060c18000180000000000 0x12932ba15c00ed7803b4eafcd2403b42af8d06bd25eaf091a6b159aec5440493d0124d6b9129ae01745b055ac40f468035664094a605465c0d0560142b41709902400f17a2745aad515803c52ad0d5804a4dacc92404a454e8906b2239ac455a6812e934178a604644409aaf35cab8570a604cc9117c03c5ec8916f1d45ac5d15f03456bf114c03c52bd8d5af025fbbc96ee9257b8c94ee124f012936db24b9fc926d8247012916d5243b28906c0239adc55a6712e93017e25057ad813eb004dab411ca50456580d53802f44009c550159cc4d003a44012552ab26ca389a27c264aa89827b244aa45b27214400ed7805b5da74d5403b52a4cd2a7834601295804a5500e8f40395e9c451804936016498a003d9880d45401501317805c5d012d7804b5201297aa625d00e93803a42a448ea772360125780394e9bc4d8049260121780485227c0b661025148056763549b055296124016db29b364a8c93003a3c0124d005924 14 16383 6 63 11 2047 22 4194303
def cc_25_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43e83b16a6d41a8302e00bc351690d20a41482524a094118a20c4051ca01402614c0981302604c098009800 0xa28902dd24ca14902e035ca2cd4004a54b7c912de124b70092cc45cb68d7004a4cb58902d915cb5c9328b358b58d52c53480129726d13ca48912d3344a408d2d2134b440d290250b3817099024b50d7ad035200e97acf25ab3495803a52b308fa8b23d6701153c03d4480d53a02db2c09460015b20d4003c5e00f14ac935ab1cd5ac634e012d3404b45b14d0ac425ab0c95804a45ae455a6c13eb0849ab204d2a01153902db040945e015 11 2047 5 31 11 2047 22 4194303
def cc_25_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa09a89a09a09819809807717607607227207206284ea4e048348048048032b3203012c2282242129120066022001 0x3d6cc05592fa464c00d72ff238bf88d2be164bf40d004b4c00ed7803b4ebecd2403b42be8d06c4259be494404a3d0128d6f815eaf051a7212ebdc1759d055ad00f4ab03518405404a5cbd017003c5cbd5162f345400f142f2354012932d4240bc455293358012d52c93480169728e258016952cf250b109227113c9ac4b2c824800e8d27012cbb91b004c68013192ed460bb0db291248012912c7238bac5b26f12cba81b2902400128f2d3230012932d2240012932d1240012d72d0350ba097003a58b9c95003a50b98912e5124b900928c35cb8096004a54b189226e12cb880d2d7234b740927a230 12 4095 5 31 11 2047 22 4194303
def cc_25_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xec18ab10620c4188310528a4138a41c807caf81d13a06c4d81b0322640c8190320640c814283304000400000 0x321356c58d5404a3dc7c8e404a35b3c8c5a204589c0f71e03519405403c6cc5916301450c70db31b26cc689831916cc601b313250c201429045cc3417307050c4cd7004a5cc3c5730c05cc18141a10351900570f150c141430d15cc305430835cc1c97306250c14570ad05cc5917b0045dc54d7b1425e01297404a5ca3896404a55c4894b11251c409430e15ec2c17b0a05dc24170ac055c10149a003518c0570235c 11 2047 5 31 11 2047 22 4194303
def cc_25_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xde06f03607b00cc3601b001800a27d0067833819a0cc0628f0838404201c14e00700370588c3e21e00f0050a241082810c080001 0x33e35ccf45b2bc134016db2a03600129933b25400e5b005924a80da005b640129b00396c0164d003924016d6805b5600e97b3224ace091805a3ea808f40395eaec51804936016498039244fc0b7370251b005404a44ae84d004b5c00e49003950cd51b33426ca389a333264cc8982b9144cc44900395c310190670146c0d772e3550129772d2590129553f251ae04d8c40568a81193e02e3141732b46cca8db005a6cca49822b16c3101734635fd0cd773f357c0cd5403b4fcf0d1c05a5f0129773a25ba7896405a5701295739253cd894403a4f01692c05a4700e90f3023b0168dc0395e00e53ab713601649b2f05fcb01772805730c1540384f8a411dae0374f40bc058271980572346800f18321454c98d5325154c08d532356cc59592fb46400ed72bf164012972902502b417320024 13 8191 6 63 11 2047 22 4194303
def cc_25_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xce03380ce0308cc107040bd12e83ba02e80ba02e80ae322a48a01f0e7c01b8e4c8930040310003430520110c44011001ca07001810600006 0xd7cd6b5e35600e97b5d25accc95803a52cc455a9613ea244b9b9045d700b4ed02553c0d143254d68933591245340d004b546e01514d02cd58d6b5535600e97b5425a8dc95803a52b045175312d3b4496350565880f94d02e01717804b5f016d6f7235a012d5f70356016d4c04b4501697c03a5edb896f6a25ada095f6425601694c03a520129140595fcc055ec0145a904fc04937d844be7f12dd8049f5b12501617e340576dc1157103f0120df5802f5300b757027d48094ec01700f17805c5a01715803c52016d5805a5a01295804a3901657804946012498eb04dd40114e901500f17805c5a01715803c52016d5805a5a01295804a393ac5374e14501617804846012098e801601317c03c5e01316c05c5a01315c04c5601314c03c52016d5804b4e01297c04a5b01696804a5701295804a530128e40595f01655c0494fd3c534049470125140492f01249c0585f01615c0484fd34134048470121140482f01209ce701700ed7803b4e01297405a5901295405a510168d4039460164bb4b05d6d0155b3035d24d35b434501293405a4901291405a4100e5580592e00e1780384e6c80d80582600ed7c03b5700ed3c03b4d00ed1f4a34500e97c03a5b00e95c03a5300e93c03a4d00e92c05a4900e91c04a4500e90c03a410168ec05a3700e558039460164b80385f00e15c0384f00e13403847d20115b10370160bc05827c54d900394caf44d33e356c54d1804a4dd1492404a45cc8907352396c0137440451b40571335cd091b31535c0169b341260cf45b34006c 14 16383 6 63 11 2047 22 4194303
def cc_25_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb266c80b2028cfa3028c0a10a840a1027c286655714541140324cc802c18b002c00b001f34781171c5c017005c0083c1c107000c4000c000 0x3b4f00ed1c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc0394f00e51c03943e104ef821370164bc0492701648c0384f00e11ddc0370160bc04827e0407f7f01700ed6803b5600e97b7d24a77891805a3edf04b4f212500e1780385676c1180583e0120d80382e3c005804a4cde490004a38dd88c003b4f00ed1c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc0394f00e51c03943de84ef781370164bc0492701648c0384f00e11ee40370160bc04827ddc07f7501700f17c03c5700ed7c03b5d00ed6c03b5a00ed5c03b56012d5405b4b012d1c03a5f00e97803a5d00e93403a4b00e92803a47e3c91803a45e2091003a3f0168f803a3d00e57c03957b8c51c0593f0124dc0392f00e4b40392a00e49c03926e144977e12400e17c0385776811c0583f0120dc0382f00e0b40382a00e09c03826dec097740243bc05c03c5e00ed7805b5dda4d5403b52012d1404a5601295405a4500e8f6c9145a4c4f75f1357001156003dd580d404c5e01717404b5e00ed3804a5edc497403a4e00e90804a3501257804952b1c4d69112dd784940485e012149be0355780b755025016db367364012d5005a54dbc93003a3c00f17804b4501695b6725501691405a3edb48f6c4145a384b76c1256ec1155b02ddac09404b440131b005c5cda4d6003a6cd9c96005a500129136745e01717405b5e012d7003b4e00e97405a4901690404a35d9857733155b0c4d76505d8dc155ba035a284d276254d8c93289134d8809004b54b085528912c 14 16383 6 63 11 2047 22 4194303
def cc_25_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb102c40b1026979a026808d363408d023408d01d973fdcfc03f00c0f3000c002e08b802e00b0213644c0130010f040010002080800200002 0x5b4f016d1c03b43e7c93f9e24700e8fc05a3700e53c0494701250c0393f0124ec0493700e4cc0492b01249f9d04fe7011c0383f0160dde202701207c04817017175e535de68d5403a5d3e4577991550121580384e016119e10360120b8048263d805805b4f016d1c03b43e5c93f9624700e8fc05a3700e53c0494701250c0393f0124ec0493700e4cc0492b01249f9504fe5011c0383f0160deea02701207c0481701317c04c5e01717404b5f012d7ba835de8cd7004b57012d5404b5200ed3c05b4700e97c03a5e00e97403a4f00e93804a4b01292403a4300e90804a410128ef7023a0128dc04a3601257c0495ee805779b15c01255c049550125480394f01651ee91370124bea512d01249c0492501217c0485ee601779305c01215c048550121480384f01611de00370120bd7202d01209c048253d405c03c5e00ed7803b5600ed3803a5a00e95805a490168e404a35e44536e7145b984d79004d778115dd0350129338d2400129338a24000ed3c03b4700ed0c03a4f00e92c03a4a00e91c03a4600e90c05a3b0128dc05a3300e53c03947e384ff8c1370164bc0492700e13c03847e2c0ff890370160bc048273d005c03b5a00ed5803a5ee1c92ae72460168f80395e00e55ae51460164f80493600e4bb8602d3c8094f1015012933832400128e380230 14 16383 6 63 11 2047 22 4194303
def cc_25_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe10f840e1035cad703581d603406ae8ab80ae0284da102840943650094021cd5fa0c6e3100c402434900240090024003570d003400034000 0xed71fb0647b80d004a5def496404a555dc9450415def0556f71357ec15a410465d80b9fd05cee91b24236c0169b3b9260ee05b1fb05c00ed7803b4e01697c04a5df2c96f6a25901695c04a55f2894fc725100e93c05a4b01691c03a430168d7c615ff0c577bf157c0c5540394fcf051ef6135aa04bc05927ef817fbb05dedc15dfa05500e13e400477b40d57502f01609d0201700f16403b5e00ed3804a5500e92803a460128d7b515dbcc556f2135ed0175ea0557a40d403c5eec8d36f334500e96803a560129140395e00e53af113601249bb104d3fc114fe01500f17baf34d7a8d1403a5a00e95804a45eb8534ff14500e1780384e7a00d8048263f405803c5f00f17803c5d00ed7c03b5700ed3c03b4d00ed1fb334500e96c03a5a01296403a5700e95803a5300e94403a4700e91804a450128ec04a3700e57c0395700e53c0394d00e51fb0145bc04dc0492f01249c0385f00e15c0384f00e13403847eb4115e70370120bc048273f005c03c5f01715c03b5f00ed7804b5d012d5c04b5500ed4c03b52016d2f7234a012d1c05b4601295c04a5601295405a4bda892805a4701691803a3f00e8f803a3d00e57c05957bbc51c0593fa9c4f4049370164d40592fa784b4059270164940385f01615de60470160fd7403d0120dc058350160bd6b02d01609c058253ec05c05c5a00ed7805b56012d1803a4d0128e404a35bb8537aa145bb04d5e504dea4115e3035016d2c05b4700ed0c03a4f01292c04a4700e90c03a3f0128dc04a3300e53c05947e9c4ffa61370124bc0492700e13c05847e940ffa40370120bc048273e805c05c5dbb8d77a235500e9740495600e53805946bac4d80492e012498f905de84154f7015 14 16383 6 63 11 2047 22 4194303
def cc_25_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x6702d996c09e62f81780a46463230118050f22191008801ca0e00604300006 0x3b5601293405a4901291405a410168e40395e00e53805926f441350804541c05403b5601293405a4901291405a410168e7cf14d4205140385e00e1380582641805803b5600ed1803a5f00e96c03a5700e94c03a4f00e93403a4b01692403a4701291403a4300e90405a3900e57c0395700e53c0394d00e51fd01450164bc0592700e17c0385700e13c0384d00e11fce0450160bc0582741405c03c6c016db36d360012993cc25401691003c6cdb4da005b64016d1004a6c00e91003c5e016d6805b56012d1403a5e01691403a440168fb6d23dbe4516aa12df24495f00455dc0b7c802500ed730e164be04d004a5df1496404a55aa89470e156cf451aa912e410177c40557bc0d70f15cf091b33e36c0169b3c1260c38573c006c 13 8191 6 63 11 2047 22 4194303
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_30 (Nat.sub p 960)) (cc_25_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_25_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_25_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_25_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_25_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_25_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_25_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_25_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_25_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_25_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_25_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_25_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_25_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_25_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_25_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_25_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_25_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_25_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_25_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_25_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_25_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_25_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_25_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x3d109be7145f3ca6f9c1140169fe6254edd2df6e94fc824be4025edd28f6e57fc44b3e2055edcaef811b3c04c1e006cedcabf6e17fbc4b3de155edc2ef711b3b84c1dc16cedc2b802d1fb42bbda05deb5a2f62d37b109bd6945eb9a6f5c537ad08a00a4f00525f52517a908bc9b5de909ff484dfa407fd2037e4dae742d57a10abc995de7127f3891f9c09fce047e4cae732d57992abc985de5127f2891f9409fca047e4c2e00291f9029bc804ddd1237124ff8d481c4937e241ff149038906fba244e192570c0b77424bbf93be0d206fe4df7f03fc0230dfc0bee84937c495be12ddd012eea4ef79481ba937dd40feec8c37502fba02400521ea4d6b714bba9356dbd266a496f6b47bb5925dac12ea496b696b1a9257d962f6ca577650bba9256d89266c40935225fa9127d71ad6b8d5b5c4b5ae02dd4892eb293359249a902fd4813ea6d6b536ada9a5ad4c96ea409401477a8045d34a6e9c5174d09a00a37d2c2ee90d174969ba4045004a7e50d7f44493a2045ca1aee811b3404c1a006cca1abe7ad733d2d994347ced2a65096f284a79ba46cdc12e50947318d998a6ccc532662983312499423bca02fe5ad572d4b39405dca636652db3294c194057004a3e4ad53252a956c5fc8eb655b16f1e6ad90024c791ce3c0d6ad8b58c36cc6136630983182d98c06cab62be0917b046bd8225ec4dae60894b044a382250c3ca860857b0c2b986150c102f608177040b982b5cc152e60a943052b982052ab62b604d72fdac97eb5cbf51c5fa8d2fd06956c53bdda4deed06f74a37b95ebdc2ed5ad5af18b17a05cbc62a5e2d52f12a956a5fab52ddd51b2ea8c17536cba8b65d41b2ad4af7225cb912a5c8912e424972024ab529dc40d2ad49f6e35cb71225b8492dd4996e024ab525db2d72d92b956a47b5d265acd52ad48765b5eb45a25a24d2d106965b52b2d2d59c172cb4ad65a3eb2c12d5a906c16b564350b05ab582d3ac168560a5ab052b58249ac104b56a39ae1a4d70d06b84bd5c246ae0a8d74572b82535c05dab4ab55a13eb18ad58b56ac524d628e6b12ad5684dab9ae55c572ad08e00937aa536552982a92d92ec57975ad54c9765d6ad2eb4ba8d264ba96e9f48d4fa3da7c12cba96a9d6b12ea57a662f532d76990bb2ea56a552652a492950492ea4ba01ad524972806ad47a3ca3c1250096a804ad4023ea011ed144f28024d43a44a1c925000aa8527940026a0012d0292a8148d40024975254ba91e758b53ac569d5ab4f48f27569d3aa5a9d52b4ea8e67509b2ea469ccae4d0d5a684b5383509a12b4d093a68485342399a0ad4d055a6826b3404d974a34ca952654992e82f97413cbcd6a5e6ad2f25a979254bc51a5d04a0092f96c12cb0d2a5968d2c03d00493cac5764c68b2a35d930a2c9b162514a126c54935aa49a5524d0992613700427c3ed7e484932414587daec891b2444c12216c87dabc82d72410d90fb478fd2a43e96e1f4a71da468ec92c3e946358d91aa6c8d53246a982350490fa3b87cafc62d16314930f95d8b63645adb22d4c10f9578a8ae4541b21f28f1346c89a3444d1821f26f1026c88132440982202d91002487c9780211e1c6a90e0545ea2fc355b17a8b70ab5685c9242a8e61526abd45a83db641e9b20f4c10796c83c362f515dfb8bcfdb5e7ed2f414d71fb4a4fda517ed2840a572052a0fd95e7ecaebf6571ff6b8ffa5c7fd283f6549fc2a0fe0507ec2f2f5159f96b8fa5647d1ae3e88e1f4468fa1345ea29bdcd25ee682f72517b8aebdc1797a6acf44587acae3d1151e86a8f40545e92faf496de18d8f0c60785b63c25b1e10d8bd25776d2e3b6951db488ed92476c122f494dd9268bd24f74dae3a6911d5498e992474c122f492dd06b8e805c5e923b9c931cd6a8bd243709af390d11c8268e4034709a9384969c52b8e12567091f3844957a482dc35a6fda8370d59b869cdc3426e12d370959b824adc0265e91cb65161b54a0d94546c9aa3641517a2bed7c6c6be302f455d7a29ed3c5669dad34ed59a7492d3a3969caf2f4535a46b8d205c5e8a3b2f169a14a0cbc5665dad33c941976accba4165d18b34941972accb93e65c272f44d58e6a0c725c6392a31c9418e490c7a3063c9e31c5117a25ec3b5861da830ed21874a0c395c61c1e2f449d7b692bdb415ed2f2f69197b2a2c015c5ec94af61757b07abe3505ec12af41580106ebb26c5d9302ec1b1188ae8c35a5cd2ea30d5918696b824c4612dad89196c47ab61254612d2d4d61184aeb345e599aeacc575184acb124c588922c409118496a6b5a57d2e29ad595c478ae1245352d29a9594d47ca6a3d55d2229a4a955278a692653492aa29295148ca69245389e29c0614d04c8c24a46123a85169428aca135651d1e284d39424b4a12565091ca845351848c9f26c4f93027c1b1182ae9cb504e52e272941394908c1474609fa68951344989a02446097a3049d2a6b4953564a9a5254d192a4b4952564a8ab2544b91824a9415c465ab232969256a08ca5646527232909194728c95a464ab2324d51909a8da4046ca62320d51902a8c04600417a2c4950c69488b50445a4222941110b8861474352521a9190d28c8613d00413a0c9610948083254418aa20c150028be81a6c40d3000515cfd4b08034c3f52a1fa550fd0a80135f009ad9ed1b0f64d87b2603d8b61ec1b0026ae783543c11c1e08d0f026878034009a99da8e0ed4680134b3a12e1d0940e82b87405c009a39ca550e50a80125f38db600496cde2ac6f14637d221bc4f8024b46c46c361b61b0d80d82d86c06c0092b989178c46bc6235d311ae188d48d04b8682503112f19ad70cd6a06225231128988940c84a064150310af18a940c52a06205e0092b184570bd6c85e9542f4a617a510bd278012530092596d178b668a5b15a2d8ab16c4f8024945995c2cc2e00491ca68b456b5c2b52815a570ad0b853456299ab14cd38a648253239298a714c1380248c513542889a1440d00247e47b5a23dab13c9108f4b447a5623d269324909904847a4a23d2311e914944944a24623d221245308f24c4814c23c130048f88d6884534c228aa1144f0024764394c21c260048dc8527842344009199045106f6bc3f3441f91a0fc0d06f6a437b4a1bda30de568786b83c2501bcab0de5286f28c3a2441bc9f0e0d1070468380341bc9e8048c8676ba33a5119ca48ce504672743393619c2f004558568b43225015a2b0c4540566ac2b24117c940ac8e4562b42e150158ab0ac4e45625c2c238158910ac1380228c24b5a14ca8092d58494b424a561252509291849294249461249c8924c44904c0113e0f1ae8789443c2921e1410f09d0784d83c0bc1e0460fda80780d83d2b81e02e0082b02f168394a00bc560dca802ed58174821a12805d1c82e568312a00b95605c9c82e4b82d4700b9220ada802e1581709c0e34a09ca0038d181c49412140071230384c41c2420e04a07c200381181c03c0e01205c1a030900182980c13805c17004118036b40a15000dab006968034ac01a4a00d230065280328c0193900c98814570030ac03240018a600c4e00308c0183e00c130040f80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 978 bds_25 (dagTraceF m_25 s_25 8 f_25) (cur_25 0) s_25 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 256 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_8 : treeBlockF 256 288 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_9 : treeBlockF 288 320 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_10 : treeBlockF 320 352 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_11 : treeBlockF 352 384 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_12 : treeBlockF 384 416 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_13 : treeBlockF 416 448 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_14 : treeBlockF 448 480 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_15 : treeBlockF 480 512 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_16 : treeBlockF 512 544 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_17 : treeBlockF 544 576 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_18 : treeBlockF 576 608 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_19 : treeBlockF 608 640 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_20 : treeBlockF 640 672 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_21 : treeBlockF 672 704 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_22 : treeBlockF 704 736 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_23 : treeBlockF 736 768 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_24 : treeBlockF 768 800 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_25 : treeBlockF 800 832 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_26 : treeBlockF 832 864 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_27 : treeBlockF 864 896 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_28 : treeBlockF 896 928 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_29 : treeBlockF 928 960 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_30 : treeBlockF 960 978 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nj_25_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_7 (fun _ h1 h2 => treeBlockF_at nb_25_8 h1 h2)
theorem nj_25_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_8 (fun _ h1 h2 => treeBlockF_at nb_25_9 h1 h2)
theorem nj_25_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_9 (fun _ h1 h2 => treeBlockF_at nb_25_10 h1 h2)
theorem nj_25_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_10 (fun _ h1 h2 => treeBlockF_at nb_25_11 h1 h2)
theorem nj_25_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_11 (fun _ h1 h2 => treeBlockF_at nb_25_12 h1 h2)
theorem nj_25_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_12 (fun _ h1 h2 => treeBlockF_at nb_25_13 h1 h2)
theorem nj_25_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_13 (fun _ h1 h2 => treeBlockF_at nb_25_14 h1 h2)
theorem nj_25_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_14 (fun _ h1 h2 => treeBlockF_at nb_25_15 h1 h2)
theorem nj_25_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_15 (fun _ h1 h2 => treeBlockF_at nb_25_16 h1 h2)
theorem nj_25_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_16 (fun _ h1 h2 => treeBlockF_at nb_25_17 h1 h2)
theorem nj_25_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_17 (fun _ h1 h2 => treeBlockF_at nb_25_18 h1 h2)
theorem nj_25_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_18 (fun _ h1 h2 => treeBlockF_at nb_25_19 h1 h2)
theorem nj_25_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_19 (fun _ h1 h2 => treeBlockF_at nb_25_20 h1 h2)
theorem nj_25_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_20 (fun _ h1 h2 => treeBlockF_at nb_25_21 h1 h2)
theorem nj_25_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_21 (fun _ h1 h2 => treeBlockF_at nb_25_22 h1 h2)
theorem nj_25_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_22 (fun _ h1 h2 => treeBlockF_at nb_25_23 h1 h2)
theorem nj_25_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_23 (fun _ h1 h2 => treeBlockF_at nb_25_24 h1 h2)
theorem nj_25_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_24 (fun _ h1 h2 => treeBlockF_at nb_25_25 h1 h2)
theorem nj_25_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_25 (fun _ h1 h2 => treeBlockF_at nb_25_26 h1 h2)
theorem nj_25_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_26 (fun _ h1 h2 => treeBlockF_at nb_25_27 h1 h2)
theorem nj_25_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_27 (fun _ h1 h2 => treeBlockF_at nb_25_28 h1 h2)
theorem nj_25_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_28 (fun _ h1 h2 => treeBlockF_at nb_25_29 h1 h2)
theorem nj_25_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := block_join nj_25_29 (fun _ h1 h2 => treeBlockF_at nb_25_30 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 978 (dagTraceF m_25 s_25 8 f_25) cur_25) i = true := nj_25_30
theorem lb_25 : LowerBin m_25 s_25 g_25 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000ffff0000
def s_26 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_26 : Nat := 0x1557000057770000
def ep_26 : Nat := 0x4220000000000000000000000042000000200000040200000200000010020000022200001554000054440000
theorem epk_26 : ep_26 = edgePack 0xffff0000ffff0000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15), (m_16, s_16, 6, g_16), (m_21, s_21, 6, g_21), (m_14, s_14, 5, g_14), (m_13, s_13, 5, g_13), (m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_21
  · exact lb_14
  · exact lb_13
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0dc0ad836c0b215902c815c2ae05702a07500a8054029834c0a605302981481a405202901480a20d10288114c6c794880a6001 0x7014078d40060140140501b24c01049018250040550162400548e00f13c0449000c24001c9001224a0409180f23e0388c80d14a02c5180a13e0244c80804a0181180503e0100c82835a098d582534e090d08222560809381f15a0745581c14e0685081912905c1581404e04c0f80302441517d0445b3f915cf84533c8d7cef3573b0d3ce734739097c04a5e38896cdd25a35c95cc32562f094c04a522e093ca824e28c92c03a4a28091c03a4627490c8a2422248ec8223a1fc8dc6e2361985585a14e1204d83b0560a413802036f20d3fc734beb8d1f8f343e2893f73247d448ff4c237d1c53f27147bf04fef713795c49e4b04f87811de503f7640dd0b02700405c0001f 13 8191 6 63 11 2047 22 4194303
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c83714d198130250ca0941282504a0941206404618c1182304608066ccc0961244404610c010420011801 0x1f92e3d250162a8dcd6639a8c625d4c4aa1257824a74514909285105041c9d03936862550849a082f400467c07cf0099c8a803a38604b8b0901591c0a13c748b4e1159b9ad363564a47ad48d424af0495207294d05241ca3331410726cc84a988932f0565c09cb40d950130d034180489cd4058120a0242c098240d118a81005436280844e0781e08124 11 2047 5 31 11 2047 19 524287
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0370ee092718620c027c2e89d03626c0c0d70ac150498530222440880278210400801002000200000000 0x74719516b1a2b6235ac26ad588f7011a8495e092a40e52af8a483946bc2820e4dae8955c1267c0acb813ad81b140262406844092c1a8100241e048b0130701a54150160a930502909c0a03c100481c05279a8060140a0293093020125935aae6ad58d3aa9a153256a249d4056a70ab4d14e96285284a5e02b2a04e9207c0c0901ca404a50 11 2047 5 31 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782f05e0bc1516a0540a8138e704c1943282504a0522985302604c098120a400620801000100000000000 0x1f5cfad43e25cf6573d05cf08d3b934ec0d02650078e0275efcd6bcb5609d4bab4e07d281f46e8d0b9a56e493b8a3ed055ae14ee04fa10566213b783e075202650c4d676b51d8976ba5509578254ed65242542d45041d3a074db492ad049b385e80119783e2e09b2150 11 2047 5 31 10 1023 18 262143
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4745d0331cc330cc2f4b4ad0b42d0b42b2a86a0a82a09ce70679635454150131485200fc300c003 0x9f14c8c35c9e3545e25c0393c3305c9c1449a3449924493144980444c2341b034933509225c782348f3448e2448d0449b45e974529634d953454b2360495e9415a91156049529014e8c14d8313a8b1361a036713444a244190447c1447814c7c25c782348835e87346692565d24e0495e8615a85156049528414e0394a039468314271135430563204e712388114c8004c 10 1023 4 15 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007086c26a16815c65825425405025004a34814804804804424404024003c21b11a01621601600a60a00a0005000 0x4b6cc13646a264c015cbf154be144bd13c44064a72388f2308e1308d140bb344a62588c25003a44ba144b904404b44af2449c35cae2349334cb523478234ac134aa0348f23caf24aae2468e23cac1288d24caa128b745ab645604b5eb435ab335604b52a434e8c34d7523db223ab1236b0235ad234ab1364d126a90361c026a73449f144a635c03b545f25ca5144a413c3405c9025c03a489e240a215ca105c 12 4095 5 31 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec18ab10620c4188310528a4130e12c207c4f81f03a2740e81d03a060ac01802c2580b014103304000400000 0x50236e1156d6155df14e0394a03946941428613ade1361f036dc46cdb460da36c04a6cd6258c1250d916cd806c9335cd125ccc25003b5cd025ccb250c915cc605c4f1261e026d125cd0250cc35ccb3507c25cc815cc505cc9250c8150c6250c5150d645ebd45dd535e03b5d03b5cb435903b55d4352d3351d2350cf25ece25dcd25c79255ca252c715e4e126c405e1d026c215c 11 2047 5 31 11 2047 20 1048575
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b72ca584a1905189ecbd07a0e8dd03a066ecc181a79486900cd981300600c00f91e03c05289108a04c08001 0x81b6c8126c01e6801e6480a605b24c01e448016c3194c7f86c1c04c01e484d24049b4001d484c94001d484c1407eb4401e584ba500264c7e2487da44026407d1447c84401f4c7b3403e24c0265c7ba587aa5402650442387a154798542a234025341183478a6c432683ca647826039a342b9642993413064110342923401d341083401e584b2503aa4c7724876a4441a40392342b14c289341284c100343c24475a5c01e5801e547525001e484aa4043a387495c7405c71a680266070a5473154728546115471b6c6b36435a640253c2286401f5c49b503e25c70234 11 2047 4 15 10 1023 20 1048575
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc415146881440a00d002801400a0050027833c09e04f027813c09e04c0dca65e22e01700a845402a00d201940c0060000c000000 0x8f928018152326b3283510252f01293a4e49204a429312080e8e80746d2515e920a34884fa420ba1d055900169080963c02b1b2508a92e43c9021c4700503c8e22d46915a326b5183560252f012948074951724901d234589040746d14156898a74484d83807b11035880168c40961a02bd345fe922df3115f8c8a7c335f025af704d6f786b5b6357d11ab66cd4c096a59734fc39a7608d2c076957f34701da35f0d0ed668565256ad92755457ea42af4e14fa40a3d1c4fe7c27b3b1373709aca44963a0ad0c04e0100b00ed321249803a5c8512c420950074a003a484d92041c5520c0a8b725c01d2a2d09300b49005a444a120194570c42983a05c1b826190930072883904c 13 8191 6 63 11 2047 21 2097151
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fe709c2438c621809f1749c16c59260562581425014044d104402f0441004010040100040000000 0xa3356a2b4e0265ea225aa1a5602652a124e01e4a01e46a0a42a015e9f94638126900568804e9ea4c3813c9e04c09014088149cb5008014078148784c0701406814060149a35005814050149714c04814981500305497140969380283c9d35a9c3569bb4e9b3429aa5a99a569924e98a42979569614e9592e8f0568684e9503e0181401e4891a5c 10 1023 4 15 10 1023 20 1048575
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409409406f36e06e06836806805a75a05434293e238338022b2012002002002000e9083080080080061041040021001 0x2c88b562456b09ad580d58094bc04a5201d2557c9240748d5e24101d1b4dc4f6ba26b4512d39092c8815a2609d5c0361000b00ed72b26a07b15c025ae568d62b06a804b50ab92a5004f2ac0a93013402492060052a86d9443683c9b254cd82704c868134978920741902e0292e1340b00a4b44d0072481501401dac544d40ea69950348a79a2504d026e4985c134960920701302802877134a69ae00ed60076a94c35001da452cd02944b93f13ca482e1c051256268130143d8ae1dc4d0f62887714c 12 4095 5 31 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81886c2d80ac3582b05609c9382704e09452064048090108e1026e482901202404800c41002000200000000 0x2fc4996d45cbea2a578d70074991605cbd9225e4d12e848978144bb8225d0d42e62b877134b81a25bc512dc0897a45ebb22901297aea4b572256025295c493ada49b5114da58a2cc44d68225b6c1251200b00e922c26b36a3510252f01293ad249204a42b412080e8e80746d6715d9c0aad184b4e624b6605e920234500f84402d63250 11 2047 5 31 11 2047 21 2097151
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008007086e16a26815c65825425405025004c24c04634414404404404024003c21b11a01621601600a60a00a0005 0x2636681192d06c99f25ccf12a6749333824926064b8118618922de4816e240c29ac5b4d40076899a244cc8a2660110096898c144bd9ae62c4d2e869994134b811e6404a32046877134c481a5bc933186958b346b71266240a32c8b595456025af64cd6b246ac04b52c21a75b4d372246c7513dc789d6384db1a26b8a13499092e200d84a02d7e244c30a2615170078a95f35cc212660c4922e0b97135c01da45f4d03024b98005c 12 4095 5 31 11 2047 21 2097151
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d8315620c4188310620a5148261c25840f89f03a2740e81b13606c0d81b036058ab016028206608000800 0xdf89a70095b6a4abbe24e01d2500e91aea48535135a2096ef44945002dbb46cdd230012db36a6b1a0350dc9366e05b36e0d97435cd70ae6a4540076b9b025cd68ae6a05434a0b9341251380b6c09434e2a1ae25cd69286a4d73506a1a725c3d8ae6901734a4a1a4050daa2f675177686bc03b5d01dae64cd64076abb3352d91a8ec4d435e4bdac15ed58aeea8570f22aba615299892e8c1784c02da125c 11 2047 5 31 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03601ac1c44c08a0010007c13e01f00d885852c01486a405202900f167803a09b08c845c21c48e007002451008314006000 0x3b126780d70076b003b54ef9a800ed23bc681dd25cee0ae76c0f0078be03c5e01e2d817168078ae03c5601e29813148076be03b5b02dad00ed5c076ac03b5302d2f81695c0749fe324d01d2380e9140747e03a3702caf81655c0729fe114d01ca380e5140727e03937ed0938161580709c0383e01da675c530076b9d8358eb1aa00ed40076917a340ea92a7501532c6b803b54c99a6016d200b68975340b212e584932380b91904cb19a600e91236099d136c01db400ed93a06c19534c01da273c9b2c4499ce16ce6836468132e868003a48bc92000e922f048003a48bb92000ed62ec6a004b4ce59a4728d1009681c9244e40a271c113846d004b60e01aa714953880a9a1254e12366d5192d26c804a4c9383200ed72e86a07b15c 13 8191 6 63 11 2047 21 2097151
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8001d0c7305c817105a87670d981660198062117c35f017815e017805e017415d0144c4f093034c01300412c7641d003ce0f0004e0004000 0x1317a0445a80d15804c52808d6a013568009599124e7fc8f9fe14d7a0514350160c00500493400e951fc36c2d0da1f13647ecd81ed1347e81b02f0147b0511f50340b80508e2447dcd71f62342ac511f50342ac4f0038540b40500385c012d4004c5e7c9169f1456013149f035a7bcd59ee24d7a0915ed1562ac539ec13e4440990f0340b00510e03400e0902b01400ed61ea3501d4d31e93487a0d11e73404c89304d14c0c40d10d0240a805003c5f01716e1d45a00f15e1b45601714c05b5f012d7a1935b854d6a1335783cd5805b53012d4805a5f82c95e0a24f00e91e0623f61c8f6052377f48d40595f7e455df814f00e51df413f2a04f5f31377ac4d5e61270161780384600e0d90c0260a405805c5a00f15804b5e016d6805b56012d4805a5e00e91803a367804f5e41357744940585600e13805c5a00f15804b5e016d6805b56012d49e023d7888d40595e00e518039367704980585600e13876034 14 16383 6 63 11 2047 22 4194303
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc915442a010538203b19d80ec07602e356829874c026013005cf2c09504a0234714189044802400a2020c1000410200100002000 0x16d7c03b5d924d6e15359016d5c03b55920d4e45351012d3c05b4b016d1c04b4391097e4125d8f495da225501293e3a2478d08fc05a378cc57e3015d8b055cc315501253e2914788c4fc0593787c49c0485e012138058364740983b01601317805c5d85115404c5200ed5803b55012d359624d808914b714d7c05140485e00e118058364700983a01600f17805c5d00ed7a1c35d012d3804b4200e97803a526548f60123500e578039522d84f5ef13500e1780484e00e0d91a0260e005805c6c8491921a35c012d30038440160d005b56848d5405b4e860d359323d85c8d4b413d8584d40485e00e118058364640983701600e11214458012db212358016d400386c0161700383484917805c5d00ed7405b49016d061125d80c9561015d7c45540585e00e1700484e00e0d9180260d8059150240128d003a54838db19336880cd920d3608008d20c06c450091ff24481c0d1130245c0d120935c6449120813481c0d19123c00e1511202400e17004b50 13 8191 6 63 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x880f99f03e0766e85c8b816e2d857bac3580b0115220422840db1b036060cb89612a2504988c718030049809 0x9011b005b6c8fcd81af25c8f85b23b06c8f09723b06c4900912302400e9700483400e91004a508e4db1933688e0d92373608d89b235034488090c71640121304101400ed363234900ed1626341888936312458ac558c71468944f9210263245722f46c016db22e3608b49b0c715c8a81b22b15c8a81b0400140fc0500395c0120d003a440129422836c2d0da227364898d822516c8900d03e01447c0d0048240f40522236c884da079364880d8133264138590420344780903c014 11 2047 4 15 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa002800a00244f91024408e0db226c0180c600150c5401500510d4405101401491ca6029008c61d187401d0038f0b0c2c00b0004a0100001 0x12d7a2135a984d5804b52980d3803b4a00ed19e734297c95a5e24e97455a5c14e934179db0461bc0da5a24c9645306f03cbc517ef045bba915ee4453b84d7c04b5eb7cd6eda35ab50d5ec0356ae4d4c04b52ad4d3ea534ea80d2c03b4aa74d1c03b46a68d0e89342a0c95a7924e9c055a6314e93017e1f05779813dda0479880fe5b03d9600dc6e0354a40944801500ed7405b5900ed5405b5101297804a4e0168da5615d9405564f1250121180583e00ed7405b5900ed5405b51950976502550125780494e0164da4e1260121180583e00ed72513501e81707a244012d7252358940d5004b5093c9524e1549340f004b5f012d6c04b57012d4c04b4f00ed3404b4b016d2404b4700ed1404b43012d0404a5f01295c04a4f01293404a4795491405a3f0168dc0495f01255c0494f0125340494794c5140593f0164de4c127012158048460160f805c6c86118003b64928d500486c0160d21846801719003b6c0121b0058440120d005c5a01715803b5e016d3a1834d8dc8f6472358984f646135012178038460160d8048344a0098470166bc9900484c49409003b4d90cd2403b458dcd063c2566bc91a3623e88853642145118059b025c 14 16383 6 63 11 2047 22 4194303
def cc_26_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008008005b35815805805805805805615603513403403213203203203203203013003003000b3043021001000 0xa0916a804569fcd6a7e35601297804a5200e92a7d24900e91a7c24100e8da7215699853a7b1364c80f67a0359780b47202514405403a489cc9726c3599e0d4404a5e01293a7724901290a7624100e8e803a369d457a741469c84fa7105d1381565d02d1a00952f0159b89426825c9bd16a6d4569b0d6a6b35601297804a5200e92a6a24900e91a6924100e8da6715699853a651361340f6640359700b45c0254b00546f0444a8090490141e817076034 12 4095 5 31 11 2047 22 4194303
def cc_26_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc191720621b0b602b0d60ac1582724e09c138251481901202404238409b920a404809012003104008000800 0x28f35c00ed229b340a7c9729e15ca709328b45ca6d1527c35c00e9326915ca6491297344a4891296144a5411292350a4417076034a38d128d144a301129845ea5114804a5ea4c96a9025601294a8f24ea2c935ea04d7781153603579c0b68a02515405403a489fcd668835101297804a4ea1c92404a42a1890403a3a00e8da8515e9d051a6713ea101753305597c0b47302514c05681250 11 2047 5 31 11 2047 22 4194303
def cc_26_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d83b0760ec19a320e21bc549a714a294118a304227c4f81f03836c2d81b0360644444800c218030003000 0xafc97004c6caf919286364af4972bc254aec93276164ae80928e230a34902a4248a30902a3358a2cd4003b44ae0912b7144ad811004b44aa01129935ca9c0d29234cac80d28e23cab40a28d24cab00a2ad234ab04d076034a30932a834aa9cd1ab445aacd15804b5eac4d6ab0356012d4aa234ea2cd36af236ab84d87503daac0eaaa036aa40d6a60344dc09456015a70912a4044a8d17003c549f4d72a224c9a8572a1024 11 2047 5 31 11 2047 22 4194303
def cc_26_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec7d83a0f40c1580300600c0180284500947016003c2780e09c0342680d0181300600c018030060099409800 0xed72923501e8172dd034b7895ad3255b7093803a4a00e91a932424e80d62102db6c09459015b651b2d8460012db2d3358af8d42d726cb585b2d506ca48d72ca05cb1414003b5cb38972cc15cb24172c40504e409458015b38942c3050b30942c2050b28972c9250b14d72c4350b0c972c215c1e8172d345eaed176d235e00ed7403b5cac4d6403b55b44d4ad0351b3cd42cd25eb2c57ac805eb1c176c605c1e4156c10524e009457015 11 2047 5 31 11 2047 22 4194303
def cc_26_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xab027cc7b91ec06d39b405f38f623d00f403b08ec03b00cc82928a40260c98026009801b2c6c01a0460216085020b242c00b001850504005 0x30145ac0115804b5ebfcd6a27356012d4afe23d53c8d664126890159f504e2a40f803c5f01716f2645a00f15f2445601714c05b5f012d7b2235bc78d6b1c357c60d5805b53012d4805a5fc5095f1324f00e91f0f23fa948f70e237c188d40595e00e5180393698c4980585f88c15df804f00e11f0303f2a00f702037bf40d54e02716805405c5a00f15804b5e016d6805b56012d4805a5e00e91803a360165580394e5340f6fb03552809404c5e01716805c5601314805b5a00ed594d24dbe49140595600e4f80585e00e1180383652409803c5f00f17803c5b01716803c5700f15803c5301314803b5f00ed6c05b5a00ed5c03b5600ed4c05a5f01695c03a4fbe893403a4700e91403a3f00e8dc0595600e5380393e01617c0585700e13ef804d00e11c0384500e0fc0383752009c03b4cbd413003b5cbd8d62f435400ed4003b48a60d02f3254bc8552b435c00ed52b134c016d2005b44a4cd028225c9fc9326f15c9b05328134c00e9126e14cbbcdb003b6800ed92ee360accd3003b44bb49b28024cbb05b26d14cbac1b29234000e9229724000e9229624000e9229524000ed6294350012d32e9348ba0d1004b40b9c912e6144b94112e0368012d82de354b8c952e2154afc952e046cb4d1928736401293277164 14 16383 6 63 11 2047 22 4194303
def cc_26_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x85b045d3ba0740e815faa1522a050b9e33a2740e81942c6580a89502a0504a01401181c43803400600000000 0x5b56c6cd5405b4ec84d36b123dc808d40495e00e518059369b0498b403dc7c0d46201500e5131d458012db31b358016d400396c01657003934c6d17805c5d00ed7405b49016d071a25dc309540595e00e5700494e00e4da6b126c6417627055184056681240128d003a54c5cdb2b1368c30d9316360c248d31516c99c49308244c444d266124a38d131235cabc91311134c400d2af23c00e5526512400e57004b5001317b0d45ac3115804c52c2cd6b0a356c2495aaf24ec208fb0704d53c114600152341130535cc108d1ec1342a4110039442a40f05b014 11 2047 4 15 11 2047 22 4194303
def cc_26_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0752ba81d01e806e1b701b80d61ea07483a01ce0e606f8f703b805c02915480a20d10258ca6232819003261800030000000000 0x3b4dcfcd2403b45cccd0738256b3491b3223e5501373e0451b0056ce25ccf11b005b6ccecd82cd25ccdc5b33a06cce09733716c9d04927312400e9700493400e91004a50cd4db2b1368cd0d9333360cc89b3311349c84900495c3101906701400ed772e35900ed55fb3515509772d2559c4498c40568a8119fa03e3181732b46c016db32a360ca49b22b16c31017005b5f00ed774535bc78d6405b5700ed5744353d04d4404b4f016d2c05b47012d0f4025fcf497739257b0095404a4fcd891f3023f0168dc0495e012538059369c049b2f05fcb01772805730c1540484f8a411df903f0160dd5202719805404c5e0171771d45501314803b5600ed5404b4dad09370b245012578039460164da6f1262dc1370104519405403c5e01717403b5ec94d7404b4e012d0803a5e00e94ab323dc288d40395e012538039369b44980385e00e148b603dc000d4630150171b31b464c8cd7004b4c00e51005934 13 8191 6 63 11 2047 22 4194303
def cc_26_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd803600d80330ccb072c0c713103c403100c403100b832524940218e8601e0e56895804a312803e307a01e00606121848012000cf000c000 0xd7d16b5e456012d7b5d35acd0d5804b52cc455b1114eab84fb5c03d3b40d55d0255b81135a35c7fc8d35913462011003a446200f15c024d5916b55456012d7b5435a8e0d5804b52d4c4f4ed1359e84963505681c1398803e00f17c05c5bdc916803c57dc115805c53016d7c04b5edb8d6f6a35ada0d5f64356016d4c04b5201697803a4600e8d80595fcc055f1314f00e51f6113fa944f760137d6c4d67912501617e3405782813c03847d600fd8703dd5c0df5203556c094ec01701317805c5a01715804c52016d6803b5601695803a3e0165780394600e4d8eb04dd40114e901501317805c5a01715804c52016d6803b5601695803a3e3ac5374e1450161780384600e0d8e801600f17c03c5e00f16c05c5a00f15c03c5600f14c04c5200ed7c03b5b016d6803b5700ed5803b5301695803a4e00e8f80595f01655c0394fd3c5340394700e5140393f00e4dc0585f01615c0384fd341340384700e1140383f00e0dce701700ed7405b5900ed5405b5101297804a4e0168d8049460164fb4b05d5601555702500ed3405b4900ed1405b41d24935582450125580593e0121780484e0160d956026012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101297c04a5701293c04a4d01291f4a2450168fc05a37012558049460164f80485f01215c0484f01213404847d201140583f0160dd550270171b32146000ed93463540125b005934c851a005c6400edb00496c0165100493401716805c5600ed7805b4ec84d373323dd0c8d40495e00e518059360124d2781267ec0f7420351b4056cd26401253275124 14 16383 6 63 11 2047 22 4194303
def cc_26_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x91064408b1a20388022007e29f807d05f4077195624541140324cc802c18b002c00b001f34781171c5c017005c0083c1c107000c4000c000 0xb305737f46c016db37e360ce09b2cb15cdf41b004a5c68c1916602400ed777a35900ed560d3513c457779155a10495a30568ec11a0c03e6941737746c016db3763608f09b37516c68c17005b5f00ed778835bda8d6405b5700ed5787353e10d4404b4f016d2c05b47012d0c04a5e01293805a36e0c57f8015ddf055ec015501253f36147c504fc05937a0c4977b05fde0177740576881540484f8e811e0b03f0160dd650253bc05c04c5e0171776945501314803b5600ed5404b4d01297803a460168dab414dd7c516821256581375604559009403c5e01717403b5edc4d7404b4e012d0803a5e01293803a3600e57803952acc4f75e135a004940385e00e1499503dd540d5620250171b367464dbcd7004b4c00e91005a34016d5b67355016d3b6d34d01297803a460168dab113ddb04d67f12564c0f76b03558409403a44da516004b6cd9cd6005b5000e9b005a5c00e8d36745e01717403b5d016d2405b4101697803a5c01293803a36d98577341559f84976505d8e015560025a345136335cc208d2ae144d880d003a44ab84f27b124 14 16383 6 63 11 2047 22 4194303
def cc_26_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80b600d803582bd66f40bd02b8fae02b80ac0ab00ac02a829165831600150c540120c2880a0022187061c007000d3c2830a002800028000 0xed239f34000ed239c34000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e804bf9e12701213c048470160fc03837e740bf9b02772005c04c5a01315803b5e016d3b9923d7288d79813d3ec4d40485e0121580584e00e1180483e71c098f901600ed239534000ed239234000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e584bf9412701213c048470160fc03837e4c0bf91027b9405c03c5f00f17404c5b01316803c5701315803c5500ed7c03b5e00ed7404b4f016d3804b4d01297c04a5701693c03a470128fc04a3d0128e804a370128dbab235e908d00495f01255c0594f00e51c0493f0124f40493a0124dc04936e844d79a134b9049c0485f01215c0584f00e11c0483f0120f40483a0120dc04836e5c0d79003471809cf801700ed3405b4900ed1405b4101295805a3e0125780494e0164db8e04d3d4114f401500ed3405b4900ed1405b4101295805a3ee30534f51450121780484e0160d8f3016012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101295804a460168f80495f01255c0494f01253404947e345140593f0164dc0485f01215c0484f01213404847e2c1140583f0160dcf20170171b36d46000ed93893540129b005a34db51a005c6400edb004a6c01691004a3401716805c5600ed7805b4edb4d3404a5e00e91805a360128d31613de184d6881258340f7850355a809404a5cb2c5928512400ed778235900ed5716351b2c55b37146c544f8f105de0415567025 14 16383 6 63 11 2047 22 4194303
def cc_26_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xba02e80ad36b40ad02b40ad025979602580893624089022408901c973bdcec03b00b0f2c00b002a08a802a00a020f643c00f0000f0000000 0x1717403b5dbbc977be25500e5580494e0165180393e00e4daec126408177bd05540005405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfbb14fee851c0493f0164dc0392f00e49fb904fee011c0483f0160dc0382f00e09dce01701717403b5d744977b6255408577b515500e1580484e0161180383e00e0d9cd0263fc05805b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfb314fec851c0493f0164dc0392f00e49fb104fec011c0483f0160dc0382f00e09eeb01700f17c03c5e01717403b5f00ed7803b5d00ed3c03b4e00ed2c03b4900ed0c04b4200ed0403a5f00e97bc425defc97003a5700e95403a5201293c05a4700e8ff7023d00e8dc03a3500e57c0395eef0577b715c00e55c0395500e5480494f01651c0393fc904f40393700e4d6ea12700e17c0385eed0177af05c00e15c0385500e1480484f01611c0383f86c0f40383700e0d5cc0273f805c04c5a01315803b5e016d3804a5e01295805a4e00e91804a3eeb44f6e8135b9c497ac03d7280d5c902500ed23a934000ed23a634000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937ea84bfa812701213c048470160fc03837e9c0bfa50273f405c04c5a01315803b5e016d3ba323dba08d40495e0125580594e00e5180493eb9849ba203d3ec0d4fa015 14 16383 6 63 11 2047 22 4194303
def cc_26_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x2840a10250d940250087361c08701e8d52a092e240090017345c017005c01700017 0x4c5e012d6803b5600ed1404a5e00e93803a36f44536f4145bcc497d004d758115d502501317804b5a00ed5803b45f38936f42450125780394e00e4daf2126f341350804541c05404c5e012d6803b5600ed17cb24d758917ca14d4205140485e00e138038367500990601600f17c04c5e00f17403b5b012d6803b5900ed5c03b5600ed4c03b5100ed1c03b4600ed1404a5f01295c03a4f00e93403a47f3c91403a3f00e8dc0495f01255c0394f00e53403947f305140393f00e4def112701217c0485700e13c0384d00e11fc904500e0fc0383774c09d0501700f17c04c5e00f17403c5700f15404c5301314803b5700ed5803b55012d3c04b4e012d3404a5f01695c05a4fdc893403a4701691405a3fda88f405a370168d40495f01655c0594fc98534039470165140593fc784f4059370164d6f012701217c0585701613e1d04d00e11c058450160fe1503d0160dc0583574809d0401701717403b5d00e95804a4e01691803a3e00e8daef15df18556ed125744177c505573c09405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfc314ff0851c0493f0164dc0392f00e49fc104ff0011c0483f0160dc0382f00e09d03017 14 16383 6 63 11 2047 22 4194303
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_30 (Nat.sub p 960)) (cc_26_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_26_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_26_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_26_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_26_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_26_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_26_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_26_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_26_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_26_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_26_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_26_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x3d029be804df2522f9a937cd09be4945f2926f94537c908a00b4f005a5f8a557c50abd7a5df00a7f8051fc009fe0047ebd2e77a957bd0abd795dee0a7f7051fb809fdc047ebcae76a957b52abd785dec0a7f6051fb009fd8047ebc2e002d1fac27bd603de411af4a4bfa9681d2927e9417f4cd03a504fc8234e891ef440f79026bcd92fe7da073649f9b05fce340e6c13f204d39847bcc13de401af224bf95681c8927e4417f24d039104fc8034005a1f1c1378b28bc614de2c2280293f896a9ba35bdd1a9f0a4d78506bba351dd0aff02d67810abba15ddf6366fad837d0d9ba157dd02fef2d67792abba05ddd6366ead83752d9ba05700523ea516b716bba9456dbdae6a4d6f6b69bb5935dac1aea4d6b698b1a9357d962f6ca577650bba9356d89ae6c40d35227fa9137d722d6b915b5c6b5ae03dd489aeb2d7359269a903fd481bea716b538ada9b5ad4c9eea40d40147fa8045d34a6e9c5174d09a00a37d2c2ee909174949ba4045004a7e8cd53286b794353d091ae840d7286a39425fcf9a4e7c117284bb9d46cce9b06741b3284af9ba5ccdcb665091f316d998b64cc5b06629b3312699423fca02fe5ad672d4ab9405dca636652d83294d994057004a3dfb16b256bb7ec56c8dae5fad6f1f69b8fa35c7c1adfad6b1d8b17eb57c662f632977190bb7eb56c55b662ad83152d97ea57bf527e20d731026988034bf51fdfa8df078b583c56c1dad60ed5b074ad83a3ec1c26dfa8d7046b982234bf41fdfa0defe8b57f456bf9ad5fc8f6fd06a0093fbec1adf0936f948b7c04d0049bde4d62f509979354bc92a5e4552588bf2c45bbadb65d6d82eb4d97596cbac364b115ee569172b44b95225ca512e50892c453b892a5c4552586bf7046c961addb695add0696da4eb6c12cb0d6ad58d96ac60b55365aa5b2d50d92c357b062f582d7ac16a560b51b05a859c942c14bd66250b04af592972c94a16085eb042ed82172c26b961350b092e584572c10a52c356afd2e575192ba4b95d254ae926574092586a75b244ad8a256c1125869f5345aa9a2b5640d2a66b553356a991b54c4daac46956134a981d54c0daa606b53b4aa9da354c0d25869d52044a862e542932a10492c34ba792e53c5725868f4e24ca6e2a4b0d0e994894545ea55a252a5129508945452a292d522d42910b945256a2927518d128c28946044a2926d140965868542351a1124d08906842bd4205d9612b4f516a814a13d4569e9ad4f4d5a7a4933d2419e89b4f40d65849d38b519c524ce2906712bd389469cd2e4e24fa710bb2c1569922d4dc942648ad3235a991ab4c8926644833425c990ab4c853a6426d32035960a74b00fe5c6ad2e34e9712b4b893a5c2ad2e14e9601ecb2932592992c03700493cac5764c48b2a25d930a2c9ad62516a126b549352a49a5524d0792612700427c94d521f6b70fb539191ac8c4d61f6a30fa5f909a4c845161f4bb1f46c8f9b047c5b21f4af1da5c8ec3643e91e356d91ab648d5b046a9b2350690fa3f87cafc62d263148b0f95d8b63645ad822d4d90f9578a8ae4541b21f28f1236c891b2448d82242d91203487c9fc40db2206d11036087c9380211de68b50e35d79a2b434d71e66b70b34d8591ac2c4d5e66b50a458799abc2117a104bb0815d799ab418db20c6c10606c7992bbcc93e076b90393481c1a3cc8fde646eff45a7fa2b3fcd69fe6acff2567f91f3fc535e646afd36c7e9b03f41b1e62aef314f7d5ae3ea8d1f5068f313f7989bbd9169ec8acf635a7b1ab3d8935ec2acf613e7989abced41e7690f3b4479da03cc49c0107ef213576926bc48d5da29aedb5c76da83b6d01db4b8ed95c76c1e3b449c0106eea35875ca63a8d51d44a8ea0544322fa1916dcd6d8e6b607353639a5b1cd0d88645771da438ed11c7488e394471c2221914dc44a8e2054431afb851b10c6b6dea566fc9a37a939bd24a8635a6de3636f181b74d8db96c6dc36218d5da38bcd1b5e68da9346d45a36a0d825068d2f35a971ad4a0d195e68caeb46571a76b8d3b5069d2e346549a44a0d205068c2f218d59a14b8ce4646712e3389519c498ce124431a9b3091198288cc044431a7b11169888acca134621ad310d598846cc82346209d3104d98826ac5b4a62da33104d189050c4036431a730c511838b8c1a4c60c92218d2d804b8c005c431a3afc9317d8a8863435ed222d917977688bb9445dc222d91496c4b4b9b505ccae2d89596c49cb73445b8a22dc1116c49ab6125431a12ccd4566492b3241598aeacc1790c4acae45a58d282b91595c6b4ae35657124ab89055c26aae036431272acd61596a0ab3545592a2ac1510c2bea9b6c54db021855d4f6a0a7b4853da221853d496b8a4b50525a0292971490b8861474309fa7ed593f69c9fa5a4fd2b27e9393f4849f95e4fca32184f53c4989e04c4309ba54d69396a0953564a9a7254d092a4b49a3504a92b2549392a484981504a8ab25a5012d2709514e4a8972540f90c24a8f35147924a3c9051e2bc8f14648d2e23c4f91e0ba8f02d47d2823c0550c0ac86c5a46d2821b1590d6b486b5643524a1a905154b886956434a721a4d90d06a8682d4392021c8e10d02a8604e00413a0c9610949883254418aa20c150028be0145b3fdb61fe9b0ff4c07f96c3fc3600515cf96887ca483e5221f2510f9088014533cd2c1ecd00f34a8799543cc2a004d7cf04d878260009ab9da920ed4880134f3a12e1d0940e82b87405c009a39ca550e50a80125f38db600496cde2ac70234378a71bc4d8024b46c46c362301b0db0d82d86c06c0092b989178c46bc62352311a8988d40d04b8682503112f188974c44b865b5c32da8188948c84a064150310af18a940c52a06205e0092b184570bd6c85e95c2f4aa17a510bd278012532e5a2172510b90880124f2a62d153158b546854b5a2a5ab1528e8a946c54a352b92515c918a9468561282a49b1544a0a906c0124e29da2148d70a42885213c00925942570a10b80124727ca613cd50024864e14422e2f130d10984884c04422e29116d348b68a4595a249a81249708b2ac4594e235a211a9108d0884594d22c9b0049080247641b5e20da3106568832ac4194e20ca10048e8802984004c0091b8ded687a6a03d25c1e8ae0f41706f6ac3b2341d89a0ec0d06f69c37b421bd2b0de9386f47c3793e1bc1f0048d8676a233a5d19ca48ce504672543392619c2f0045585b8b43215016e2b0b6d685b6ac2da3516ca48b65045b2542d92616c1b004538496b42c350125ab092d38496842a1501252b0a44e04949c2495a13da80925584929c2624c124a10924a44907c011360f1a88789743c2921e1410f0950784983c0bc1e0460fd2e0780f83d4a01e0260082b055168392a0154560a9ad054d582a46a151490a8a08544a82a24c1825c0a82b0541382a06c15a400ad1c0540980209c01b5a09da8006d580369c01b4208ca80069582127001a4e00cad03cd40032ac0194e06d26006508032520c25000c2b02a900154700184e00c1f00892811480022460111f0088c80429406240010a30084f8042640204a01d200081180407c0203200c120040d80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 978 bds_26 (dagTraceF m_26 s_26 8 f_26) (cur_26 0) s_26 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 608 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_19 : treeBlockF 608 640 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_20 : treeBlockF 640 672 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_21 : treeBlockF 672 704 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_22 : treeBlockF 704 736 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_23 : treeBlockF 736 768 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_24 : treeBlockF 768 800 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_25 : treeBlockF 800 832 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_26 : treeBlockF 832 864 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_27 : treeBlockF 864 896 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_28 : treeBlockF 896 928 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_29 : treeBlockF 928 960 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_30 : treeBlockF 960 978 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nj_26_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_18 (fun _ h1 h2 => treeBlockF_at nb_26_19 h1 h2)
theorem nj_26_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_19 (fun _ h1 h2 => treeBlockF_at nb_26_20 h1 h2)
theorem nj_26_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_20 (fun _ h1 h2 => treeBlockF_at nb_26_21 h1 h2)
theorem nj_26_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_21 (fun _ h1 h2 => treeBlockF_at nb_26_22 h1 h2)
theorem nj_26_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_22 (fun _ h1 h2 => treeBlockF_at nb_26_23 h1 h2)
theorem nj_26_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_23 (fun _ h1 h2 => treeBlockF_at nb_26_24 h1 h2)
theorem nj_26_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_24 (fun _ h1 h2 => treeBlockF_at nb_26_25 h1 h2)
theorem nj_26_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_25 (fun _ h1 h2 => treeBlockF_at nb_26_26 h1 h2)
theorem nj_26_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_26 (fun _ h1 h2 => treeBlockF_at nb_26_27 h1 h2)
theorem nj_26_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_27 (fun _ h1 h2 => treeBlockF_at nb_26_28 h1 h2)
theorem nj_26_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_28 (fun _ h1 h2 => treeBlockF_at nb_26_29 h1 h2)
theorem nj_26_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_29 (fun _ h1 h2 => treeBlockF_at nb_26_30 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 978 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := nj_26_30
theorem lb_26 : LowerBin m_26 s_26 g_26 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffffffff00000000
def s_27 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_27 : Nat := 0x1557577700000000
def ep_27 : Nat := 0x4220000000000042002000000000040202000000000010020222000000001554544400000000
theorem epk_27 : ep_27 = edgePack 0xffffffff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_20, s_20, 6, g_20), (m_21, s_21, 6, g_21), (m_18, s_18, 5, g_18), (m_17, s_17, 5, g_17), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_20
  · exact lb_21
  · exact lb_18
  · exact lb_17
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0dc0ad836c0b215902c815c2ae05702a07500a8054029834c0a605302981481a405202901480a20d10288114c6c794880a6001 0x7014078d40060140140501b24c01049018250040550162400548e00f13c0449000c24001c9001224a0409180f23e0388c80d14a02c5180a13e0244c80804a0181180503e0100c82835a098d582534e090d08222560809381f15a0745581c14e0685081912905c1581404e04c0f80302441517d0445b3f915cf84533c8d7cef3573b0d3ce734739097c04a5e38896cdd25a35c95cc32562f094c04a522e093ca824e28c92c03a4a28091c03a4627490c8a2422248ec8223a1fc8dc6e2361985585a14e1204d83b0560a413802036f20d3fc734beb8d1f8f343e2893f73247d448ff4c237d1c53f27147bf04fef713795c49e4b04f87811de503f7640dd0b02700405c0001f 13 8191 6 63 11 2047 22 4194303
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c83714d198130250ca0941282504a0941206404618c1182304608066ccc0961244404610c010420011801 0x1f92e3d250162a8dcd6639a8c625d4c4aa1257824a74514909285105041c9d03936862550849a082f400467c07cf0099c8a803a38604b8b0901591c0a13c748b4e1159b9ad363564a47ad48d424af0495207294d05241ca3331410726cc84a988932f0565c09cb40d950130d034180489cd4058120a0242c098240d118a81005436280844e0781e08124 11 2047 5 31 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0370ee092718620c027c2e89d03626c0c0d70ac150498530222440880278210400801002000200000000 0x74719516b1a2b6235ac26ad588f7011a8495e092a40e52af8a483946bc2820e4dae8955c1267c0acb813ad81b140262406844092c1a8100241e048b0130701a54150160a930502909c0a03c100481c05279a8060140a0293093020125935aae6ad58d3aa9a153256a249d4056a70ab4d14e96285284a5e02b2a04e9207c0c0901ca404a50 11 2047 5 31 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782f05e0bc1516a0540a8138e704c1943282504a0522985302604c098120a400620801000100000000000 0x1f5cfad43e25cf6573d05cf08d3b934ec0d02650078e0275efcd6bcb5609d4bab4e07d281f46e8d0b9a56e493b8a3ed055ae14ee04fa10566213b783e075202650c4d676b51d8976ba5509578254ed65242542d45041d3a074db492ad049b385e80119783e2e09b2150 11 2047 5 31 10 1023 18 262143
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4745d0331cc330cc2f4b4ad0b42d0b42b2a86a0a82a09ce70679635454150131485200fc300c003 0x9f14c8c35c9e3545e25c0393c3305c9c1449a3449924493144980444c2341b034933509225c782348f3448e2448d0449b45e974529634d953454b2360495e9415a91156049529014e8c14d8313a8b1361a036713444a244190447c1447814c7c25c782348835e87346692565d24e0495e8615a85156049528414e0394a039468314271135430563204e712388114c8004c 10 1023 4 15 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007086c26a16815c65825425405025004a34814804804804424404024003c21b11a01621601600a60a00a0005000 0x4b6cc13646a264c015cbf154be144bd13c44064a72388f2308e1308d140bb344a62588c25003a44ba144b904404b44af2449c35cae2349334cb523478234ac134aa0348f23caf24aae2468e23cac1288d24caa128b745ab645604b5eb435ab335604b52a434e8c34d7523db223ab1236b0235ad234ab1364d126a90361c026a73449f144a635c03b545f25ca5144a413c3405c9025c03a489e240a215ca105c 12 4095 5 31 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xec18ab10620c4188310528a4130e12c207c4f81f03a2740e81d03a060ac01802c2580b014103304000400000 0x50236e1156d6155df14e0394a03946941428613ade1361f036dc46cdb460da36c04a6cd6258c1250d916cd806c9335cd125ccc25003b5cd025ccb250c915cc605c4f1261e026d125cd0250cc35ccb3507c25cc815cc505cc9250c8150c6250c5150d645ebd45dd535e03b5d03b5cb435903b55d4352d3351d2350cf25ece25dcd25c79255ca252c715e4e126c405e1d026c215c 11 2047 5 31 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b72ca584a1905189ecbd07a0e8dd03a066ecc181a79486900cd981300600c00f91e03c05289108a04c08001 0x81b6c8126c01e6801e6480a605b24c01e448016c3194c7f86c1c04c01e484d24049b4001d484c94001d484c1407eb4401e584ba500264c7e2487da44026407d1447c84401f4c7b3403e24c0265c7ba587aa5402650442387a154798542a234025341183478a6c432683ca647826039a342b9642993413064110342923401d341083401e584b2503aa4c7724876a4441a40392342b14c289341284c100343c24475a5c01e5801e547525001e484aa4043a387495c7405c71a680266070a5473154728546115471b6c6b36435a640253c2286401f5c49b503e25c70234 11 2047 4 15 10 1023 20 1048575
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc415146881440a00d002801400a0050027833c09e04f027813c09e04c0dca65e22e01700a845402a00d201940c0060000c000000 0x8f928018152326b3283510252f01293a4e49204a429312080e8e80746d2515e920a34884fa420ba1d055900169080963c02b1b2508a92e43c9021c4700503c8e22d46915a326b5183560252f012948074951724901d234589040746d14156898a74484d83807b11035880168c40961a02bd345fe922df3115f8c8a7c335f025af704d6f786b5b6357d11ab66cd4c096a59734fc39a7608d2c076957f34701da35f0d0ed668565256ad92755457ea42af4e14fa40a3d1c4fe7c27b3b1373709aca44963a0ad0c04e0100b00ed321249803a5c8512c420950074a003a484d92041c5520c0a8b725c01d2a2d09300b49005a444a120194570c42983a05c1b826190930072883904c 13 8191 6 63 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fe709c2438c621809f1749c16c59260562581425014044d104402f0441004010040100040000000 0xa3356a2b4e0265ea225aa1a5602652a124e01e4a01e46a0a42a015e9f94638126900568804e9ea4c3813c9e04c09014088149cb5008014078148784c0701406814060149a35005814050149714c04814981500305497140969380283c9d35a9c3569bb4e9b3429aa5a99a569924e98a42979569614e9592e8f0568684e9503e0181401e4891a5c 10 1023 4 15 10 1023 20 1048575
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409409406f36e06e06836806805a75a05434293e238338022b2012002002002000e9083080080080061041040021001 0x2c88b562456b09ad580d58094bc04a5201d2557c9240748d5e24101d1b4dc4f6ba26b4512d39092c8815a2609d5c0361000b00ed72b26a07b15c025ae568d62b06a804b50ab92a5004f2ac0a93013402492060052a86d9443683c9b254cd82704c868134978920741902e0292e1340b00a4b44d0072481501401dac544d40ea69950348a79a2504d026e4985c134960920701302802877134a69ae00ed60076a94c35001da452cd02944b93f13ca482e1c051256268130143d8ae1dc4d0f62887714c 12 4095 5 31 11 2047 21 2097151
def cc_27_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81886c2d80ac3582b05609c9382704e09452064048090108e1026e482901202404800c41002000200000000 0x2fc4996d45cbea2a578d70074991605cbd9225e4d12e848978144bb8225d0d42e62b877134b81a25bc512dc0897a45ebb22901297aea4b572256025295c493ada49b5114da58a2cc44d68225b6c1251200b00e922c26b36a3510252f01293ad249204a42b412080e8e80746d6715d9c0aad184b4e624b6605e920234500f84402d63250 11 2047 5 31 11 2047 21 2097151
def cc_27_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008007086e16a26815c65825425405025004c24c04634414404404404024003c21b11a01621601600a60a00a0005 0x2636681192d06c99f25ccf12a6749333824926064b8118618922de4816e240c29ac5b4d40076899a244cc8a2660110096898c144bd9ae62c4d2e869994134b811e6404a32046877134c481a5bc933186958b346b71266240a32c8b595456025af64cd6b246ac04b52c21a75b4d372246c7513dc789d6384db1a26b8a13499092e200d84a02d7e244c30a2615170078a95f35cc212660c4922e0b97135c01da45f4d03024b98005c 12 4095 5 31 11 2047 21 2097151
def cc_27_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d8315620c4188310620a5148261c25840f89f03a2740e81b13606c0d81b036058ab016028206608000800 0xdf89a70095b6a4abbe24e01d2500e91aea48535135a2096ef44945002dbb46cdd230012db36a6b1a0350dc9366e05b36e0d97435cd70ae6a4540076b9b025cd68ae6a05434a0b9341251380b6c09434e2a1ae25cd69286a4d73506a1a725c3d8ae6901734a4a1a4050daa2f675177686bc03b5d01dae64cd64076abb3352d91a8ec4d435e4bdac15ed58aeea8570f22aba615299892e8c1784c02da125c 11 2047 5 31 11 2047 21 2097151
def cc_27_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806c03601ac1c44c08a0010007c13e01f00d885852c01486a405202900f167803a09b08c845c21c48e007002451008314006000 0x3b126780d70076b003b54ef9a800ed23bc681dd25cee0ae76c0f0078be03c5e01e2d817168078ae03c5601e29813148076be03b5b02dad00ed5c076ac03b5302d2f81695c0749fe324d01d2380e9140747e03a3702caf81655c0729fe114d01ca380e5140727e03937ed0938161580709c0383e01da675c530076b9d8358eb1aa00ed40076917a340ea92a7501532c6b803b54c99a6016d200b68975340b212e584932380b91904cb19a600e91236099d136c01db400ed93a06c19534c01da273c9b2c4499ce16ce6836468132e868003a48bc92000e922f048003a48bb92000ed62ec6a004b4ce59a4728d1009681c9244e40a271c113846d004b60e01aa714953880a9a1254e12366d5192d26c804a4c9383200ed72e86a07b15c 13 8191 6 63 11 2047 21 2097151
def cc_27_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8001d0c7305c817105a87670d981660198062117c35f017815e017805e017415d0144c4f093034c01300412c7641d003ce0f0004e0004000 0x1317a0445a80d15804c52808d6a013568009599124e7fc8f9fe14d7a0514350160c00500493400e951fc36c2d0da1f13647ecd81ed1347e81b02f0147b0511f50340b80508e2447dcd71f62342ac511f50342ac4f0038540b40500385c012d4004c5e7c9169f1456013149f035a7bcd59ee24d7a0915ed1562ac539ec13e4440990f0340b00510e03400e0902b01400ed61ea3501d4d31e93487a0d11e73404c89304d14c0c40d10d0240a805003c5f01716e1d45a00f15e1b45601714c05b5f012d7a1935b854d6a1335783cd5805b53012d4805a5f82c95e0a24f00e91e0623f61c8f6052377f48d40595f7e455df814f00e51df413f2a04f5f31377ac4d5e61270161780384600e0d90c0260a405805c5a00f15804b5e016d6805b56012d4805a5e00e91803a367804f5e41357744940585600e13805c5a00f15804b5e016d6805b56012d49e023d7888d40595e00e518039367704980585600e13876034 14 16383 6 63 11 2047 22 4194303
def cc_27_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xc915442a010538203b19d80ec07602e356829874c026013005cf2c09504a0234714189044802400a2020c1000410200100002000 0x16d7c03b5d924d6e15359016d5c03b55920d4e45351012d3c05b4b016d1c04b4391097e4125d8f495da225501293e3a2478d08fc05a378cc57e3015d8b055cc315501253e2914788c4fc0593787c49c0485e012138058364740983b01601317805c5d85115404c5200ed5803b55012d359624d808914b714d7c05140485e00e118058364700983a01600f17805c5d00ed7a1c35d012d3804b4200e97803a526548f60123500e578039522d84f5ef13500e1780484e00e0d91a0260e005805c6c8491921a35c012d30038440160d005b56848d5405b4e860d359323d85c8d4b413d8584d40485e00e118058364640983701600e11214458012db212358016d400386c0161700383484917805c5d00ed7405b49016d061125d80c9561015d7c45540585e00e1700484e00e0d9180260d8059150240128d003a54838db19336880cd920d3608008d20c06c450091ff24481c0d1130245c0d120935c6449120813481c0d19123c00e1511202400e17004b50 13 8191 6 63 11 2047 22 4194303
def cc_27_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x880f99f03e0766e85c8b816e2d857bac3580b0115220422840db1b036060cb89612a2504988c718030049809 0x9011b005b6c8fcd81af25c8f85b23b06c8f09723b06c4900912302400e9700483400e91004a508e4db1933688e0d92373608d89b235034488090c71640121304101400ed363234900ed1626341888936312458ac558c71468944f9210263245722f46c016db22e3608b49b0c715c8a81b22b15c8a81b0400140fc0500395c0120d003a440129422836c2d0da227364898d822516c8900d03e01447c0d0048240f40522236c884da079364880d8133264138590420344780903c014 11 2047 4 15 11 2047 22 4194303
def cc_27_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa002800a00244f91024408e0db226c0180c600150c5401500510d4405101401491ca6029008c61d187401d0038f0b0c2c00b0004a0100001 0x12d7a2135a984d5804b52980d3803b4a00ed19e734297c95a5e24e97455a5c14e934179db0461bc0da5a24c9645306f03cbc517ef045bba915ee4453b84d7c04b5eb7cd6eda35ab50d5ec0356ae4d4c04b52ad4d3ea534ea80d2c03b4aa74d1c03b46a68d0e89342a0c95a7924e9c055a6314e93017e1f05779813dda0479880fe5b03d9600dc6e0354a40944801500ed7405b5900ed5405b5101297804a4e0168da5615d9405564f1250121180583e00ed7405b5900ed5405b51950976502550125780494e0164da4e1260121180583e00ed72513501e81707a244012d7252358940d5004b5093c9524e1549340f004b5f012d6c04b57012d4c04b4f00ed3404b4b016d2404b4700ed1404b43012d0404a5f01295c04a4f01293404a4795491405a3f0168dc0495f01255c0494f0125340494794c5140593f0164de4c127012158048460160f805c6c86118003b64928d500486c0160d21846801719003b6c0121b0058440120d005c5a01715803b5e016d3a1834d8dc8f6472358984f646135012178038460160d8048344a0098470166bc9900484c49409003b4d90cd2403b458dcd063c2566bc91a3623e88853642145118059b025c 14 16383 6 63 11 2047 22 4194303
def cc_27_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008008005b35815805805805805805615603513403403213203203203203203013003003000b3043021001000 0xa0916a804569fcd6a7e35601297804a5200e92a7d24900e91a7c24100e8da7215699853a7b1364c80f67a0359780b47202514405403a489cc9726c3599e0d4404a5e01293a7724901290a7624100e8e803a369d457a741469c84fa7105d1381565d02d1a00952f0159b89426825c9bd16a6d4569b0d6a6b35601297804a5200e92a6a24900e91a6924100e8da6715699853a651361340f6640359700b45c0254b00546f0444a8090490141e817076034 12 4095 5 31 11 2047 22 4194303
def cc_27_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc191720621b0b602b0d60ac1582724e09c138251481901202404238409b920a404809012003104008000800 0x28f35c00ed229b340a7c9729e15ca709328b45ca6d1527c35c00e9326915ca6491297344a4891296144a5411292350a4417076034a38d128d144a301129845ea5114804a5ea4c96a9025601294a8f24ea2c935ea04d7781153603579c0b68a02515405403a489fcd668835101297804a4ea1c92404a42a1890403a3a00e8da8515e9d051a6713ea101753305597c0b47302514c05681250 11 2047 5 31 11 2047 22 4194303
def cc_27_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d83b0760ec19a320e21bc549a714a294118a304227c4f81f03836c2d81b0360644444800c218030003000 0xafc97004c6caf919286364af4972bc254aec93276164ae80928e230a34902a4248a30902a3358a2cd4003b44ae0912b7144ad811004b44aa01129935ca9c0d29234cac80d28e23cab40a28d24cab00a2ad234ab04d076034a30932a834aa9cd1ab445aacd15804b5eac4d6ab0356012d4aa234ea2cd36af236ab84d87503daac0eaaa036aa40d6a60344dc09456015a70912a4044a8d17003c549f4d72a224c9a8572a1024 11 2047 5 31 11 2047 22 4194303
def cc_27_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec7d83a0f40c1580300600c0180284500947016003c2780e09c0342680d0181300600c018030060099409800 0xed72923501e8172dd034b7895ad3255b7093803a4a00e91a932424e80d62102db6c09459015b651b2d8460012db2d3358af8d42d726cb585b2d506ca48d72ca05cb1414003b5cb38972cc15cb24172c40504e409458015b38942c3050b30942c2050b28972c9250b14d72c4350b0c972c215c1e8172d345eaed176d235e00ed7403b5cac4d6403b55b44d4ad0351b3cd42cd25eb2c57ac805eb1c176c605c1e4156c10524e009457015 11 2047 5 31 11 2047 22 4194303
def cc_27_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xab027cc7b91ec06d39b405f38f623d00f403b08ec03b00cc82928a40260c98026009801b2c6c01a0460216085020b242c00b001850504005 0x30145ac0115804b5ebfcd6a27356012d4afe23d53c8d664126890159f504e2a40f803c5f01716f2645a00f15f2445601714c05b5f012d7b2235bc78d6b1c357c60d5805b53012d4805a5fc5095f1324f00e91f0f23fa948f70e237c188d40595e00e5180393698c4980585f88c15df804f00e11f0303f2a00f702037bf40d54e02716805405c5a00f15804b5e016d6805b56012d4805a5e00e91803a360165580394e5340f6fb03552809404c5e01716805c5601314805b5a00ed594d24dbe49140595600e4f80585e00e1180383652409803c5f00f17803c5b01716803c5700f15803c5301314803b5f00ed6c05b5a00ed5c03b5600ed4c05a5f01695c03a4fbe893403a4700e91403a3f00e8dc0595600e5380393e01617c0585700e13ef804d00e11c0384500e0fc0383752009c03b4cbd413003b5cbd8d62f435400ed4003b48a60d02f3254bc8552b435c00ed52b134c016d2005b44a4cd028225c9fc9326f15c9b05328134c00e9126e14cbbcdb003b6800ed92ee360accd3003b44bb49b28024cbb05b26d14cbac1b29234000e9229724000e9229624000e9229524000ed6294350012d32e9348ba0d1004b40b9c912e6144b94112e0368012d82de354b8c952e2154afc952e046cb4d1928736401293277164 14 16383 6 63 11 2047 22 4194303
def cc_27_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x85b045d3ba0740e815faa1522a050b9e33a2740e81942c6580a89502a0504a01401181c43803400600000000 0x5b56c6cd5405b4ec84d36b123dc808d40495e00e518059369b0498b403dc7c0d46201500e5131d458012db31b358016d400396c01657003934c6d17805c5d00ed7405b49016d071a25dc309540595e00e5700494e00e4da6b126c6417627055184056681240128d003a54c5cdb2b1368c30d9316360c248d31516c99c49308244c444d266124a38d131235cabc91311134c400d2af23c00e5526512400e57004b5001317b0d45ac3115804c52c2cd6b0a356c2495aaf24ec208fb0704d53c114600152341130535cc108d1ec1342a4110039442a40f05b014 11 2047 4 15 11 2047 22 4194303
def cc_27_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0752ba81d01e806e1b701b80d61ea07483a01ce0e606f8f703b805c02915480a20d10258ca6232819003261800030000000000 0x3b4dcfcd2403b45cccd0738256b3491b3223e5501373e0451b0056ce25ccf11b005b6ccecd82cd25ccdc5b33a06cce09733716c9d04927312400e9700493400e91004a50cd4db2b1368cd0d9333360cc89b3311349c84900495c3101906701400ed772e35900ed55fb3515509772d2559c4498c40568a8119fa03e3181732b46c016db32a360ca49b22b16c31017005b5f00ed774535bc78d6405b5700ed5744353d04d4404b4f016d2c05b47012d0f4025fcf497739257b0095404a4fcd891f3023f0168dc0495e012538059369c049b2f05fcb01772805730c1540484f8a411df903f0160dd5202719805404c5e0171771d45501314803b5600ed5404b4dad09370b245012578039460164da6f1262dc1370104519405403c5e01717403b5ec94d7404b4e012d0803a5e00e94ab323dc288d40395e012538039369b44980385e00e148b603dc000d4630150171b31b464c8cd7004b4c00e51005934 13 8191 6 63 11 2047 22 4194303
def cc_27_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd803600d80330ccb072c0c713103c403100c403100b832524940218e8601e0e56895804a312803e307a01e00606121848012000cf000c000 0xd7d16b5e456012d7b5d35acd0d5804b52cc455b1114eab84fb5c03d3b40d55d0255b81135a35c7fc8d35913462011003a446200f15c024d5916b55456012d7b5435a8e0d5804b52d4c4f4ed1359e84963505681c1398803e00f17c05c5bdc916803c57dc115805c53016d7c04b5edb8d6f6a35ada0d5f64356016d4c04b5201697803a4600e8d80595fcc055f1314f00e51f6113fa944f760137d6c4d67912501617e3405782813c03847d600fd8703dd5c0df5203556c094ec01701317805c5a01715804c52016d6803b5601695803a3e0165780394600e4d8eb04dd40114e901501317805c5a01715804c52016d6803b5601695803a3e3ac5374e1450161780384600e0d8e801600f17c03c5e00f16c05c5a00f15c03c5600f14c04c5200ed7c03b5b016d6803b5700ed5803b5301695803a4e00e8f80595f01655c0394fd3c5340394700e5140393f00e4dc0585f01615c0384fd341340384700e1140383f00e0dce701700ed7405b5900ed5405b5101297804a4e0168d8049460164fb4b05d5601555702500ed3405b4900ed1405b41d24935582450125580593e0121780484e0160d956026012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101297c04a5701293c04a4d01291f4a2450168fc05a37012558049460164f80485f01215c0484f01213404847d201140583f0160dd550270171b32146000ed93463540125b005934c851a005c6400edb00496c0165100493401716805c5600ed7805b4ec84d373323dd0c8d40495e00e518059360124d2781267ec0f7420351b4056cd26401253275124 14 16383 6 63 11 2047 22 4194303
def cc_27_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x91064408b1a20388022007e29f807d05f4077195624541140324cc802c18b002c00b001f34781171c5c017005c0083c1c107000c4000c000 0xb305737f46c016db37e360ce09b2cb15cdf41b004a5c68c1916602400ed777a35900ed560d3513c457779155a10495a30568ec11a0c03e6941737746c016db3763608f09b37516c68c17005b5f00ed778835bda8d6405b5700ed5787353e10d4404b4f016d2c05b47012d0c04a5e01293805a36e0c57f8015ddf055ec015501253f36147c504fc05937a0c4977b05fde0177740576881540484f8e811e0b03f0160dd650253bc05c04c5e0171776945501314803b5600ed5404b4d01297803a460168dab414dd7c516821256581375604559009403c5e01717403b5edc4d7404b4e012d0803a5e01293803a3600e57803952acc4f75e135a004940385e00e1499503dd540d5620250171b367464dbcd7004b4c00e91005a34016d5b67355016d3b6d34d01297803a460168dab113ddb04d67f12564c0f76b03558409403a44da516004b6cd9cd6005b5000e9b005a5c00e8d36745e01717403b5d016d2405b4101697803a5c01293803a36d98577341559f84976505d8e015560025a345136335cc208d2ae144d880d003a44ab84f27b124 14 16383 6 63 11 2047 22 4194303
def cc_27_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80b600d803582bd66f40bd02b8fae02b80ac0ab00ac02a829165831600150c540120c2880a0022187061c007000d3c2830a002800028000 0xed239f34000ed239c34000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e804bf9e12701213c048470160fc03837e740bf9b02772005c04c5a01315803b5e016d3b9923d7288d79813d3ec4d40485e0121580584e00e1180483e71c098f901600ed239534000ed239234000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937e584bf9412701213c048470160fc03837e4c0bf91027b9405c03c5f00f17404c5b01316803c5701315803c5500ed7c03b5e00ed7404b4f016d3804b4d01297c04a5701693c03a470128fc04a3d0128e804a370128dbab235e908d00495f01255c0594f00e51c0493f0124f40493a0124dc04936e844d79a134b9049c0485f01215c0584f00e11c0483f0120f40483a0120dc04836e5c0d79003471809cf801700ed3405b4900ed1405b4101295805a3e0125780494e0164db8e04d3d4114f401500ed3405b4900ed1405b4101295805a3ee30534f51450121780484e0160d8f3016012d7c04b5b012d5c04b53012d3c03b4d012d2c05b49012d1c03b45012d0c04b4101295804a460168f80495f01255c0494f01253404947e345140593f0164dc0485f01215c0484f01213404847e2c1140583f0160dcf20170171b36d46000ed93893540129b005a34db51a005c6400edb004a6c01691004a3401716805c5600ed7805b4edb4d3404a5e00e91805a360128d31613de184d6881258340f7850355a809404a5cb2c5928512400ed778235900ed5716351b2c55b37146c544f8f105de0415567025 14 16383 6 63 11 2047 22 4194303
def cc_27_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xba02e80ad36b40ad02b40ad025979602580893624089022408901c973bdcec03b00b0f2c00b002a08a802a00a020f643c00f0000f0000000 0x1717403b5dbbc977be25500e5580494e0165180393e00e4daec126408177bd05540005405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfbb14fee851c0493f0164dc0392f00e49fb904fee011c0483f0160dc0382f00e09dce01701717403b5d744977b6255408577b515500e1580484e0161180383e00e0d9cd0263fc05805b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfb314fec851c0493f0164dc0392f00e49fb104fec011c0483f0160dc0382f00e09eeb01700f17c03c5e01717403b5f00ed7803b5d00ed3c03b4e00ed2c03b4900ed0c04b4200ed0403a5f00e97bc425defc97003a5700e95403a5201293c05a4700e8ff7023d00e8dc03a3500e57c0395eef0577b715c00e55c0395500e5480494f01651c0393fc904f40393700e4d6ea12700e17c0385eed0177af05c00e15c0385500e1480484f01611c0383f86c0f40383700e0d5cc0273f805c04c5a01315803b5e016d3804a5e01295805a4e00e91804a3eeb44f6e8135b9c497ac03d7280d5c902500ed23a934000ed23a634000ed3c04b4b012d2803b47012d1804b4300e93c04a4701290c05a3f00e8dc05a3301253c049470164fc03937ea84bfa812701213c048470160fc03837e9c0bfa50273f405c04c5a01315803b5e016d3ba323dba08d40495e0125580594e00e5180493eb9849ba203d3ec0d4fa015 14 16383 6 63 11 2047 22 4194303
def cc_27_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x2840a10250d940250087361c08701e8d52a092e240090017345c017005c01700017 0x4c5e012d6803b5600ed1404a5e00e93803a36f44536f4145bcc497d004d758115d502501317804b5a00ed5803b45f38936f42450125780394e00e4daf2126f341350804541c05404c5e012d6803b5600ed17cb24d758917ca14d4205140485e00e138038367500990601600f17c04c5e00f17403b5b012d6803b5900ed5c03b5600ed4c03b5100ed1c03b4600ed1404a5f01295c03a4f00e93403a47f3c91403a3f00e8dc0495f01255c0394f00e53403947f305140393f00e4def112701217c0485700e13c0384d00e11fc904500e0fc0383774c09d0501700f17c04c5e00f17403c5700f15404c5301314803b5700ed5803b55012d3c04b4e012d3404a5f01695c05a4fdc893403a4701691405a3fda88f405a370168d40495f01655c0594fc98534039470165140593fc784f4059370164d6f012701217c0585701613e1d04d00e11c058450160fe1503d0160dc0583574809d0401701717403b5d00e95804a4e01691803a3e00e8daef15df18556ed125744177c505573c09405b4f016d1c04b4300e93c03a4700e90c03a3f00e8ec03a3700e8cfc314ff0851c0493f0164dc0392f00e49fc104ff0011c0483f0160dc0382f00e09d03017 14 16383 6 63 11 2047 22 4194303
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_30 (Nat.sub p 960)) (cc_27_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_27_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_27_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_27_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_27_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_27_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_27_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_27_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_27_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_27_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_27_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_27_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_27_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_27_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_27_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_27_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_27_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_27_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_27_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_27_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x3d029be804df2522f9a937cd09be4945f2926f94537c908a00b4f005a5f8a557c50abd7a5df00a7f8051fc009fe0047ebd2e77a957bd0abd795dee0a7f7051fb809fdc047ebcae76a957b52abd785dec0a7f6051fb009fd8047ebc2e002d1fac27bd603de411af4a4bfa9681d2927e9417f4cd03a504fc8234e891ef440f79026bcd92fe7da073649f9b05fce340e6c13f204d39847bcc13de401af224bf95681c8927e4417f24d039104fc8034005a1f1c1378b28bc614de2c2280293f896a9ba35bdd1a9f0a4d78506bba351dd0aff02d67810abba15ddf6366fad837d0d9ba157dd02fef2d67792abba05ddd6366ead83752d9ba05700523ea516b716bba9456dbdae6a4d6f6b69bb5935dac1aea4d6b698b1a9357d962f6ca577650bba9356d89ae6c40d35227fa9137d722d6b915b5c6b5ae03dd489aeb2d7359269a903fd481bea716b538ada9b5ad4c9eea40d40147fa8045d34a6e9c5174d09a00a37d2c2ee909174949ba4045004a7e8cd53286b794353d091ae840d7286a39425fcf9a4e7c117284bb9d46cce9b06741b3284af9ba5ccdcb665091f316d998b64cc5b06629b3312699423fca02fe5ad672d4ab9405dca636652d83294d994057004a3dfb16b256bb7ec56c8dae5fad6f1f69b8fa35c7c1adfad6b1d8b17eb57c662f632977190bb7eb56c55b662ad83152d97ea57bf527e20d731026988034bf51fdfa8df078b583c56c1dad60ed5b074ad83a3ec1c26dfa8d7046b982234bf41fdfa0defe8b57f456bf9ad5fc8f6fd06a0093fbec1adf0936f948b7c04d0049bde4d62f509979354bc92a5e4552588bf2c45bbadb65d6d82eb4d97596cbac364b115ee569172b44b95225ca512e50892c453b892a5c4552586bf7046c961addb695add0696da4eb6c12cb0d6ad58d96ac60b55365aa5b2d50d92c357b062f582d7ac16a560b51b05a859c942c14bd66250b04af592972c94a16085eb042ed82172c26b961350b092e584572c10a52c356afd2e575192ba4b95d254ae926574092586a75b244ad8a256c1125869f5345aa9a2b5640d2a66b553356a991b54c4daac46956134a981d54c0daa606b53b4aa9da354c0d25869d52044a862e542932a10492c34ba792e53c5725868f4e24ca6e2a4b0d0e994894545ea55a252a5129508945452a292d522d42910b945256a2927518d128c28946044a2926d140965868542351a1124d08906842bd4205d9612b4f516a814a13d4569e9ad4f4d5a7a4933d2419e89b4f40d65849d38b519c524ce2906712bd389469cd2e4e24fa710bb2c1569922d4dc942648ad3235a991ab4c8926644833425c990ab4c853a6426d32035960a74b00fe5c6ad2e34e9712b4b893a5c2ad2e14e9601ecb2932592992c03700493cac5764c48b2a25d930a2c9ad62516a126b549352a49a5524d0792612700427c94d521f6b70fb539191ac8c4d61f6a30fa5f909a4c845161f4bb1f46c8f9b047c5b21f4af1da5c8ec3643e91e356d91ab648d5b046a9b2350690fa3f87cafc62d263148b0f95d8b63645ad822d4d90f9578a8ae4541b21f28f1236c891b2448d82242d91203487c9fc40db2206d11036087c9380211de68b50e35d79a2b434d71e66b70b34d8591ac2c4d5e66b50a458799abc2117a104bb0815d799ab418db20c6c10606c7992bbcc93e076b90393481c1a3cc8fde646eff45a7fa2b3fcd69fe6acff2567f91f3fc535e646afd36c7e9b03f41b1e62aef314f7d5ae3ea8d1f5068f313f7989bbd9169ec8acf635a7b1ab3d8935ec2acf613e7989abced41e7690f3b4479da03cc49c0107ef213576926bc48d5da29aedb5c76da83b6d01db4b8ed95c76c1e3b449c0106eea35875ca63a8d51d44a8ea0544322fa1916dcd6d8e6b607353639a5b1cd0d88645771da438ed11c7488e394471c2221914dc44a8e2054431afb851b10c6b6dea566fc9a37a939bd24a8635a6de3636f181b74d8db96c6dc36218d5da38bcd1b5e68da9346d45a36a0d825068d2f35a971ad4a0d195e68caeb46571a76b8d3b5069d2e346549a44a0d205068c2f218d59a14b8ce4646712e3389519c498ce124431a9b3091198288cc044431a7b11169888acca134621ad310d598846cc82346209d3104d98826ac5b4a62da33104d189050c4036431a730c511838b8c1a4c60c92218d2d804b8c005c431a3afc9317d8a8863435ed222d917977688bb9445dc222d91496c4b4b9b505ccae2d89596c49cb73445b8a22dc1116c49ab6125431a12ccd4566492b3241598aeacc1790c4acae45a58d282b91595c6b4ae35657124ab89055c26aae036431272acd61596a0ab3545592a2ac1510c2bea9b6c54db021855d4f6a0a7b4853da221853d496b8a4b50525a0292971490b8861474309fa7ed593f69c9fa5a4fd2b27e9393f4849f95e4fca32184f53c4989e04c4309ba54d69396a0953564a9a7254d092a4b49a3504a92b2549392a484981504a8ab25a5012d2709514e4a8972540f90c24a8f35147924a3c9051e2bc8f14648d2e23c4f91e0ba8f02d47d2823c0550c0ac86c5a46d2821b1590d6b486b5643524a1a905154b886956434a721a4d90d06a8682d4392021c8e10d02a8604e00413a0c9610949883254418aa20c150028be0145b3fdb61fe9b0ff4c07f96c3fc3600515cf96887ca483e5221f2510f9088014533cd2c1ecd00f34a8799543cc2a004d7cf04d878260009ab9da920ed4880134f3a12e1d0940e82b87405c009a39ca550e50a80125f38db600496cde2ac70234378a71bc4d8024b46c46c362301b0db0d82d86c06c0092b989178c46bc62352311a8988d40d04b8682503112f188974c44b865b5c32da8188948c84a064150310af18a940c52a06205e0092b184570bd6c85e95c2f4aa17a510bd278012532e5a2172510b90880124f2a62d153158b546854b5a2a5ab1528e8a946c54a352b92515c918a9468561282a49b1544a0a906c0124e29da2148d70a42885213c00925942570a10b80124727ca613cd50024864e14422e2f130d10984884c04422e29116d348b68a4595a249a81249708b2ac4594e235a211a9108d0884594d22c9b0049080247641b5e20da3106568832ac4194e20ca10048e8802984004c0091b8ded687a6a03d25c1e8ae0f41706f6ac3b2341d89a0ec0d06f69c37b421bd2b0de9386f47c3793e1bc1f0048d8676a233a5d19ca48ce504672543392619c2f0045585b8b43215016e2b0b6d685b6ac2da3516ca48b65045b2542d92616c1b004538496b42c350125ab092d38496842a1501252b0a44e04949c2495a13da80925584929c2624c124a10924a44907c011360f1a88789743c2921e1410f0950784983c0bc1e0460fd2e0780f83d4a01e0260082b055168392a0154560a9ad054d582a46a151490a8a08544a82a24c1825c0a82b0541382a06c15a400ad1c0540980209c01b5a09da8006d580369c01b4208ca80069582127001a4e00cad03cd40032ac0194e06d26006508032520c25000c2b02a900154700184e00c1f00892811480022460111f0088c80429406240010a30084f8042640204a01d200081180407c0203200c120040d80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 978 bds_27 (dagTraceF m_27 s_27 8 f_27) (cur_27 0) s_27 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 352 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_11 : treeBlockF 352 384 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_12 : treeBlockF 384 416 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_13 : treeBlockF 416 448 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_14 : treeBlockF 448 480 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_15 : treeBlockF 480 512 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_16 : treeBlockF 512 544 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_17 : treeBlockF 544 576 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_18 : treeBlockF 576 608 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_19 : treeBlockF 608 640 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_20 : treeBlockF 640 672 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_21 : treeBlockF 672 704 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_22 : treeBlockF 704 736 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_23 : treeBlockF 736 768 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_24 : treeBlockF 768 800 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_25 : treeBlockF 800 832 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_26 : treeBlockF 832 864 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_27 : treeBlockF 864 896 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_28 : treeBlockF 896 928 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_29 : treeBlockF 928 960 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_30 : treeBlockF 960 978 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nj_27_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_10 (fun _ h1 h2 => treeBlockF_at nb_27_11 h1 h2)
theorem nj_27_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_11 (fun _ h1 h2 => treeBlockF_at nb_27_12 h1 h2)
theorem nj_27_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_12 (fun _ h1 h2 => treeBlockF_at nb_27_13 h1 h2)
theorem nj_27_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_13 (fun _ h1 h2 => treeBlockF_at nb_27_14 h1 h2)
theorem nj_27_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_14 (fun _ h1 h2 => treeBlockF_at nb_27_15 h1 h2)
theorem nj_27_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_15 (fun _ h1 h2 => treeBlockF_at nb_27_16 h1 h2)
theorem nj_27_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_16 (fun _ h1 h2 => treeBlockF_at nb_27_17 h1 h2)
theorem nj_27_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_17 (fun _ h1 h2 => treeBlockF_at nb_27_18 h1 h2)
theorem nj_27_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_18 (fun _ h1 h2 => treeBlockF_at nb_27_19 h1 h2)
theorem nj_27_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_19 (fun _ h1 h2 => treeBlockF_at nb_27_20 h1 h2)
theorem nj_27_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_20 (fun _ h1 h2 => treeBlockF_at nb_27_21 h1 h2)
theorem nj_27_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_21 (fun _ h1 h2 => treeBlockF_at nb_27_22 h1 h2)
theorem nj_27_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_22 (fun _ h1 h2 => treeBlockF_at nb_27_23 h1 h2)
theorem nj_27_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_23 (fun _ h1 h2 => treeBlockF_at nb_27_24 h1 h2)
theorem nj_27_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_24 (fun _ h1 h2 => treeBlockF_at nb_27_25 h1 h2)
theorem nj_27_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_25 (fun _ h1 h2 => treeBlockF_at nb_27_26 h1 h2)
theorem nj_27_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_26 (fun _ h1 h2 => treeBlockF_at nb_27_27 h1 h2)
theorem nj_27_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_27 (fun _ h1 h2 => treeBlockF_at nb_27_28 h1 h2)
theorem nj_27_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_28 (fun _ h1 h2 => treeBlockF_at nb_27_29 h1 h2)
theorem nj_27_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_29 (fun _ h1 h2 => treeBlockF_at nb_27_30 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 978 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := nj_27_30
theorem lb_27 : LowerBin m_27 s_27 g_27 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def g_28 : Nat := 0x1557577757775fff
def ep_28 : Nat := 0x42200888000042200000088800420020002000a00402020002000a0010020222022200001554544454445000
theorem epk_28 : ep_28 = edgePack fullMask g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 9, g_24), (m_25, s_25, 9, g_25), (m_26, s_26, 9, g_26), (m_27, s_27, 9, g_27), (m_22, s_22, 8, g_22), (m_23, s_23, 7, g_23)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_25
  · exact lb_26
  · exact lb_27
  · exact lb_22
  · exact lb_23
theorem sub_28 : ∀ b ∈ bds_28, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3e6fc16001 0x135be6b74d6d9acf75966b1cd6298cf319ae32cc5f98bd3175c37b86b70cee18dc2fb85d70b6e15dc2ab853709ee135c25b849708ee115c21b8419adf75ba6b6cc6f98dd31b662fcc5e98b77166629cc5298a2e1bdc36b86b70d2e19dc32b86370c2e17dc2db85770a6e13dc26b84b708ee115c21cc5f48b6515e629b85f70b6e15dc29b84f7096e11dc21803f 11 2047 5 31 11 2047 15 32767
def f_28 : Nat → Nat × Nat := unpackForestF 0xc5bc5703f 1 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 fullMask g_28 ep_28 3 bds_28 (dagTraceF fullMask rootStock 10 f_28) (cur_28 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 3 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 3 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 3 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin fullMask rootStock g_28 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def wg : List Gate := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3936921736 * 2 ^ 32 + 2827526144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3936921736 * 2 ^ 32 + 2827526144)) (12 - 1) := by
  rw [show canon fullMask (3936921736 * 2 ^ 32 + 2827526144) = g_28 by decide]
  exact lb_28

end PEqualNP.Outside.L_meta_89509

theorem PEqualNP.Outside.L_meta_89509 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921736 * 2 ^ 32 + 2827526144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921736 * 2 ^ 32 + 2827526144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_89509.table2_from_lowerBin (3936921736 * 2 ^ 32 + 2827526144) 12 PEqualNP.Outside.L_meta_89509.root_lb PEqualNP.Outside.L_meta_89509.wg 17 rfl PEqualNP.Outside.L_meta_89509.wfits PEqualNP.Outside.L_meta_89509.weval
