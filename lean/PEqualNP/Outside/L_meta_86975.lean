import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86975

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

def m_2 : Nat := 0xc000c000c000c00
def s_2 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_2 : Nat := 0x40004000c00
def ep_2 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_2 : ep_2 = edgePack 0xc000c000c000c00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xc0c00000c0c0000
def s_4 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_4 : Nat := 0x40000040c0000
def ep_4 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_4 : ep_4 = edgePack 0xc0c00000c0c0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x88888888
def s_5 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_5 : Nat := 0x80888
def ep_5 : Nat := 0x8800000000000080080000000000008080000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x88888888 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x88888888 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x4444444400000000
def s_6 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_6 : Nat := 0x4044400000000
def ep_6 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444400000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xc0c0c0c00000000
def s_7 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_7 : Nat := 0x4040c00000000
def ep_7 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xcc00cc00000000
def s_8 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_8 : Nat := 0x4004c00000000
def ep_8 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_8 : ep_8 = edgePack 0xcc00cc00000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xcccc00000000
def s_9 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_9 : Nat := 0x44c00000000
def ep_9 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_9 : ep_9 = edgePack 0xcccc00000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x4444444444444444
def s_10 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_10 : Nat := 0x4044404040444
def ep_10 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x4444444444444444 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_10 : ∀ b ∈ bds_10, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x8888888888888888
def s_11 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_11 : Nat := 0x800080888
def ep_11 : Nat := 0x8088000000008000008800000000800080080000000080008080000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x8888888888888888 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_5
theorem sub_11 : ∀ b ∈ bds_11, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 43 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 43 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xa0a0a0a0a0a0a0a
def s_12 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_12 : Nat := 0x2000a000a0a0a
def ep_12 : Nat := 0x80a000000000800000a000002000a000a0000000000000000000000020000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xa0a0a0a0a0a0a0a g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xc0c0c0c0c0c0c0c
def s_13 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_13 : Nat := 0x4040c040c0c0c
def ep_13 : Nat := 0x408080000000408000008000004000800080000000000000000000000000000000000000004040004000000
theorem epk_13 : ep_13 = edgePack 0xc0c0c0c0c0c0c0c g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_4
  · exact lb_7
theorem sub_13 : ∀ b ∈ bds_13, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_13_1 (Nat.sub p 32)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 43 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 43 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 43 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaa00aa00aa00aa
def s_14 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_14 : Nat := 0x2000a000a00aa
def ep_14 : Nat := 0x800a000000008000000a000000000000000000002000a000a000000020000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0xaa00aa00aa00aa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcc00cc00cc00cc
def s_15 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_15 : Nat := 0x4004c000c00cc
def ep_15 : Nat := 0x8008000000048000000c0000000000000000000040008000c000000000000000000000004004000000000
theorem epk_15 : ep_15 = edgePack 0xcc00cc00cc00cc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_8, s_8, 4, g_8)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_8
theorem sub_15 : ∀ b ∈ bds_15, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcc00cc00cc00cc00
def s_16 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_16 : Nat := 0x40004000c00
def ep_16 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
theorem epk_16 : ep_16 = edgePack 0xcc00cc00cc00cc00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf000f000f000f00
def s_17 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_17 : Nat := 0x100050005000f00
def ep_17 : Nat := 0x4000a000000040000000a000000000000000000000000000000000001000000000000000100050005000000
theorem epk_17 : ep_17 = edgePack 0xf000f000f000f00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccc0000cccc
def s_18 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_18 : Nat := 0x44c00000ccc
def ep_18 : Nat := 0x880000000000000000000000048000000c00000040800000c0000000000000000000000044000000000
theorem epk_18 : ep_18 = edgePack 0xcccc0000cccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_9, s_9, 4, g_9)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_9
theorem sub_18 : ∀ b ∈ bds_18, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccc0000cccc0000
def s_19 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_19 : Nat := 0x40000040c0000
def ep_19 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_19 : ep_19 = edgePack 0xcccc0000cccc0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc
def s_20 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_20 : Nat := 0x40c0ccc
def ep_20 : Nat := 0x8c000000000000800c000000000040c0c0000000000000000000000000004000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc00000000
def s_21 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_21 : Nat := 0x4044c00000000
def ep_21 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_21 : ep_21 = edgePack 0xcccccccc00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_7
  · exact lb_8
  · exact lb_9
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_21_1 (Nat.sub p 32)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_22 : Nat := 0xaaaaaaaaaaaaaaaa
def s_22 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_22 : Nat := 0x2000a000a2aaa
def ep_22 : Nat := 0x82aa00000000800002aa00002000a000a00800002000a000a080000020000000020000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaaaaaaaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_14
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 7 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccccccccccc
def s_23 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_23 : Nat := 0x4044c040c0ccc
def ep_23 : Nat := 0x408088000000448000008c000040048000800c000040408040c0c0000000000000000000004044004000000
theorem epk_23 : ep_23 = edgePack 0xcccccccccccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_13, s_13, 7, g_13), (m_21, s_21, 7, g_21), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_10, s_10, 5, g_10), (m_9, s_9, 4, g_9), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_5, s_5, 4, g_5), (m_8, s_8, 4, g_8), (m_0, s_0, 4, g_0), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_21
  · exact lb_15
  · exact lb_16
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_10
  · exact lb_9
  · exact lb_2
  · exact lb_1
  · exact lb_4
  · exact lb_3
  · exact lb_6
  · exact lb_5
  · exact lb_8
  · exact lb_0
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7b95276963d2c0a28d2f5a485c25b74c0d749a81b5006610bb456c2ad025a00b30552529c25380a40d48028044f828f40f6a15661a4214800298001 0x2645e0951480db6a016d9805b5e08cd4804b4e016d3404b4c042d2805b46016d1405b4401693405a450365a80d9660845781f1520165380594d0164f81093d00e4f00592e01e1980583e0160b80ac5b012d6c04b57012d3c0ab4e012d0c04b4203696c05a5701693c0aa430128fc04a3d0128ec04a370168d40495b012568049570225580494f02a538049430125080493f0124f80493d0124bc0392e0128f01b14c00e5100392c0124a01292400e4801b24801290004a3c04a8e003a340128c00db6a016d9805b4e070d2805b4602ad0805a5d01693806a4201a5a80d9660165741a14e01a5281094601a5080593e01a4f41293c0361980583e0160b80cb4e032d0805a3d0168d40895a0225580c94e0325080493e0361580582e0331780cc52036da805b66016d780cb52012d3803b46012d0805a4e01693405a4501a9080696a0365980c95e01a548059460165140593e01a4f41813c0164b80692d0361980583e0160b80cc5e0331480db6a016d9805b5e032d4804b4e00ed2803b4601a9a805a6601697806a5201693406a4a01691805a450169100696a0365980c95e01a5480594e0165340593e01a4f41093c0164b80692d0361980583e0160b807c520228f410a3501a5640893a01e4e41193801e4d80793102e4a80792601e1780685901e148068510321400583d0160d40b1400284c00583401e93807a4201e5380794201e1380784204c0f80a032022d641435101e93807a4201e57807959022548079510485400793e0244c80392a00e4980585d0161540784e01e10808b5800e4f00393000e4a00c8600204c00684001a1400f26c01e99008a5401c5000b9380384a0059240321800d0280160900593400e0900b350028140038240209700c9500164900382403613007b520249140723101e5780695901e54806951032540059450164f40785e01e148060490160f40382a00e0980cb490328fc0ca330164fc0793e01e4cc0c9320164bc0792b01649c0792301a0fc0683301a0bc0682b01a09c0682301a07c0781e01a07407b5b01ed4c1534901e97c07a5b01e95c07a530449141023f0308cc0795b01a564079490164fc0793e01e4cc051320164bc0792b02e4a80592701e4980792301617c0785e01e16c0685901e14c0785201a144040500161140583f0360cc0582f0360ac0582703608c0cc5b036d6c0db57032d3c0cb4301696c05a5701693c05a4e01690c0ca420168fc05a3b0168dc05a3301656c0595701653c059430164fc0593b0164dc0593301a16c0685a01a15c0985601a13c0684301a0fc0683b01a0dc068331fd16c7d35b1e0d5c7634f1a4d0c0da5b19496805a5715095805a4f14c938502430dc90805a3f0d88f82f23b0ac8e805a3709c8d81e2330748c80d95b01655c0594f06450c0593f05c4ec059370584cc030560080b80201efb4d2fe624bf2091fc223fe908cf9714bd5c51f4b13fc2c4cef812fb7c4aecb127a3848d650474c00fd1802f27009c8201f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8380ff21fe03f427e80fb09e83b6d96036ba197012e00598ab2055a2a45c48808920fe5185e291e472c6e8056209060c181608185030004080800004 0xfd1a02e283e3500b498125301c9c3b1300f098e8551e09e0493c7426812931d92239164442b8324f01c96078149c6b728d5e31a08ca5b0b4ae169342d1f8ca3b0b46e328ce28ad8895a882ae225582ca6c213f0927d004ec1c9d3d1370726ce04cc2499050561905c2b16c25ad84b570969e12d0c252d84a5a094ae2295825278aa4e0948612908251f84a3e0947a1656c2cab8594f0b286124ec249b849330924e124982c9284826686a016d302da205a44092781e1102da203944688a0c497198a6039440925016911892804a400d290165103c2210c5e6a8a436da82db305b5e646a416d382da685b4c0768c16d141da210b420b49a169146cb50d966602bc425482ca3059450b27c424f4249e0592e0f0cc160f82c1703b4d0b47a168d41ca0ae1360726a124b85c2b08b5a116ac0ed341d2683a3d0b27a124e42c9a84931170ac2f16c1dad83b570769e0ed381da1ad342174b61695c2d279c2430747e168f41d1b83a35074660e56c1cad03957112ac0e53d60a703943072840e4dc1c9b039350725e124b85c2b03b4f076862293c452183a3b0746e0e8cc2ca7859430727e0e4ec1c998592f0b24e1648c5e2d03b4d0768222968452b03a4d07474165342ca08592d0f0ac0ed2c1da38ba4b1748e0e8ec1d1b83a330b2961651c1c9f8393b07266164bc2c93859230f08c2f16c1dad88b5a076b2a8d601dab83b56076a20ed3c1da703b4907686a4d081da0a8340074b60e95c1d2783a430747e0e8f81d1e8595b0b2ae1653c2ca18393f0727c164f41c978392b072461e1581c1f05b4c0b6880e4f121a804b4c0b688169101c9e078440b48891140252610a44442b80e4b1112803a401d2c8804f0349606814 15 32767 6 63 11 2047 19 524287
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb922c48b006a47a416900a402900a10e58b76816db53214033b54e813220b842e00ac3222484121008400e4c2c30a0428005141010010000 0x3a3b074660e4fc1c9d8393707266164bc2c9184a3f09466164fc2c998492f092561249c249184b44b88c02adb01db405b64076c00e9b0253008a5407489604a02c9207824b06a012942b8ae5a460076d812d82c93604a680b4c812980452a561280b2481e0902e2f05b5e0b6b616d642da985b52c86a37cd402d2f85a5e074bb789702d2d84a590b4ae0e9542d2985a52094a374942d91fd52330b2be165782cae8593f0b266164bc2c95859270b246161782dad85b5a0b6ae22d582da68da5b1b4ae168fc1d1e85a3b09472168dc1d1a85a33094621656c2cab859370b26c164d42c978592b0b24e1648c3c2b058360b03cd0d6121a805b4c0b688169102ca20784419078cc920252003a34a48a236da82db305b5d0b6b816d3991a505b4646684169746cb50d9660b2bb4453884a5109463e2841e1982c1f0c83c0b05c1251279ae08968092980e510249e0b93817268124c02d2203944072682c15024aa0a0540d0293518260b603968072c92c58044aa0493c07268241502d1a0ca4919482168f6491d482360b46a168d218a68394a0728cf85142c9e8393a0726c164d41c9a070568e06c320b845320d95c0c0c8225621a2805b5082290125001c9a3c134824980e91188ae0492c 14 16383 6 63 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x848cea7dd4038497002d91d78eaec14c46960928123c547808b110a321403e127618e811cc1360e41ac7828f001a101c60245048009000f0c162000b 0x229a2792805a4c15490169105d200ed691d8ca3ad97f1af0eb521b4d2229a06d2f4e2520949c0e9281d2304a420947c168f4251e0ba3a1b4722e8e05d1b05a350b468128c86d1884a300b27a1a4e42c9a869311b05c3607a692805a4cf8490169125920069480b288501903c22130541d6b3e853a58a10493e0725c481506c170ed6e1d8d3ed18475ac8da6e0b4da169b01d350da69074d00e9982d3283a641d4c436987c9300da4e94484128f81d1d03a3609464165b434b4859650d2c2441506c170d81e072783b1a8763310c5d216a3a09aad93303a4e0b49a0e930552577249154902a9182d2285a4407484429041d2004a3e07474428e41d1c03a3609464988c455180594d0d2921651434a08c939192624019864170c81e072a0164d0249e0681c112b4225581c9b0492e1c0adc8da01da803b484047924940252004a3c09460164d3601a6725aac4ac128f825196f12e0d25a3415834170681e0d4792054024a00492c09241ac090249804920090211c54024a004930092581248360146b024218ba3ada875b310b5dcc4d55499a9128c62500949c0e929a924ad2480748c12909292084a400947c168f4251e7523ae8473cc8e3891b05a350b468128c8f91884a3019292325042c9ef013a0d273b84e3689b059350b2681a4c460336a0360f068320b8640f08c64072982252054a203940116d19c8e02d1a0493c11270364d0249807834118b222d6741a7e63430b4aa1693c6d2185a3f1b476168dc6d19859551129e3653844a1889421127e124f8449d8393a1126e0e4d84499849320b69b70936d12083a3d094720e8d425188594d0b282164f4462c0594c0f09822952c094059240f0498c8ff111de1237c0466164fc2c9b859330b25e164ac2c9385923 15 32767 6 63 11 2047 19 524287
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x93268ae182e081857a1e7904719e6f8867df605e5f835f4156e24f9d4e844cc746d845c4458144063e963859315c2a9b27cb211b1a1c11a209a0098007c7001f 0xf6b607b53581a481e96c094b207a4901d1f81e8f80f466ae23201caf81e5780f2b60495903ca981e548092a2ad15001ca280e4fc172660785f03c2d81e15c0f0a6a60455281fa7c0cc0f05e0d82d01c1580e09c0f04a0782305c0f80e06c0702e0b8130562d80ed6c076ae03b4f01da700ed0c1568403a5b01d2b80e93c074860495b024ad01255c172ac0494f024a182e16c170ae0a84f0542180e0fc070760383701c1980e0bc070560382701c1181207c090360481702409c5516c176b71435a01dabc2cd580769f0a34e841a1becd08174b603a5701d27be490dea2b6ec157738a7b2c50d8827ebe13d01c9da1c4e40726e271355a899ad04c56425e0392b01c93ac448d3c0ac9d03e4e8170124f00d270099340249801e0d01d6d20eb4d4d9a4842d141d68206a6902d2681a9240b48a06a41034b48225a01129c0994d044a60325280d29206948074a30265141328808942034a081a5001527c0b93a05c9b02a4c81904c0c81604ca601a5201328806940076b483b1941d6ca9935e075a90168f40d47205a3503518a345781f2a40494e01ca500e518092840493e04c9e8124f017274069390349c02e4d81326a099340249901a4c4092600f85e06c130360580d49005a44460ae0265300d29009944034a001e1301dadc0ec694ba3083ad640b4da06a6902d3281a9841d2dc0996d04cb600e5a80d2d20396801cb3026594072c80e962034b081a5811629c0f9420249f00e4e80726c049320743701e1b01f09c0d82606c0b03b1a81d8cc10c5d085a88169340d49205a450352081a8e40d4620c96a480b300e5381329a0394c054a501a5240d2900a94604ca2826510072840694101ca00124f80727403936024990320981902c06a3c024960124800d47810c5d075b503ad98216ba06a49035208168f41947406a390351c2508d80b46a09a34035188325a91e2cc0494e01ca500e518092840493e04c9e8124f019274069390349c24c4d81326a099340249901a4c4092600c8260640b0231641969e0cb430352a81a93c0d48606a3f0351d81a8dc0d46606955034a78325380d286069420349f8124f80d2760393a0349b80e4d80d266049320349781a4b80d25a0784e0341301a058156d803b68045b200ed801f4d804a6804532012980114a80692804c9201b178116b608b59045a983ed44114be03a5d0452d812964114ae03a55045298129452047e8f233034a48264fc0d2660992f0349582649c0d2460f83e04c0b026930094900ba440252000ed11188c00cb6c01db400ed90136c00786c04dad822d68136ae08b56035a6a3496d164ae09a3f01d1e8268ec0947209a3701d1a8268cc094620695b04cab81a5041325e0692b04c9381a48c1f6b60fb570352d81a95c0d47e06a3b0351b81a8cc0d2b60695a034ab8225580d29a0693f0249f01a4ec072740693701c9b01a4cc092640692f0349701a4b40d02c0ac5b025ad812d5c0969e04b430252d812968094ae08a560252782a9380948604a420251f8128f80947a0695b04cab82653c0d2860493b0349c8124dc09266049310249380e4941509c0bc5b01dad80ed5c0769e03b430352d81a95c0d49e06a4301d1f80e8dc074660395b01cad00e55c112ac0394f064a700e50c072840393701c9b00e4d40725e0692e01c9680e0580769a08a5a0452b00e9340747403939034988124b40d252049250349082f16c076b608b5a01dab80ed580769e03b4e01da1a18d08074b603a5701d2780e90c0747e03a3e01d1e81a56c132ae0994f034a180e4fc0927a0392f01c9580e4a407246069210562d812d6c096ae04b4f025a181a96c0d4ae06a4f035218128fc0947604a37024ad812568092ae08956024a782a53809286049420249f8124f80927a0492f034970124b40f09c0481603dad81ed5c1f4b60fa5703d1f81e8ec0f46e07a33034ad82655c0f27e0593d0349d81e4e80f26e0793602c9a8264bc0d256099270349181a16c0f0b40785707c2b01e1340f07e0583d03c1782a0b80d056078270341181e089348b69835b4b1aba54d3d2468606a5b04d2b82693c0d48609a3f0351d8268dc0d4660695b488ad02655d1c2ac0994f450a701a50d122840993f4409f01a4ed0e274099374289b01a4cd082648304e01013008058114d00ba48025200128f10247005a340251803ada41d69a80349085a283ad041b4d208a68045270169340b4980ea4a06d248469201b48c05a4502d220229081b48208a400551f02e8e81746c0aa32064b48165340d29205945034a08541901905c0c81e 16 65535 6 63 11 2047 21 2097151
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x813cfd15f41be41798cf301e213c407688d17168eaa4b47366e80b8916c125a037506818d0016102a0854009c30b2211141a2034005840b00140800a 0xdc5b0bb5b03b5703b4fc234305a5b05a5a05a5708a5605a4fc124e05a4305a4205a3f04a3e0595b059570594f0594e05943bf1420393b0393a0393703936059330392703926039250d856bb25006a3809a34b915c0593c03b4c03b440593c03a34bb45003a4803a4403a340594c07824b935005b400e964b714c0493c048140bc6a03c6603c5ebd452bc25eba25209a4d03a4a03a4903a4803a4603a4503a4403a3a03a360b96a0b966b815eb61520394e0994d0594c0393e0392e0392d078660384e0383e0cc5b0bb5b03b5703b4f0cb4306a5b06a5706a4f0ca4e06a4306a4206a3f03a3b03a3a03a3703a360695b0695a06957089560694f0c94e06943069420693f0493e0392f0392e0392d09a4e0aa4203a3a03a360895a089560a94e0a9420392e0b8560383e0bc6a03c6603c5e0ac5204a6a0ba660aa5e04a5203a4e04a4db324c03a3e04a3d0995e0a9520394903945069410393a03939039360493103926039250b8660384e0383e0bc6a03c6603c5e0ac5204b6a03b6603b5e04b520aa5e0aa5205a4d03a4903a4504a3d03a3a03a3603a3503a340496a0b9660a95e049520394e0494d0994c0393e0493d0392e0392d0b8660384e0383e07c5204a5908a3a07a3911a3807a3607a310795e0495907952049510a9500393d039350883d098350d82d078250b94c07b5207a5e04a5907a5204a510aa5003a4503a3d0795e07952af1490393da7045a40310581d058150ab4903a3f07a3e07a330aa320493f049330492f0792e0492d0a83f0a8330782f0382b03827078230481f0481b0481704813a9240a82300393407a4e07a420794e07942ab13ea81320784e0784203a3405814a9350a81500581408b59ac35107a5e07a5908a5207a51aa25007a3ea72320395d039550794e079420784e078420582d0582508b5803a3c05a300a9600582c0ab50a305c0383403824a32300494004950a43400aa600d93ca206c0786408854a103c03834a002c03824 15 32767 6 63 11 2047 20 1048575
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa10a7c29a1668096125418f1a3c08f023c08c0e30083260c07d19f407b09e81731d22b48010c54204f453b08d461970640121c20a0800008 0x6a4c0482c05b500393408a5a08a5604a3e03925a1056db46805c5005a4cb714c03944d945006a40069480694003934ce014d6350d525c06950d735ad4356d323e04a3d0693906931a00560483e0482ed135006a300494c0393806930cd014069300483006820cf45006a40069400684806840ce03ccd034e646ae3466e2451df45009a5dc524e05a4dbf24c06a4905a45ba24206a4106a400aa3e0aa320e96a0e9660995dde14edd14ddc14c0394a069490394803946da14503944b614206941069400493ed813dd213c0393a03936d013503934049329f0660a84e0a83ecc01607814c835c06a38c6150ca1280592403b44c835006b4004a4803a44078440394403924c645006a4c039480394403934078140bc6a03c6603c5ec945209a6a0ba66c725e09a5203a4e09a4d06a4c03a3e0995ec51520394a0394903948039460394503944099410393a039360392603925078660384e0383e04b4c05a3c04a3812a3404a30c31280592408b5a08b5605b4d03a3d04a3903a3504a310594d0393d0d85605a4104a3e0594d0393a0393605926c01250d856 14 16383 6 63 11 2047 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x87010c0a0a3bb19730cd05990431c1608ca27d44026494c02911d1a2234045068124c8e97c52f02571cac08ce3159026144c006cb099013002600013 0xd250fe1240351c3fc8d1fa2c8b915c054a60164f00f0280ab5b01dab80ed360e4b608a5a8312b8229580749af815b768abb7c5041527e0393b01c9b82a4ce0a25e0592d8189581a4a60224e059257e09181a4855c0ac0a83e6192601a900252980394801ca201a500178d403c6601dae8129a8174cc03a5d01d2701293425498c214d01ca480e5141928203939024988124b5f4252099250249082e1980709c0383e045b401a8e00b468f715c06c9e01a4e01b2680693001d22022da1ee6a003b4c065a400ed101b6800ed6905e348231a0178bcf845204d328169340d49205a4503520826595ec2bc0e95205ca70365341b2980394a034a480e5200728c0b94501ca202e5080d282069400249f00e4e80726c0493205c2702e0f9e06a003b4c7a1a400ed11dc68004a4801d222b01900f088ab054791273b89080947c0995901c94aa81501707c03b4401d22016491520a806a545402a012091e08c0ef26c02d34016991dc4c008a54034940164914e0a809d6e04e34bcd184136dc03b6d01db6016da8136d205b6802db300ed94076c809b6205db0bc4d801769ced34201d368129a4074ca04a6104cac8164f40d2720593503498a981501707c0b82e04632016930114900ba4402d2000ed11d48c00cb6c01db400ed900b6c00596c034b0016930138d40ec6604e2ebacda9d26cc05b4e01da680ed3013694e8349065a4026d180768a03b4402da1026d040b68003a4d0252480e914094820995104c9f0164f40b2780693902c9aaf04c80d2620c93004c9702a4894a0cc0a83e054170225a1ae298039440449e01a4e0172680693003c0a02255007288d613c01c9a01e051ca8c005a6c035303905b0072d003964034b0022551a82780393403c0a318971764a00395801caa00e510072680a85c03c0a02a9381548405a3d7091d3808d80b46ad914d01ca500e519a228a0394402c9e80e4e80726c0593501c9a2901581509ccf016 15 32767 6 63 11 2047 21 2097151
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd83598a7ae4c8b8bb6f589ab03540670eaf7d2ec234a46808d01141a1843d967320d6412e018362d0c30a85430a0210101e08285050002200400002 0x24a602adaa406cc09a5d025270129080b47a06a3902d1a81a8c41d2d40e96604cae8125381529a0494c01ca500e51a3e28a10944024a10124f81527a0493c0549d01a4e40d2700a9368f09a8424d009264069310249802a1181506c0cc5b025ad842d5c1569e04b430352d81a95c0d49e06a430251f8128f80d46e04a330251901a56c0d2b406957044ab01a53c1929c06943034a101a4dc0726c0492f024970124b41909c08a5a0452b0169340947c03a3a01d1b0128c80b29a0493e024990124b41b8b605b5b045ad016d5c0b6ac05b4f02da7016d0e3668404a5b06d2b82a93c0948605a3f01d1e81656c0b2ae0594f02ca18124fc0927c0493d024978124b80b256049230249101ed6c0f6ae04a5b0552b81e8fc0747a04a3b03d1d01e8dc0f46c03a35024ad81e5680f2ae0f95603ca681e4fc0727a0f85b07c2b81e0fc0f0760783703c198120bc150560a8270241181207c0f0360c81903c0b81204c0f0232e45b025ad842d5c1569e04b430252dcb49681f4af2c25605527cac938094872a242938adc8c55e4229f1d1430249f8424ec2126e04933024978d84b4212571c12908493c6849409246841218c8272740d93a04c08c6806d2601a9022e2980394801ca201a500176d208b68045a700ed34076980eb4a05da4846d201768c03b4501da2022d081768208b400553480e9340949203a450252083a5a41329b1614904ca283a5041b27a0b93905c9a8324c5600c80a83e05417023164076aa03b4f05da180e9541149e0ba4e04521822908112b2eb14f730a182e4fc072760393705c998224bc0b25a0892b0349482249c0b24a089230349080ed340749a03a4101d1eba8535ca2820593d0349c8164d40d26208c5801d2601e130112a8d613c01c9a01e0500747e03a3701d19c484fe22277101378789980e4bc072560392701c9181692c0b4860394f01ca580e51c072860392f01c9180e8fc074660693f0349980e4bc072560392701c9180f178076bc03b5b01dac80ed4c076a513351871a800e97c074bc03a5d01d1f80e8cc072be0395e02caec34570072b60395901cab80e554072a603952034a8c30541d227ee313301c9780e4ac0724e0392301c2f00ed6c076b403b57045ab00ed34074b603a5701d1b80e8d80746a0b95b05cab80e4fc0727a0393b0349c80e4dc0b26a0393301c9880e4bc072560392701c9181e1580706c0382e6512601a900072880bc6a01e3300f174078b803b5d05d3502e998074bae2151648a680e5240728abd14104c96c244a41324ab612103c3300e138150980383e045b202e9715e0c808a586412e01a8f20827005934800923849420847806a3001ca80164d2046d003b5001da401a8f1c02a00592c7f89001e0f1fc2a90012c 15 32767 6 63 11 2047 21 2097151
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4d1774aca95940af8d5f02b235601a90d5202a20d3c2a31326820efc085723cc7755ec265640327c10f02169e291051049630b1f14080a780638003 0x14746aa323300ed340969203b45025a08169340d49205a45035208268f4154740aa3604d1ad088d0152d40e966054aecfc5700f29c0a94d03ca602a5280929204948094a302a5142528807942024a08125001327c0993d0649702a4b6640cc0483e034170120780f03804c5e03da10229780f4ba12a5c03d2a81e9480f29c0494903ca1012504152800392d01c92826174110aa0782d06c1281b1780f68408a5e03d2e84a9700f4aa07a52084ae8225540f25a0b92503c2701a1240f08406841064200160b40b04b3b16c03cb20225500f278129340643002a982720d8078640442a01e0f0250693502003d344dc980114a803a3c01d1a4d00426a2a004950034280129800d2c13412402434012180110a93304c03c1e04a0d00f6a407a4503caf81e56c0f2b20795703ca982a5467a28a0792f03c9681e4ac0f24e0b92503c9181e17c0f0b60785903c2b81e14c190a33c04503c1781e0b40f0560782706c1281e08e7403f3801b9b00bcc804c0f6b76435a07dabd8cd5ac44b76125703d1fc288f425477602390951bd7c8d40f4672a231ae8add6855c0f27e5313d0949dd584e42526f5513503c99a244c6a225f4d12ba4893cf848e620ad1902e4180f0124f00d270109340249801e050096d203b4d025a480ed140968204a69045340229381549a08a4c05525012924094900ea46055228429101148404a410252003a5a41329b2f14904ca283a5041525a0c92906c9282a4841506c0a8260462c812d540969e04b430252a81293c1549c04a43025210128fc0947c04a3d054a782a50c0927e0493b0249b8124cc0925e0492d0249581a4a40924e05925024918124840f09c0483602413013178116b608b59045a983ed44094920aa3f0251982257c0b2ba0895b034ac82255c0b2aa08953034a8c884fe402660492f05c9582e49c092460f83e05c1302ad6c116b40ab57045ab012d34094b60aa5702520ca456e482ae0a93f02c9e82a4ec0d2720a93702c9a82a4cc0d2620492f0549582a49c0924604b5b025ab81296c094b404a570452b0129340947e04a3e0251e83e56c1f2ae0493f0249d8124dc092660492f024968124ac0d2520492702c9281248c092420482606ca601a520152880694006d260129201948804a40076b4ca4d781f6a409a6502d1e81a8e40b46a06a3104cb2ca05781d2a40494e01ca500e518092840493e06c9e8124f01d274069390349c03e4d81b26a0d9340249901a4c4092600f85e05c2302e0d80969003b449292e0429300949010a440252001e1300968925460055b6016da00b6c810b6003c360275b8138d32646101db6812da4076ca04b6104d3703e9b4214d805a6a025348129a00b4cc09a6502d32026988094c204a609212703e908132b20592d034948164940d2420986e03c3603e1381706c0b826065b6016da0116c805b6004e3503b198138ba03b4d025a480ed14096820aa6a911330169381349a05a4c04d250129240949009a46055228329100b48404a41025200265440927c0493202c9681a4a40b24a069210541b02a0981f2d806968044b201a580112a80493c05c9a0125300d27006930 15 32767 6 63 11 2047 21 2097151
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa28b277a4e0480780befc15f803d476f2ec5658a02f485c0a939526022c8430a6194c0096c52a8c2f985e0094a0f0e1e00381070006200b04160000b 0x116c80493c0349c0364d0092600bb4daf1a482ed141f68209a6502d2681a9240b48a06a4104cb281e5381929a0794c064a501a5240d2900f946064a28365100f28406941034a002a4f819274109360549903e0f80d05c0681e03c0e042db0096c15c26c02534016990094c00786c04eb7026db81f6da12b6c02db501eda40b6d005b6604db2816d90136c407b6103db00429b4134d209a650553082e8f6b64720ba3507d188265640b27a0693902c9a81a4c4130dc0786c9e02a03e0b81303c089640249e01a4e0172680493004d3601a982b02d80396801cb201a5800f0d95935bab9ab81a96c0d4ae06a3f0351d81a8dc0d4660695b034ad01a55c112ac0693f0249f01a4ec072740693701c9b01a4cc092640692f0349701a4b40b8b608c5a02e2b8171581b4b60da5702d2780e9340b49604a4902d2380e9140b48604a4102cad81655c0b29e0594e02ca68164bc0b2560592702c918361580b03c08a6403d26012922a848804a40034a40165100f0480fa6c02534022990094c007824a9a355491980769a04b4901da2812d04134d40ea6603d270269340f49809a4a025248129202548c09a450952201e9080948204a400551f0268f40b29a0694902ca281a504152740993904c9b0264c41324c099259d0330120f81304c0782404c0f012d20076880896403ca600e522a02880394003c0a03e5b0072d00896401cb001e0529e8d54e46601da6812d240768a04b4102d2681a9240b48a06a410551f0268f41346a0aa32064b503a5980f29c0c94d03ca60325280729203948094a3032514252880794201ca080e5001326c099350549702a4b6700cc0a83e034170320580f0294513001da6530d200768807b40a209000edb0116d003b6407db0022d62862414b46aa523303ada8136cc07b4e01da680ed302569409b49095a4026d180768a03b4403da1026d040f68003a4d0252480e9140948209a3e0651e8165340d29205945034a08264f81327a0992e04c9482a48813243421209b0330260f80f0780a82e04c0f012d200768806a4802d225108d2822b80794c024a4520510092814323407cb60125a0112c804960044aa5005328a47003a34a21ad50cd580747a09a3901d1a8268c41529a0a93d0249c82a4d4092620992e05496cd01581305c0481e025a250516a808ac04b4d025248129040d292069419982b02a0d80905c0681e 15 32767 6 63 11 2047 21 2097151
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x99813302601ca47948129024e149c092851f1a3a147408e811d02206c3438507070e0e03f0b7e00fa09f013c865dee998904b9b5527bc307c32b8019 0x17e35000e9717d2505fd18003b6c012d8005a6c00e9817c2345e85b17a16c5e45317724001250004b5001a94176234012560049505a005004a5001a541414685d11600ab6c01eda007b645ccd8008b585c89b004a605c45b0069604cc1300783c0225500794401e05008954354510078140225505714401e0516f4605b8db004b605b49b006a605b05b00496801e59004960022550078145a89400485001290006940012d8006a605a48d0048680121816805451d1a5b64616d5165b436e00edb5b136c012da403b656c0d8804b61012d8010b556bcd39ab3426a09b805a6d68c9b006a69016995a026201a98406a600269559e24e66490809a3d02e8e80ba360268d58a2346245b98616d6005b00796a0125a40496801e5997b16501e59178162012584049605d4554089545c05396b1420264f80993d02e4b80b92d4c81380b8360360996701601e05007b5b590d668b3539c0d466f3499a497e6725d01e96d2d25901e95d0b25598894e612519749165823f8e88ce2f15f8a45740795b2445640795715055621153880546151458344fde71337584bdc412b6e049d661234c40f89e02600c05807b5501ed3407a3f00e8f407a3b0128e407a3700e8d407a330128c40793f0164f40793b01a4e4079370164d40793301a4c55312f53c4ad4b12751c48c0783601f17808a5f00e97408a5b01296408a5700e95408a530129440895f0165740895b01a564089570165540895301a5455212f5384ad4a12751848c0ab6500ed3404b4900ed1404b4102a99407a4e02a93407a4c02a92804a490129200fa4602a9140ba4401e90804a410129000d94d5645240d94503e5040992d0324a40992502a4840483e0120b80782c03e0780ad6e03adb80fb6d04adb003b6a01eda403b6800ed980eb6500ed900eb6201ed8407b6002a96403a3d0128e403a350128c40996d0325a4099650325840d93d55c4e40d93503e4c40e86e01e1b13d05402a0b80f81e012d6c04b5701296c04a5a01295c08a560128fc04a3e0128f55e15b56c55c0493f0124ec049370124cc0492f0124b40492b01a4a4049270164940492301248403c5b02316803c5700f15803a5b00e95c03a4f00e93803a4d02e56c0b95700e53c0594d00e52c0394900e51c0394500e50c0694100e4bc0392b00e49c0392302e1580382e 15 32767 6 63 11 2047 22 4194303
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xa27a20a019e19c18c88a18057e17c17c07c06c86c06c06c06a16436406023182e12e02a21e61e01e01e01e01e002e001 0x65b6016d833e4d804a6004d1e6085b0092c19d14401d2600e933388c19b36c025b06689b00d4c00ba34c08b60125831e2419124001d1e6388c00927198134ca12800e973286939323ec71195dc5171025b7d1259a81f5a805b1e24991350c812e638943184b988250a21ace5cd472c69209a5e01d2e80e970134b203a55ca929026947244a003a4504d1f6348cb0e2ba04959be0aa812546ec28a0992ec5896cd00f80704d690160263600e9331048003b5c025a8016970074a18723403caa614d26e668203a4d0252480e914094838423ec1919016534072920594501ca0e084fb022657e234 12 4095 5 31 11 2047 21 2097151
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf06e95b612d41b20ea887fade466d319095c216c15a052cf4224ec73b00e813904c483004b0424208c12204841200444f0d102830124001 0xc98906fd164076abbe24edd1210128f80747403a36025190165541327c0993905c990264c7242600492d034948124940d2433704e01c1b016058114a803a44c889801e0932024003a34c7098012493788c1bb26c03d3401e993744c008a54c689801e092968d3c2461e0a2c826db8076da03b6c03db5026da40f6d007b6601db280ed93806c409b61de9b000ed54116a809b4edc9a100e9b4094d203a650253080e9541347c0ba3d02cb681a5a40b2ca0696102caa8264f81327a0992e04c9482e488132438a1209b02700e0d80f0680382602c0b01ed035c48004a30ce8a000e4c330249ad35001da6012d03384a005a4c0352065c8d2de2a17314c024a46dc5100928004b60035306588d0092d004960ba0ae0225302328807814026366a89b3444c009a4c03cb401e590112a80781402d1a00e9336669203b4101d2700e9340749805a4501d2167c8fb3646403946d90a2dc84fadc2640392e01c9680edb3524d9a126004d1a0125a00f2c80895403c9a01e050156d803b60d313601a980134798416c024b06b85100b499ad460d61b6012d834a4d806a6004d1a60c5b0092c003b4001d260225500b24807814036366a89b3524c009a4c03cb401e590112a80781401d1a00e9000b49803a4cd39a4816d040b49c03a4d01d2600e9140b485a623ed291901651b4828b7113eb68990164b80b25a03a4c044aa00e4900f02809a3403c9a01e493446d9a136002d3602e8d00d2d007964044aa01e4900f02803a40 14 16383 6 63 11 2047 21 2097151
def cc_23_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4076c9d61728cca03280ca0314595c250188320867d15c4c7101c406c15ac16b01ac06b0165258055c14e250cb13c04c009280c60108001 0x4a38efa3002adb00f6d007b64ef1b0022d600b2d80c96003c1e01e9a00f4c808a5402cb601e090198b20ca4e04d2101a8f80d47a0c94e034a100e4e80726c099260349283213bb48c1d926c025307605b00d2c153469f2a30f91164076da04b6901db2812d84216abe326e04d36f809b00f4d404a690253401e998134ca07a6404d31012984094c009a550452a77493813485c523e04d1e8265b80b2da0596c034b4816597b82c406961ed8b00165541329dd714205c9d0264e41326c0993104c930264967409c0b83604c1301e0900b02c03a3ce81a800ed300968006a4802d22022593902b9c714c01ca47545100728007814055b07305b00f2c80894c08ca201e050076d80796803cb20225500f0280ac59055a7012d080947a05a35054a702a5080926c0b935024970124b41509dd0460e79b6012d83942d80396001e36730d6796693c734101d2a80e9340949203a450252082e8fb944640594d024a4816514092820b92e05c914e40f80704c03b440249c721180196d807b6803db271cd80116b003a6c0553001e0f0076d804b6002d3601a980134697a16c024b401e590092c00895403c0a53d1a7a88c3d345905db700edb4076d804b6901db2f48d88096c3d136001daa82ed3b9c68405a6d035348169940d4c209a5505d1f0268f41346a0ba32e68b702e5b7922d80796a01cb480e5a00f2cc0b96503cb202e588072c20396005caa8225538c29c0b94204c9b0264d78a25c0b92d9c02700e0d81b04c0b81603c0a6f0d4007699c334801da26e8d000949003a44034a40165132e24007b68df9b000ed30076899612003c1a00e9b32a26194130 14 16383 6 63 11 2047 21 2097151
def cc_23_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x89060c682060028001f827525d407015c007001b436c059c56701981650594058355c1570158151149ea260468c14184c113004c00148001 0x1e511fe4600169b00696801e5900895401e05006c6c017140079547e8d4004a407e495403a4d01292403a45012904059457604b99a12228809805c607dcdb00ab600169b1f516c7d45b1f413c02e4d1ea0147c914006a5001a560069507a405004a40012921f0460012da0d43647bcd51ee26c0129a007a6401298008a547b45b0069602800d0078247a8151ea3407ad18006a6001a1a0068607a41520c4628211820636d02ada4e336502ad86033558049b805a6d7fc9b006a69016995fd26201a98406a6002695409a4d75c8f9992327f05b9fb16d7e05b00796a01a5a40696801e599f616501e591f316201a584069607c455408954026535ec13e02e4e80b9365ac4c89f036036099e801601e0500393c012d2003b44022991df25c77893004a4879891004a407685400594c01a500078247889b007a6402293011a44032580078240131b1e2359784d25de34100e93404a4900e91404a410165540394d01a5240394501a5040993e7644c8099290264853b03e01605804b44 14 16383 6 63 11 2047 22 4194303
def cc_23_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xda43545d113440d1033c2ce0710ab0522a689060097b15ec07b01c4a6c151283d1cf403d00f012b44a811f2c6c41b0044a0e0c2060800008 0x2314808b5e022d4805b4d87090403a3d00e8d40895e01a5640895201a5440c9500165361f03e2b00980581600eda003b6000e9b00c95001e0f21a25c00e9100c9500164921a35001a5000694087118010b6c86c9b005a6486497007a540325421812801649007824016d2c08b49022d0c0cb4102293c05a4b01691c08a430328fc0ca3301a53c0894e01a5340693f01a4cc0692f01a4ac0692701a48c0c83e01f17c06c5e016d6c08b59022d4e1e35101ed2c08b4302297c10a5d01696c05a5702295408a5302293c07a4b01e91c08a438748fe1723301653c0894e01e52c0694902250c0894201a506161400164fc099330164bc0992b01649c099230221793c03e298098058160171b003b5c016d600cb5400ed421123800e8d0069580165519f12000eda005b6002a9400596c01e0f21136c012d821026c0129a007a6401298008a540165b00c96001e09007b6801ed9008b580165b00783c850db809b6d032db007b6a016da405b6801ed9809b6501ed9009b62016d8405b60016d6408b58026d361326d02a9a4e926502a986122550268f60f23902e8d409a310265b80596d0165b0069690165960e16201a5840c960016554099410264b99e1220160f80783c294098058168089b1fe26001e5a0079640225500794401e0520a2400169360b24a82491805a457688f99c2327c8554089540165340794a01e51805945016511f013e5bc4c9eb01601e05003a4c01a96005a5466c8c00896400e5700695881c5500395000e4e16e13001e0500ab507e85700394400e4d20546002ad4009a6c8105b0039647e4570079547bc4f00393401e050089540164d00781401b1b20236001e5a00796402255007814016d0804a49012904059468005140593d7b44b96d122 14 16383 6 63 11 2047 22 4194303
def cc_23_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x938327024c0c8457bd4f701e42bc027608ec01c64b8c06c16d801a042b245192a301344a6414716736cd4497cb291a52009c21380231022900308001 0x8f45523d3408f918004b600125a0049608f05525746294d1825136e00edb64f36c012da403b65934d8804b61012d8010b5502ed364c26e92c9b64a26c01e9a804a690129a007a6692099407a6491498804a61012982432550229500ba4d8a85b40c9691545940c96185c555ce1396ac4c40992d8fc4a4099255ac4840b8368ec0980782403005a3745801ad62021408e44e005934023150078448dd18006b60022d500783401317003c585e915003c508c496003a548d4520059446a848008b64012d600bb5400e97004a5802e95004a506a44c233128016490078348c4db004b605e89b004a6800e99004a600229500782401f1b809c6d01b1b007b698e0d8408b598d8d2409b418d09b407a6901e9963226102295409a4d8c09240ba450269040796a01e5a40796801e59805965016590099610165540895401e518079450264fa011320264b9a812201e0f80782601605807814016d3403a3d0128e403a350128c40594d0164f40592e69c48805b5c00ed600ab5400ed4004a5800e9522d1380164d1a612001657004b5800ed5008a6401697004a588ac95004a506944c00592c5b448007824016d2e2e349016d0c05b4101693c03a4d01692c04a4901691c03a4501690c04a418b08fe2a23301651c059460165140593f0164f8059337fc4c80592f0164b80592b01649c0592368c48808d68022991fe25001a92009a448945700594c01e1700782402299006a58026951a223000e570049580265500395088c4f00393401e09008c64022991a124001a8e009a340125300b9440124f0039380264d00493001e1100782489518005b60022d600783c88cdb004b600269b004a6800e99004a600229500782401f1a6284610231662736d01eda407b65898d8408b550269b407a6a01a9a406a6801e99807a6501e99008a550229520e24e7f4909dc23e6808c80796e0265b40596c890539f31428884f80b93a02e4d97813201e4b80792d01e1380783601e098078240331640cb4f032d0c06a5585895006a4f03293806a4301a90806a3f76c8f806a3b01a8dc06a3301a8c80694f0325380694301a5080693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d0321380682601009009a4c 15 32767 6 63 11 2047 22 4194303
def cc_23_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb75246690062c58b0204a59a1487520148051050113d0cdc63700bc82e04a0627049421c2470017145c0170050313043850e003800d0400d 0x3b4b022d2408b4302ad0404a4f02293804a4d0128fc04a3302253c0394b00e51c0894302a4fc0a9330124bc0492b01249c0492302a0f807c5f01317803b5b022d6408b5397cd4407b4b022d0c03a4f02293807a4b01292408a4302290804a4197890003a3f0428cc0895f0265740395b00e55c0895502254c0894f01e52c0794702250e1213f80c4cc1092f00e4ac0392704248c0885e4f40f80382604405803c6c01eda007b64022d6003a6c01e0f003b6c02ad822d26c01a9825a16c01a5a00796401a5800895401e0525c36e02adb40ab6c01eda803b6900eda007b6602ad9407b6402ed8803b6100ed8003b59022d600bb4d02e9b803a6d00e9b004a6900e9965b2620129840aa6000e9540ba418b05b40c96916c5940c9618745540993d9644e40993502e4c40b9296bc4840383e01e0f00382604005a5236c938d8007a6801e99008a5401e9100782495450003b4d958d2a5434600ed164425502295003a4d01e92807a4600e91403a447404e5ad1319084a56f1218f80980782402295003a3401e09004c6c948d8007a6801e99008a5401e09003b4200e91a5024500e8f40694900e506411295b848407a4493918003b6c0129a007a64022950078240131b003c5001e95003a458645540594d01a5240594501a505cf1296b04840f01600f18003b6c91c9b24916c0325824726c9184a0099248f409244450012d4004a580129423c02401252242460904db004b6001a9a0562648609524016c01a5a00796401a5800895403409007814 14 16383 6 63 11 2047 22 4194303
def cc_23_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x900d1c12360c5858b01130e144c2418481060e0c041418184fd19ccbb1a06300c1157e12ec459908f910c49adb31126200bc21588194811842008010 0x12d228234499497003a4ca044a27f1248dcd7006b4c9f0520059449d84d20b2509f093006a4001e540059448285000593c9dc4c008c6801f14006b4c9e8932792408245400593c9d44c00784c63c492772309d84f27312463c480069389cc4d006a489d49122515c0165327413c9c84d007b4d94c9068a23f00e8f68823b0128e68523700e8d67e2330128c6081419f44fc0593d9ec4ec069399e04dc059359c44cc069317944bdd412b70849db612302314808a5f01e96c08a5901e95c08a5302a94408a3f0228f408a3b0228dc10a350228cc0895f01e56c0895901e55c089530325440893f0224f40893b0224dc099350224cde412f74c4adc11276d448c088362c0098150169b116004b589489026e23800e8d008c5401e1126c460012d8008b5401e0d23526c01a9817a16c01a5a0059640125800895401e05007c6e02f1b404c6c01eda66d361022d666b34902ed0407a6a01e9a407a6801e99803a6500e9900ba6100e95408a5401e91807a4502e8fa512328d05b40796901e596271610225540994d9a85240994502e5040b9296d04840783e00e0980782401e05803b4d00e93403a3d0164f4069390164d40693100e4a5b312100ed2e6834900ed0c03b4100e91c03a4600e91403a3f00e8f803a3393c8c80394f00e5340394b01a524039470165140394300e5061313f8184cc0392f00e4ac0392900e49c039236c448408d68022d924e350012d200bb4499497003a4c01e1700783499518003b60022d600783c8cc9b006a6002e5b006968016590039600225500781401f1a6664610231640bb6d01eda804b69012da007b6601ed9407b64022d5408b5496cd3a4d34201e9b80ba6d00e9b26424e91490807a3e01e8f63216d01e5a407965898584089557484e5b01310264b6631290264957812101e1380783601e0d00781602b16404b55978d5004b4f02ad3804b43012d0804a4f02a93804a4301290804a3f0128f804a3d02a53c0a9430124fc0493b7444e4049370124cc049310124bc0492d0124ac0692901249c0592501248c0492102a138048362b40d00ea4c02314808b5e022d4803b4d02297804a5902294804a5102a94003a4d8145040593d0164d66003e00e09814016 15 32767 6 63 11 2047 22 4194303
def cc_23_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6bb9e3f1e7dba1a2552289f1539146144b5356a02cc2580693751641bdc215a3d14702875b0c88180426284c0080607240e00181018603000408002 0xa7d1680ab5b022d680ab57022d5804b4d01296c0aa5701290404a330128c40695b03255c0694101a4cc039310124bc0692b02a49d700574fc1340a83f01e0f40a83701e0d40482f02a09c0681f03205c04a4b01291c04a4301a52c0694701a50c0492f0124ac0492702213c088470120bc0482701a07c0681701292c04a4701a52c069470124bc0492b01249c0784b01e11c0482f01209c0482301a07c0681701a04c04b5b012d5c06a5b01a95c04a3f0128ec04a370125740495b0125680495702255804955a745500494d0124fc0493e0124f40492f01a4b80492d5ac15c0483f0120dc0682f01a09c0481f0120740481a01205c0481601e0569c01402b16c04b5b00ed5c03b4f012d0c04a5b01296804a5702295804a4f02a93804a4301290804a3f0128f804a3d01656c0595701653c0594e01650c0a94200e4ec0393a0164e40393700e4d8049330124c40392700e4980392502615c0984f0120fc038370120bc0482d01209c0782501607c0581702b16c04b5b012d5c04b4f02ad3804b43012d0805a5b01695c05a4f01693805a4301a90804a370128d805a35a5c8d00495b01255c0494f01250c049370124d80492f0164b80492d02615c0984f0120fc048370160bc0582701207c0481702f16c03b5b00ed5c03b4f00ed3803b43032d0806a5b01695c05a4f01a90c03a3f00e8f805a3d00e8dc03a3500e8cc03a3200e56c0395a00e55c0895600e53c0c94e00e50c0394200e4dc0393600e4d40392f0124b80392d02e15c0c84f00e0fc0383701a0bc0582700e07c0381d00e05c0781502ad2c03a4b00e91c03a3f00e8f803a3302a8c80494b01251c0493f0124cc0392f00e4b80492d02611c0983f00e0bc0382701207c0481702b16c03b5b00ed5c03b4f00ed3803b43012d0803a5b00e95c03a4f02a93803a4300e90803a3700e8d803a35a5c8d00495b01255c0494f01250c0393f00e4f80493d00e49c0392602e15c0a84f00e0fc0383700e0bc0382701207c04817026d380ab42a509697c25602a9380aa420268f80993e0124f5690560260f80482e01207a943440229900895801e1b16805402b17804c5202ad7806b52012d3404b4a012d1806b45a54d129326a5ec9980aa5e02a94804a4e00e8f80496aa485980a95e0125480494e0125340693e0124f5670660121380683e0120b80481e0120700895a0225580794d0124f80692e01e1580483e01a0b80fc5b012d6c0fb5702ad3c04b4301a96c09a5702693c06a430128fc06a3b0268dc0795b0225680795701e5580794f01e53807943a405080493f0124f80692f00e4b8078560120f80682e01207ac945b012d6ec835702ad3ec734e012d0ec534201a96ec425703293ec324e01a90ec12420128fe9923d01a8ee9623aafc8debd236aec8d6a823401256ea715aa8c55ea115602a53e9e14e01250e9b1420124fe9a13ea644f40692fa604ba9612d59815d3e04f0120fcb103701a0bc1602701207c8401da4405e8f0159b8db004b6000e99008a5401e0923926c01a980059640225500781401f1a807c6802316007b4d9b49b407a6901e996662610229565724102e8f68d23902e8d6452318e05b40796901e596281610225560c1410264f68c1390264d5f313101e1300782601e05a6c35c012d328924800e91284234958d428934c012d0007a5000e9125524000e8f2832300231a007c50012d325425000e8f282230a1c5328614001e1318f124a108f283130a004918f1200128e280234 15 32767 6 63 11 2047 22 4194303
def cc_23_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0ab3a9e4aabfa77f00ee41c26b48f6882d101a00b400619ab1496202c404fa49f013e027c04f808b50eea16dc271a4e009810bdd13900b70160000b 0x2ad2c0ba4b02e91c0aa3f02a8cc0394b00e51c0393f00e4cc0392f00e4ac0492a00e49c0392600e48c0b84702a0fc1082f04209c0381f00e05c0ac5b00ed6c03b5700ed3c03b4e00ed0c0ab4200e96c04a5a00e95c03a5600e93c03a4e00e90c04a4200e8fc03a3e00e8f40495b01255c0494f01250c0393f00e4f80493daf84f00392f00e4b80492d02e15c0a84f00e0fc0383700e0bc0482d00e09c0382501207c04817032d2c0da4b03691c0ca3f0328cc0594b01651c0593f0164cc0492f0124ac0492a00e49c0392600e48c098470260fc0982f02609c0581f01605c0cc5b016d6c03b5700ed3c05b4e016d0c0cb4201696c06a5a01695c05a5601693c05a4e01690c06a420128fc04a3e0128f40495b01a55c0694f01250c0593f0164f80693daf04f00392f00e4b80392d02615c0984f0160fc038370160bc0682d01609c0582501207c0681702e96403a3d02e8e403a3502e8c40495902a5340a93d0124e40a9350124c40b92e02a4b5960555100f6ba03500e92c03a4700e8f40494b02a51c0392700e4980a92502611c0382f00e09c0481f02605c0bb5a00ed5803b4d00ed300ba5a02e95803a4d02a5340393e02a4f40a92d0260f4038350260b40982502e93009a4cad892eb524700e8f40494b02a51c0a93d02a4bc0a92d63411eb402facc09c0481f02a05c0bb5a00ed5803b4e02ad080ba5a02e9580aa4e02a9080495a02e5580a94e0125080983d00e0d40982d0260940481d0260540bb4b00e92c03a4700e8fc03a3302e52c0b947ac04feaf13300e4bc0392e0124b4098470260fc0382f00e09c0981f02605c0ab4bab492eac24702a8fc0aa3e02a8cc0aa3201252c049470124fc0493300e49c0392600e4958b04702a0feab02faa809c0481f01205eb934b02e92c03a4700e8feb823eadc8ceb223201252ea614702a4fc04933ac44beae12eaa44b58a0475080fc0982f00e09c0481fa5405c08c59012d3c04b4301a93c06a430128fc04a3b0128dc0495501253c0a94e01250c049420124fc0493e0124f40492f01a4b80492d02a13c0483f0120dc0682f01a09c0481f0120740481701e05404c5e02ad640ab5102e9640ba4902a8f80aa320125240b92e0124b6a505d5f015576045a948d0078140135b80ac6902b18404b69012d640ab4e012d0803a6901a9640aa4e01a90804a3d0128e804a3601a8d6a62340125640495802a538049420124f80493d01a4b80492da901b57b0655d41540481da4805408b4d01296404a3901a564069390221540783d01e0d404c5e022d6c08b59022d4ea235101296c04a590129240aa3f0128cc0695b00e564069490324fc069330124bc0692b02e49c0885f01e1740885701e1540884503a0fc0482f02e09c0681f03605c0ac55012d2804a590128e404a3101a5640693901a4c5740555040f6a0035 15 32767 6 63 11 2047 22 4194303
def cc_23_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd46b3e6acdcaa0ba610a24f99e291e08b5a8a838a02894388c280e07a5a73da6c1f645f5d5c5329514747683f60385c354c2e5c26601f5c1c4c155c0a6c0029 0x3b4c01ed2003b4403ad02ba12001e0f00bb69022da008b4e00ed3403b4c046d280bb49046d200bb4600ed1403b44022d080bb41022d000aa6900e93404a4900e91404a4102e8f80ba3d0325a40594d01a5240594501a5040a93e02a4f40a92e02e4a40a922032486b91207041954b04db781140f83d02e0d408c5900ed5403b4f02ed0c03a5502293c0ba4e02290c08a4200e8ec03a3a0165540594f03650c0593f00e4ec0b9330164bc0492d03a13c0b83f00e0dc0882f01e0b40882701e0940981f01605c03b4d00e93403a4100e8f40594d0165040593d0221540984d01e0f40783500e8fc03a3700e8cc0593f0164dc0593300e4bc0392b00e48c088450260fc0983700e0bc0382701607c0581701e92c07a4300e53c0394700e50c0392f00e48c0584f01611c058430160bc0582300e07c0381b00e04c03c5e00ed7803b5b00ed6403b5300ed4adb351b68d4003a5f00e97803a5d00e8fc03a3300e57c0395e0165740593f0164cc0392f00e4ac0392300e17c0385e01e176d905c00e15c0385500e148088450260fc0382f00e09c0581f01605c03b5b00ed6803b57022d5803b4d00e96c03a5700e8dc03a3600e8d40595b01655c0393700e4d80593500e4bc0392e00e4ac0392900e48c03922016486b812002615c0383f00e0f40383701e0d40382f00e09c0581f01605c0bc6a00f19803c5d00f17003b5d00ed3803b4d032d300ba6a02e99803a5d00e8e80595d00e5380594d02a5300393e00e4e4039320164c6b71300124b40984d00e1140982d02609408b6402e972b6140022962b5130026972b414001e0d2b314001e0b00ab5b00ed5c03b4db5496c08a5ab5095c08a5600e93403a3b00e8e80c95b01655c0594d0164fc0a93e00e4ec0c93902a4cc0a9320324c6b21300164bc0492d6e415c0a83f00e0ded302f01e0b6d202701e0940981f01605c0bc6a00f19803b5d00ed3803b4d032d3004a6a02e99803a5d00e93804a4d0329300394e0125340393e00e4e4039320124c4049300124b4069290124841084d00e1140482d0420940dc6a01719805b4e01ad3405a5d01693805a4d02a93005a3e0168e406a320168c406a3001a5a80d9660165740594e01a5340a94c0124f80393a0124c80984d0161140681d0260540ac5b00ed6c03b5700ed3c03b4e00ed0c0ab4200e96c03a5700e93c03a4300e8fc03a3e00e8f40495b01255c0494f01250c0393f00e4bc0392e0124b69712c02615c0984f00e0fc0383700e0bc0382701207c0481702f16c03b5b00ed5c03b4f00ed3803b43032d0805a5b01695c05a4f01690c03a3f00e8f805a3d00e56c0395700e53c0394300e4fc0392f0164b80392da5c4b00985702613c0383f00e0dc0582f01609c0381f00e05c0fc5b01ed6c07b5a01ed5c08b5601ed3c09b4e01ed0c07b4202e96c03a5700e93c10a4300e8fc03a3d02656c0595701653c099430164fc0493d0164bc0392b02648c0784e00e0d80382601605add45b02ed6edc35a00ed5ed835600ed3ed734eb58d0ed134202e96c03a5700e93ed024300e8fecd23ea608f40d95b01655c0594fb3c50c0593fb384fa9a13d0164bece12e00e4aecd129afc48ebd122aec486a81206e015d4904f0260fecc03d00e0dc270350420bc0382702607c05817ae88d2a015c03a5300494801e5100494001e05004b6900ed3404b4900ed1404b4101a9a405a4d01a92405a4501a9040aa3d02a8e80aa360328d6b92340125a40896802a5769f15c0225380a94d0225300a94a012524049480465180a945046510089420125040494002a4f80a93d02e4b80a92d6d41954704db281140a81d03e05403d6e00f1a40ac6100ed6403b4e012d0805a6d00e9a403a6502a9380aa420128f403a3a00e8d803a3500e8d00396e0125b40d96c02a5380494200e4f80493d00e4b80392d0421b4038650421540483d00e0d40481d03e05403b5b02ad5c04b4d01a96c0ca5700e8fc03a3e0168f6b823c02a8dc05a3500e8cc03a3201256c0a95702a4dc0a93602a4d40392f00e4b80392d6bc15c0383f02a0dc0682f03209c0481f02a05c05a4b01691c0494b01251c0492f0164b80492d02611c0582f01609c0481f01205c04b5b012d5c04b4d01a96c0ca570128fc04a3d0128ec04a3a0128dc04a360168d6c623401256c049570125340493f0124f40492f0324b80492d6ac15c0483f0120dc0682f03209c0481f01205c05d6e0171a40cc6100edb404b6900ed940cb4e032d0805a5901693806a420168f406a3a0168d805a350168d00596e01a5b40b96c032538069420164f80593d0164b80692d0261b4058650261540682d0160940681d02605405b5b032d5c06b4d01296c0aa570168fc05a3e00e8f6b823c02a8dc03a350128cc05a3201256c0a95702a4dc0c93602a4d40492f0164b80592d67815c0583f0260dc0482f02a09c0481f02a05c03a4b00e91c0494b01a51c0392f00e4b80692d02e11c0382f00e09c0481f01a05c04b5b02ad5c06a5b01a95c06a4d0128fc06a3d01a8ec03a3a01a8dc03a3601a8d6c223401256c0695701a5340493f02a4f80693d01a4bc0392d66415c0483f02a0dc0682f01a09c0481f01a05c08b5a022d580ab4e02ad0804a5a00e95803a4e01290803a3e00e8f404a3a00e8e403a3600e8d404a3200e8c40695a0165580594e01a5080393e00e4f40393a00e4e40393600e4d40393200e4c40392e0124b40392a00e4a40392600e4940392400e488049210124800783d01e0d40482d00e0940681d0160540bc6a00f19803c5e02b14804b6a00ed9803b5e012d4803b4e00ed3406a6a01699805a5e01a94803a4e01293403a3e0128f404a3c00e8e803a3900e8e00496a02e5980a95e0125480394e012536c014c00e4f80493d00e4b80392d026134038450120f40383501a0b40582501207409815 16 65535 6 63 11 2047 22 4194303
def cc_23_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa980a806a800a7c1a1999a5d8fea8e8585657e9b7b0e735f730173007186718071416b19684b619b57694f2146e1401b38dd319d2a5d274c1d2911ed0a9d002a 0x1a56afe1560165340492201a076fc015bf04d004b5b02ad5c04a5b02a95c04a3f01a8f806a3d01a56eff1570165340693b00e4e80a93700e4d80493302a49c0a926bf4495d70570120fc0a8370120bc0982701a07efb01703f16c04b5b03ed5c0ab4f012d0c07a5b02296807a5701e95807a4f01e93807a4302690804a3f0128f80995b01655c0594f02650c0993b0164dc0493301649c0392501e1580784e0120f80482e01605b0945b012d6f0735702ad3c04b4301296f0625a03695f0525602a93f0424e01290f032420128fee123ea648f40d95b01655c0594fc0853b00143be850aea13bba44eae81390164dece1360124ce9913101649ece126b88495d605754413c0483f2c80dc0482f0d80b409827be40940981f01605c0896403a5300394801e5100394002ada403b4d012d2403b45012d0406a6901693406a4901691406a4102a8f80ca3d02e8d40aa3202e594089640225380b94d0225300b94a00e524039480465180b9450465100894200e5040394002e4d80b93502a4b80a92d74c1954f04dbdc1140b81d03e05403b5b00ed5c03b4d01a96c0ba5700e8fc03a3d00e8ec03a3a00e8dc03a360168d40395b00e55c0394d00e4fc0393d00e4bc0a92e00e4b40b85700e0fc0383701a0bc0c82700e07c03817012d6803b5600ed3408a5a0229580393e00e4c8049310124c00492d0120f40383501e0b4078250131a803c6600f17403c5c012da80bb6600ed7403a4e01293403a4500e90804a4101290004a3d0168d404a3100e5a80b96600e518039450124d803935bd04d00492e00e4b40484d00e1140483d0420d40381d042056f113401296af125600e934049210120b6ef025bbc4d004b5bbc8d5c03b4d01a96c0ca570128fc05a3d0328dc05a350128cc0395b02e55c0c937bc04d80c9350124bc0492e0124b5ce0570120feee03701a0bc0c82700e07c0c817032d240cb410129240ba3e0328c8059590164b4059250261540784d01e11405d6e0171a40cc61012da403b65012d840bb4e032d0805a590168f805a3d0168d406a320165b80696dbb05b00c94e01a508059360164d40592e01a4b40986d0161940985501a074098150131a803c6600f17804c52012da80bb6602ad7804b5200ed3804b4d01a9a805a6601697806a5200e91803a4500e91003a4201290404a4000e8d803a3500e5a80b96602a5780395200e518039450124d803935b004d00492e00e4b40484d00e1140483d0260d40682d0160940381d0260540ac5b00ed6c03b5700ed3c03b4301296c04a5701293c04a4300e8fc03a3e0128f40395b00e55c0394f02a5380394300e5080393700e4d80393500e49c0492600e496be12402e15c0a84f00e0fc038370120bc0482700e07c0381703316c04b5b016d5c05b4f032d3804b43016d0805a5b01695c05a4f01690c03a3700e8d803a3500e56c0695701a53c039430164dc0593601a4d6bc1340124bc0492e0124b40985702613c0483f0160dc0582f01609c0381f01a05c03b4f00ed0c06a4f01a90c03a3f00e8dc03a3300e5540394f0325380394300e5080393700e4d80393500e4bc0692e00e4b40c84f00e0fc0383701a0bc0682700e07c0381d00e05c0781500f17808b5b022d6408b5302ed4408b4900e95c03a5500e91403a3f02e8cc0695b012564069490324fc0693302e4bc0392701a48c0885f01e1740885701e1540884503a0fc0b82f00e09c0681f03605c0cb5b022d680cb57022d5803b4d02a96c03a5700e93403a3f00e8f40695b03255c0694101a4cc0493102a4bc0a92e00e49c0692302a489c60570320fc0783d0320dc0783502a0bc0382701a07c0c81700ed6c03b5701a96c06a5700e8fc03a3e00e8dc03a3300e8c80395b00e568039570225580394d00e4dc0393600e4d40392f01a4b80392d02e15c0383f00e0dc0682f01a09c0381f00e0740381701e05403b4d02296808a5600e9340594d00e4f8039320164c40a9300124b40782d01e0940bc5b00ed6c08b5a00ed5c03b5600ed3c03b4e00ed0ee334200e96c03a5700e93c03a4300e8fc03a3e00e8f40595b01655c0594f01650c0393f00e4f80493d00e4bc0392e00e4ac0392900e48c039220164869712002615c0984f00e0fc0783d00e0dc0383500e0bc0382701607c0581702b16c04b5b00ed5c03b4f02ad3804b43012d0806a5b01695c05a4f02a93806a4301a90804a3f0128f403a3b00e8e803a3700e8d805a35a5c8d00495b012568049570225580494f02a538049430125080493f0124f80493d00e4bc0392e00e4b5c505702a13c0483f00e0dc0682f01609c0481f0120740481701e0540fc5b02ed6c03b5700ed3c10b4301a96c09a5702693c06a430268fc03a3701a8cc0795b0225680795701e5580794f01e538079430425080393700e4d80692f0124b80785601e1380383601a0b80381ebd916c0bb5b00ed5c03b4fbd4d3af3343bb4d0806a5bbac95c0ca4f01a90eea23fba48fae823d00e8decd23501a8ce9623200e56ee715a02e55ee615603253ee514e00e50ee414200e4dee2136b344d40692fb844ba9612d71015d4d04f0420fc0383701a0bc1702700e07c8701d04205ee0015 16 65535 6 63 11 2047 22 4194303
def cc_23_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe401c8038827043e081bb1b740ed06d905908adb1db01b409650eca05805ad0d445a58c42e1830ae195ac5aedb50368374cce925d1736203802f8001 0x1718005a6cc785b31d06c0125300693801a4c31a46001a9800396801a583181540124f006c50012da008b5800e9b00aa60c609500692001253007814c7d1ab1c466c6cdab1936601ad3806b4d01a9740aa4e0169340aa4c02a8f806a3901a8c806a3101a8c00696ac5c5980695d02a5380694d0125300a93e00e4e80693900e4e00693201a4c406930c58134da04547c0f4d003501a0770e01500ed6c08b5a00ed5c03b5600e96c0ba5a00e95c03a5600e8fc03a3e00e8f40695b02e55c0393f00e4f80493d00e4bc0392e00e4ac0392900e48c0392201a486c212002e15c0383f01e0f40383700e0d40382f0420b40382700e0940681f04205c08a64c4093003a4401a4f00492c0225600786c7a415310148012500039343381100783401a8c00494c00e4e00a93001e130cd03401ad76fb34e01ad0b1326a7d89980aa4ec48928da24602a9080696ac445980695dc3c5380694ac38518069427a0198cc04601a0f80682e01a0780681c03ed6c0fb5701a96c09a570268fc06a3b0268dc06a3301e56c0895a01e55c0795601e4fc0493e01e4ec0393a01e4dc0393601e4cc0493201e1580783601a0b80681ed20d6f3835701a96f36257cb89370023fbe88f806a3bb3c8dc06a33b048c80695bcd456b30157cbc55b2e14dc984ff2013e01a4eee413ac544df1413601a4ce9b13279c15d1d03f32c0dc0682f06409c0681f2240770d017c3005408a6403a93004a4801e91004a40012da403b4d012d2403b45012d040aa6502299008a4e02a93408a4c02a92804a4901292011a4602a91411a4402290804a410129000aa3e02a8f40c969016534069490165140694102a4e80c93902a4d80a93102a4980b9257901955304dc281140a82d03e0940ab4902ad0403a5900e5240a93e02a4c80392a00e4981085501e1340784500f5b803c6902b18403b5900e9b804a6dc209b00aa4e01290803a3e0128f40396900e5940696102a5380a94200e4e80393900e4d80493100e498039250421b4038650421540482d03e09404b4f012d0c04a5501293c0aa4e01290c04a420128fc04a3e0128f40594f01650c0493b0124dc0493301249c049260164940984f0120fc048370120bc0482d01209c0782501607c0581701317808b5b022d6408b53036d4408b4901296c04a590129240aa3f0128cc0595700e554059450164fc0d93302e4ac0592701248c0885f01e1740885701e1540884503a0fc0482f02e09c0981f01605c0ab5b022d680ab57022d5804b4d01296c0aa5701290404a330128c40c95b01655c0594d0164fc0393d02a4ac0c92901649c0492302a485dd05702a0fc0783d02a0dc078350120bc0a82702607c05817012d6c04b5701296c04a5a01295c08a5601293404a3f0128f804a3d01656c059570124ec059390124dc049330124c4049270124980592502615c0483f0120dc0482f0120b40482701e0940581f01605c05b5b016d5c05b4d01296c0aa570168fc03a3d0128ec05a3a0168dc05a3600e8d40495b01655c0594d0164fc0393d0124bc0a92e0164b4098570160fc058370120bc0982701207c05817022d6808b5600e8f40695a0165580594d0164a4049220164840692001e0f40783501a07405815016da80db6601ad3805b4d01a9a805a6601697405a5c01a92805a4901691804a4201690406a400168d805a3501a5a80d9660165740394a00e518049420164d806935c044d00583d0260d40682d0160940681d026056fe124 15 32767 6 63 11 2047 22 4194303
def cc_23_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b0d340a6414b4594892121ed5bbc76cacc0657822f005a8eb4053cb219833be6604c0316c52d805908a8293c5183e300060009c91380211804f8002 0xcfd18005a6c00e5a0039640225500393401b5b004c5c017180039640129640395501e174078558101171e16c0125500493c03e0500796c01a5a00e96401a58008954c904f00393401e0700ad6ed1d18b4446002ad674226e0169b74026c01a9a405a65cf898806a6101a9800da4d02a8f80aa32cf45bb3c16dcec5b00396a01a5a40396800e59b1c16500e5933a16201a58406960cc8554089540365340493ecb04f72313c00e4e803936c644d4039340124cb3906d38c1960305503e0740f8150129600395c0125601195400e5432213c00e4d005d6ecdcdb405b69016d940ab6101696405a4d0168f806a320165b80696d0465b00594dc844f80693a02e4d8069320261b4058650261540681d02605406a3f01a8ec06a3701a8cc0695501a5340693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d03a0fc0e83701a0bc0682701a07c0681d01a05c0781501a96004958ca84f00393401b5833346001a9800696801a5832913cc604d00781401b5bb3436d02ada71c36502ad873235501a96406a4dbfc8f806a3201a5640695801a5372813e01a4eb1713601a4cb3106d7d8195f105501a0771101501b17808a5f00e97408a5b01296408a5700e95408a5301294408a4501a5240d92f01a4ac0d92701a48c0885f01e1740885701e1540884503a0bc0e82701a07c0d81701716c05c57036d6c0db57016d3c05b4b016d1c05b4301696c05a570168fc05a3e0168ec05a370168cc06a3201a56c0695701a4fc0693b01a4dc0693302615c0584f01611c0983f0260dc0582f01609c0681f01a05c03934cb518006a6001a5a006960ca45500393403718005a6c01a9800396402255004c5001a5432a36c012d832935400e99008a54026d4005a3c01a8c00393401e0500ac6acb11980ab6acacd9806b4e01ad3406a5d01a92404a4201a90406a400168d40696aca05980695d01a5280694901a5200a946012508069410125000a93601a4d40393402a134d804502a0f72703501a0770f01501317b2525e01297404a4901a56406951c90174d40557bc1172236c012d8011a6c0129a003a6401298004b5b012d6804b57c8cd5804a5b01296804a5702295804a3f0128f804a3d01a56f211570124ec069390124dc049330124c40492700e495ec0570120fc0483d0120dcd20350120bc0482d01209c0782501a07c1a0170225900493c 15 32767 6 63 11 2047 22 4194303
def cc_23_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb0dabaf150e145c2817d22cac51609537145a2023c9e7882ee0dd22b1a355b68d78eeb15a12a824e1c59109081200240022983c2048c09000240001 0xd8118004b600125a004960d7c5500692c0335bb78462dd51837336e00edb77136c012da403b65dbcd8804b61012d800bb4ddb89bb6d26ddb09b005a6a0129a404a6801699b6a2650169936826201298404a60d9895408a5402e9340c9590324e40c9310164b76312a01a4a761128d784980592501649006921d641b45506585c1540f82d03e09405c5b01716405c5303314405b5f016d6c05b57016d4c0cb4f032d0c05a4f01690c05a3f0168ec05a370168cc0694f01a50c0693f01a4ec0693701a4cc0585f01615c0984f0260fc098370160bc0582701a07c0681d01a05c0981501edb003b68026d9003b6001e0d007a6c0129a009a6401298008a54d684a00592401e0b007b5b026d6407b5301ed4407a5f00e97407a5b01296407a5700e95407a530129475b23fd648cc0593f0264cc0592f0264ac0592702648c0585601e0f80782e01605b5c45e016d6f56359e54d4f88351e0c97f8125d01696f0625901695ed8255df494f7c251de48ff5d233d705240593fcd84cc0592fbac4ac05927b1048c0985fd6017405857150156150455680fd2302f3b009c0981f01605c05b55016d3405a3f00e8f405a3b0128e405a3700e8d405a330128c4059590164dc059360164d40592f0164ac0592701648c088550160fc0583d0160dc078350260bc0982701607c0581701717808a5f00e97408a5b01296408a5700e95408a53012944059450164bc0c92b01649c0c92302217c0785d02215c0785503a0bc0e82702607c058170169300ca4801e91005a400371740ab6500ed3404b4900ed1404b4102a99405a4e02a93405a4c02a92804a490129200ca4602a9140ba4401690804a410129000d9510124f8049320164b406929016494069210361340f84502a0b7540250171b003b6800ed900596c01edb005b68032d9005b6001e0d00ad6ed48db80cb6d032db003b6a016da403b6800ed980cb6500ed900db62016d8405b60036d340aa5900e8f404a3900e8d404a310365b80596d0165b0069690165975116201a5840c9600365040a92e02a48b5006d3a4196120550360f40f835012d6c04b5701296c04a5a01295c08a560128fc04a3e0128f40c95b01655c0493f0124f40493b0124dc059350124ac0392983c15c0483f0120dc0482f0120b40482701e0940981f01605c03c5b02316803c5700f15803a5b00e95c03a4f00e93803a4d02e56c0595700e50c039420125040392f00e4b80592d00e49c0392500e48c0392202e15c0384f01e1340384700e1140382f00e09c0981f01605c07b5b022d6807b5701ed580fa5b03e95c07a3f00e8f407a3b0128e407a3700e8d407a330128c40995b01655c0592f0264ac0592702648c0583e01605805b5bd58d680cb57d54d5b2e34dd4c96f4f2570168fed723d0328ef4e2390328df4d2350168cf0323103256c05957cb85040592fc084b80c92b01649c0c923b0c48a0d0570160fc5303d0260df4c0354840bce702702607c058170124f00494c02e5100e93c01a4e00793401a4c00781402b1940ab6503697404a4e01290805a3d01a8e405a3501a8c40d95d0125380a94d0125300394a00e51b1b14502e510049420124f80a93d0124f00a93a01a4e40693802a4db4a13502e4d00493201a4c40493002a0f74903503e0740f81502b5b34326ccfc9800396800e5900895400e5100393402ad6405a4dd1892b452460169140aa3e02a8cb331550165340394a00e5180594500e5132d13d00e4e803936c684d4039348141540393400e49006d6cd0cd800396800e5900894400e49005b5201296405956d045540593d00e4a80392602611403944 15 32767 6 63 11 2047 22 4194303
def cc_23_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd0a85c84760c1800d763552154055010934008e863a00c883104ac629089c222148801e107801a10680131c48110082860a000490100001 0x37f46000ed8005d6e0171a78046102edb405b6a012da404b68016d9805b65016d937a34edbcd0805a6e02e9b403a6cdf893b682420168f805a3d0165640593d0164d4059290261b4058650221540982d02609404b4f02ad3804b43012d0804a4f02a93804a4301290804a3f0128f804a3d01653c0a9430124fc0493d0124ec049370164d40492b00e4a40a84f0120fc048370120bc0482d01209c0782502607c0581700f1b005b68016d9003a6c0335bb7b36e02adb40ab6c016da803b6900eda005b6602ad9405b6402ed8803b6100ed800bb4d02e9b803a6d00e9b004a6900e9977a2620129840aa6002e9040c9590164f4069390164d40693102e4a40c921d6c1b45b0658741540b83d03e0d40cd6cdd0db3703600169a005a6402295005a4401649003b4dddcd2b7634600ed176725500e93405a4a01691803a4500e9100c9590324e40c9310164b76512ad80498059250164921c05500e8d0059240131b3743600169a005a640229500592400ed0803a46dc891403a3d0125240592d016494108550169137046000edb004a6801699008a5401649004c6c01b16003c5001695003a450125261b05501e1340784500f18003b6cda49b36b06cda49b006a5401a4a00f82401358367450012d4004a5801294364128d7c4900592401314004a40d9518004b600129a004a60d909500592401b17804a590129476215e01a57406949d681745605586011404c50 14 16383 6 63 11 2047 22 4194303
def cc_23_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x95ad0f72085ba5b7288de1d8cc29a051868e551422241420a8400f841f003d047a00f011c4737066d04a8c9500278a4e049228b5c119405780028000 0x6b4d0328fc03a3d0328ec04a390328dc03a350328cc04a3101a5040c92f01a4ac0c92701a48c0c83f01e0f40c83701e0d52802f3d809c0681f03205c0ac59012d3c04b4301293c0aa4e01290c04a420128fc04a3e0128f40a94f01a50c0493b01a4e4049370124cc0493101249c0392502a13c0483f0120dc0482f0120b40482701e0940681f03605c03b4d00e93403a3a00e4e4069310124b4069290124940692101e0b40782500ed3c03b4e00ed0f9c34200e93c03a4300e8fc03a3e00e8f40c94f01a50c0393f0124f40392f00e4ac0392900e48c0692104213c0383f01e0f40383700e0d40382f00e09c0681f03605c0394c02a5200794400e50006a380268d00493c03a4e0079340124c00783403b1679a34fe64d0c09a5502693c06a430268fc06a3b0268dc06a3301e53c0794e01e50c0e94201e4fc0493e01e4ec0393a01e4dc0393601e4cc0493201a0b80681ee8d167a234fe7cd0f5c25503293c06a430368fc06a3b0368dc06a33d705540c94fe7853806943cd45080d93fe744f80693bb9c4e80d937e6c4d806933a9c4c95d04f49c0fcf503701a0bc0d82701a07c9101d03605f98015e1cdb004b6000e99005d6e0335b005c6a0171a005b4de189b405a6901699780261de09040ba3de588e40ba35da08c4059590165340986d016194088550260f409835e14d7004b4ce4c92003a44e3c8d377350e4cd3004b4001694003a440231a005c50012d337625000e8f38e2300165339104ce3c8f38d0240128e38d234012d238e3440229937f25c00e9300c928e3009009b5c87c1900784401e0f005b4ddd49079423f00e8f79223b0128e79023700e8d78b2330128c40c9590165340592f0324ac0592703248e1e055e280fc0783de240dc078354980bcf302702607c05817e1516004b58dd09038723800e8d005944e1518004b60022d50069380164d005d6e0171b80bc6d0131b005b69e18d878434902ed0405a6a0169a405a6801699803a6500e9900ba6101691805a4502e8fb73232016564059490164b4059250261b4058650221540984d02611403b4d00e93403a3d0164f4049390164d4049310421540783d01e0d403b4be08d2403b4300ed0403a4700e91803a4500e8fc03a3e00e8cf7123200e52c049490164ff3713300e4bc0592d00e49c0392500e48c1085500e13c0384d00e11c078450420fc0382f00e09c0981f01605f70350012d200bb44dfc97003a4c 15 32767 6 63 11 2047 22 4194303
def cc_23_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc09b70742b6258b53f6a02ca2d805ad8b3c7e7804d868bbf150a1e3434275c4c88d8e0b1036008c001762ad464fac8760cd09122133c230c4408022 0x12da004a68ee44a00592401e09004d6e012d6404b4d01296404a58012937be16d0325a76a16503258766155bc84e4049310124b7b8129ec049404921ef41b64806590c1540482deac09404c5e0129240895f0165740895b01a564089570165540895301a544089450124bc0b92b02e49c0492302217c0785d02215c078550221140482f02e09c0e81f03a05c03c5b00f15c03b5b00ed5c04a5b01295c0b95b02e55c0394f00e52c0394700e50c0393f00e4ec0393900e4dc039330124c40492f0124ac0492701248c0b85700e13c0384700e0fc038370120bc0482704207c10817ee49b006a60d90950059640225500bc6000edb004b6001699008a54042540039480125000593401e0d004c5d012dabb8366012d740ca6ad8c99804a4e01290804a4101290004a3e0128f404a3c0328d404a320128c404a300325abb716600e518049360324d4059340124b80492d0120f7a80350320b470025032077b6015ed09b006a600465b00396800e59006960012d6fb335701a96c06a5a01a95f612560128fc04a3e01a8dc04a330128c80695b01a568069570225580693700e4d80492f0124b80492d8fc15c0483f3e80dc0682f01a0b4068271b80940681f01a0740681701e05408b6401a8e006a680229600596c0325835f1540124c006a3c01e09004c5dec4dab6a36600ed280cb49032d2004a6aec099804a5d0328f804a3d01a8f3a116ad785980494e03252404942012504049400124f80493d0124b80492d0124b00c92901248804921012483af03d1c40d40482de9c0949401d1b405404b5b036d5c05a5b02296805a5701695805a3b00e8e805a3901656c0d95a01655c059560124fc0493e0164ec059390124cc049320164c6c61300124bc0492e0124b4098570120fc098370160bc0782d01609c0582501607c0981d01605c05815022d9008a5801e1b23c05401293004a3cea44e005934ea48f006a300164d06c02401e05006a3c0125000592c0324800783c1ac05004c5deb0daa483660129abab266012976ee149012507aa13d0324e4711350324c40492dea04a7a71250124863b0660121380483e0120b80482c1a805804b5b03ed5c07a5b02296807a5701e9580f95b03e55c0493f0424ec109370124cc0792f0164b40792b01a4a4079270164940792301a484078560120f80482e01e05804b5bf00d5fba34d01296fbf25aef095fbb256ee89379f15bd7455c0493fbcc4eeed139b404dc04933b144c40492fc0c4b7b512bec84a7ae127eb449404923a6c4863a0570120fcf90370120bd2a02de9809fa502524807c69017022d3c08b4b022d1c08b4302293c05a4d01a92c08a4a02291c08a460169140ca3f01a8ec0ca3701a8cc0895d02253c0594d0224fc0a93e01a4ec0893701a4cc0893202213c0884703a0fc0e83701a0bc0c82701a07c0881d02205c0e81502f1740bb5103299405a4d01a92405a4501a90406a3901a8c40c96500e5380b94d00e5300a94a01a5240694802a5180c94502a5100394201a504039400124f80393a00e4d80493202e1340f8450320779a01501a8f00492c01248006a3c02f1740bb5d03299406a4901a90405a3d0328e806a3901a8e3a12360168d40da3401a8c40c9650125380394a00e518049420124f80c93d0124f00c93a01a4e406938e804d80c9350364d00493201a4c40493003e0f40f83503207799015 15 32767 6 63 11 2047 22 4194303
def cc_23_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf381e50bca078c2ee0fd90fb00efd9cf439e03322e601c98b7772da553dea50b4a029014b1c87baf761af02f1b532c8b6cdaf15d61b422f1c32b0019 0x3de13cf7005006938f704d006a48f7491008964f345700594c02a4f3db01403ad726006401e1100783c00ed340aa5900e93744141f8c4fc0593df844ec06939f7c4dc05935f684cc0693102a4bc0392b00e49c0a92397c157d903f01e0f7d803701e0d40a82f00e09c9701f1ec05c03c5b00f16403c5302b14403b4f00ed0c04a4f01290c0395f00e56c0395700e54c0a94f02a50c0393f00e4ec0393700e4cc0492f0124ac0492701248c0385f00e15c0a84f00e0fc038370120bc0482d01209c0b82503a07c0e817f4d1a006b68d0c503d51380164d003a44f4d18006b60022d5004a3800e8d003d6e0375b406d6c00f1b803b69f50d87d2359036d4403a5900e9240396a00e5a40396800e5980396500e5900d96100e558039550364fb4213200e4a80392603a1b4038650361740e85502211405b4d00e8f404a3900e8d404a310165340393d0261540783d01e0d405b5bf40d6405b53016d4405a5b01296403a3ff048cc0395700e558039550164fc0593e0164cf4013200e4ac0392a00e49c0392601648c0585f0161740585701e154098450260fc0982f00e09c0581f01605f3f25001a9200da44f345700594cf3518005b6000f5b803c69f3918403b590369b403a6a00e9a403a6800e99803a6500e9935124ecf890803a3a00e8d80396e0365b40596cf3053b3a14200e4f80392e00e4b40e86d00e1940885503a0740e81500ed3c0cb4301a93c0ca4e01a90c06a4201a8fc03a3b00e8e803a3700e8d80694f0325380694301a5080693f0124f80392f00e4b80392d03213c1083f00e0dc0682f01a09c0681f01a0740681701e05407b5b03ad6407b5301ed4403a3f0428cc0795f0165740795b01a564079570165540795301a5475013fce44cc1092f00e4ac0392704248c0385601e0f80382601e07bd645e00ed6fc7359f90d4fd7351f5892403a3ff008cfd115ff3c5740395bb9c56403957b60557cb153f285474f13fce04cf0712f00e4ac03927b2048c0e85ff241740385742c1565d0455840fc1082f00e09c9601f1e005c03b5500ed3403a5900e8dc03a3600e8d40393f00e4f40393b01a4e4039370164d40393300e4c40392f00e4ac0392700e48c0885500e0fc0383d00e0dc0783500e0bc0382703a07c0e81700f17803a4502257c0595d02256c0695902255c0595502254c0695102a4bc0392b00e49c0a92302217c0785d02215c0785502a0bc0382703a07c0e81702ad6c03b5701a96c06a5701a8fc03a3b00e8e803a3700e8d80695b01a568069570225580693f0124f80392f00e4b80392d96415c0a83f00e0dc0682f01a09c0681f01a0740681701e05405b5b022d6805b57016d580aa5b00e95c05a330168c804a3101656c0595700e4fc0393e00e4f40392b00e4a80592900e49c0392601648c0592102615c0583f01e0f4058370160d40982f00e09c0581f01605c07b5b022d6807b5701ed580aa5b00e95c0f95b03e55c0793f0164f40793b01a4e4079370164d40793301a4c40a92f00e4ac0392702a48c0383e00e09803b5bf1cd680ab57f18d5bba34d02a96c03a57ee8907a215bde455c0393fb5c4f40a93bf144e40a937f104d403933b904c40a92f00e4aef512900e49c0a923b1c4865805700e0fd0a03d02a0dfc303502a0bc0382725407c76017012da005a6c0129a011a64012983b412801649003d6e00ed6403b4d00e9b804a6d0469b003a4df045b40396900e5940c96100e4e4049310124b7b3129036494049210421b4038650421540482d03e09404a5501293404a3f0128f804a3d0124fc0493b0124dc049330124bc0492d0124ac0692901249c0592501248c049210120fc048370120bc0482d01209c0782503a07c0e817 15 32767 6 63 11 2047 22 4194303
def cc_23_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xacaf406652bc4197daadc7d751291644387d2cc4d92981540270c24a8384068208141000008 0x128fc04a3e0128f40493f0124ec049370124cc0492f0124b40492b01a4a404927016494049230124840483f0120dc0482f0120b40482701e0949b01f20005c03a5900e8fc03a3e00e8f40393f0164f40393b00e4e40393700e4d40393301a4c40392f00e4ac0392700e48c1085500e0fc0783d00e0dc0383500e0bc0382704207c1081701a8fc06a3b01a8dc06a3301a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4bc0692e01a4b52f03f4580dc0682f01a09c0681f01a0740681701e05405a3f00e8f405a3b0128e405a3700e8d405a330128c4059590164fc0593e0164f40592f0164ac0592701648c098550160fc0783d0160dc058350260bc0982701607c0581701e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3101e4fc0593d01e4ec0693901e4dc0593501e4cc06931c284bef712bb7849eca12301e0fbec2590228ffc723d0468eff22390468dff12350228cfbf231e8c5640893fd584f41193bfc04e411937fbc4d408933cd44c70912fbd84aedd127b2448e6f0550220fd6403d03a0dfee0354b80bd1502726807c7f017022d3c03b4d012d2c08b4a022d1c08b4600ed1408a5d02293c03a4d02253c0894b02251c089430124fc0a93b02a4dc049330124bc0892b0324a40892701248c0892102213c088470120fc0a8370120bc0882d02209c0e82503a07c0e817012d3404a4102a4fc0593d02a4ec0693902a4dc0593502a4cc069310124bc0a92b02a49c0492302a0fc0783d02a0dc078350120bc0a82726407c7e0170331640ab4f012d0c06a4f01a90c04a3f0128f806a370128cc04a3201a53c0c94e01a50c0694201a4dc039360124bc0492e0124b40c84f0120fc0b83701a0bc0682701a07c0681d01a05c0781501693404a3e00e8e803a360128c80594d0124f8049320124b40782d01e0940ab4f012d0c05a4f01693805a43fa490805a3b00e8e80594f01650c0493f0124f80593b0124cc049320124bc0492e0124b40984f0120fc098370160bc0782d01609c0582501607c0581703b1640bb5502ad3c04b4301e93c07a4e01e90c0ea42d5053f491430124fc0b93b02e4dc0493301e4bc0592d01e4ac0692901e49c0592501e48c069210120f80482efb1167d635502ad3c04b43f589540aa4ffac93804a43efc90b5314fd2050c0493f02e4ec0b9370124cc0492fc184b40b92bfa84a40b927fa049404923a9c4856204f0120fc0b8370120bd2d02d02e09fe702526007c7d017f549b006a6000e59003d6e02b5b003c6a00f1a003b4d00e96403a4df505b40396900e597ce161d1c5040d93df944e40d935ce84c40e86d00e1940885503a0f40e835f4cd7006b4cf8852005944f784d346250f8893006a4000e540059440231a003c5001ad3003a4cd145400593cf744c3e004c 15 32767 6 63 11 2047 22 4194303
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_31 (Nat.sub p 992)) (cc_23_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_23_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_23_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_23_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_23_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_23_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_23_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_23_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_23_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_23_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_23_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_23_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_23_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_23_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_23_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_23_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_23_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_23_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x7dc8e7ee46bf7139fb89afdc0d401697f3c59f9d277ce4a7e9485f3925f9c1280292fe5273e4b53f609ffc4933d8277f004cf609bfbc4f3db489ee134f6c0a7b04cfd807fec037f25a8f92927d5271e9361f4e307a4d67c92bfe8359f24aef99187cd8c1e614ef24a9f92547c90ba00a47f0dad786d5bc3273e1935f0c1a8028ffc12dbd2b57e952d77a5b7bd0dbd2a57e952b74a937b94d9db366ed8b376c057a5257da26cecdabf4a4a7af6d5d7a66ebc1ef4a49fa524bd3b6ae9d3374e4f7a9479d3929e9c92f4a09fa504a00a33e622cf30d3fa046dd0136e61a1f3053b9827dce342e609b732d3f99687cc015004a5f2c8e7586a7c4a3fe4da67128ef91099c4a37e3d1e718d138d469c6024e2519f120ff8906fac351e1d1c708d87858c1c2349d612ff04d27584bbbf461dfe306fc93b584a7ac251de9b76f498b5847faf462dd9a56ecd1b5e8c1ba360d79b76e49175e6d9b8460d79b16bc9bb5e4dbaf26cdac366bc997694d9af262d9e286bc957648c1b2254d78956c457b5e251afc60d7caa6bc49b58467ac149d651feb44a359467ac05d004a3e98d6b4c6adaa025d312dea0dbb502c5a806dd312be988e74c46ba60350049fe924d74906b8635bce63168a92b4548d9cc60d0db06729bb412ab9ca6ccfe3067298b392dd9c96dce4b667258b390db86357cddb6e1895f0c2b598b6dcce30662d57310db86157c30ab6185372d8c193c66c9db3652db3296a993966c9c1ae184ff244bd9205dc85ab644db3212af8613ec5a3563a5b31d0d98b466c59b5635183166cd8c254c58b362c1370c26f86136c393561c92b0e2cd88148c38a761c51b0c02f8601500499e14116f98b78426cbe5abdf296af94ad7ca4ebe5215f253b012697c943becabdfc55afb24b7e134bec0bdf250af904a0092fbdc22dc116ee069d7a134b81a1ddcd5ef14ad77136bbc9a5dc0dee06857616cb812bdc08fee047d7023db80ad5c055ae029d70142b8da15c04dae025d7001500495dbc116cc8b76635ab65a8db2d42d90b966356b31a7598d0ed24b769257b4817da409ecc68566243b30a1d984bacc2536603d00493d941168f8b747b57a3da758c8d28f68547a57a3d275848d28f4856014ca3d1bd7c4f28f46d5e13ca3d1ad740d6a969754a3eaa519d6692eb348f5982facc13d528caa925f5793fabc99d524baaa49755247aa817d5409ea925b47a34a3cad5488d2a54695206da3cabd44d468f2ad50035a7e2d51e53a9c2a94e014a3ca151e4fa8f27b4792ea5d1a51e4b6926894a344a493552459a8f02f48142a3c0a80248e8c47346139599a9ce28fe8969938a3ba18a650c5027146f41a3ca0c984fed127f251402349fc924e28ce7127f3e24c9c49dcf293279481389379d9184ec4f2724893913c9cc9a4e44d271266b3351599a4cdc8e26a6c3364609a9a4cd4525664bf343495992ecc7186658c131a4e98c94acc94d664a33003e979a8cbc9016648b2cb6e965314b45b259272b323f8ee314a8d2a552812a3468ee304a4d823b6dd282458edb649d1823b6c51da6e8ed36c769b2492d91da659193648c4a23b4c5224508ed2ac81182406d92016c8ec94c791823d6811e1548ec132cc8ce39271183618de30460d26352911826d8cc94460986316d918249598afc54d262d2711523f8ad2a4548cd662bb11461889b6c44d86258c11114e88db64444f9662a6b315187c1f42cd461647f0c46086136434d42184b90c12885919c2c5016628b0736e83936c1c956106d90826c8391cc1c5896627ef4462825254149020948cf446081caa3d0db6048c10216c7a1aac04d81e84dd001457a1363fd181e84c4f416e7a0b6bf4d41f94aaf416c7ddb63d0595f42d8fa13c7a0b13e5141e82aaf6c607b5aa3da9b1ed2d8f413e7a6303d4d01e90a8f401659899bcc911d78c2ebc5975d373c2d65e1692eba6c77a303bcd81d749ceb96275cb03b1181d84d8ec16c75ca12cc4bdd5288e2c617162cb8ad89c56c0e7c6073db638ad09c52dce5359729a4b948c9c52d8e3c6071db038a539c525cb312b70da4373185b98b2dcb626fa2cb7c939b96c0dd4606e936374981b9684b31276dca22cf185678b2b3b6e6c9a4b64515676d8b3b6259da735c511ac8c0d636c59da13529b1a94c0b3a6e691a4b488f9a4464d214559d36342db1a16c0b3a6267d362ce9399d288cd460669b63349b167484cc13462da8b16d258b4a4c9b4964d1f3169418e6a0c725c63c9231c9418b464c625c62c96ace8d1672dcc424061d1a2ce5b581692c0a3e605193024f981264b396c5f2302fad417d4a0be23459cb2af25b179298b39625dd202ec8d1672aab8c585c5b02e29b1712d8b394e5b2302d8db16c4d8b616c59ca12d494168468b405459c0b2cc48c0108e98b5a4c5ab26296d314ae98a394c51aabcd25312b6ae26c56d1ca6255d576b6ac16c55daba624e53126aaa24454a352a51993125ea814453a3529d19931256a634852a352951993124ea41444fe3527f19945470a1b5a50dab27e8d1408b4a04564fcae26248d3228a990454ecb626407d390d89901b4dd3026405d352a0999244cc2626404d310ac0083f4bca4a3316d194b48ca5646527232909286bc9415e464ada49185258c09224e464aba449991929e8f366478a2a3c4d5192868c92946da12324951909c0082f45ca622c5249d8b64eb5a431a8a1e4fd0f2768793743c99a18d410c2b886150275ab13ad39092524eb433f12d9f895cfc25e8223c3f095a04da0fc24e8012c3f51a1fc490fd2c87e123275a11f44a49d4867b4523dda81ec5789d2b67a3483b6309e4938ed6c0774603b9361dc980ed6844e9573a1b51d5180e86cc74349274a79991a8e48c07216c33233199144e04747023633228198538cc29a6614c36e34198514d98a06613d34dad1aad40d54b869b5634d1f1984f0d16a0661353362819a0f0cd06866016274a19944a0c58a4643503152f18d140c52a44e93f30c9417ed0cbf49c601252fca113a4f4b68a45b25e2ee2816c948b96a05b15e2dca616c5489d2664e9312cd2613a4bc9d2464fb492bca493e8c89f2a053b512ac9f14e940a86a05415029d1913e1149f07e5034028d181401b0a00785002c27c1993a1589d05c0082726da490716c996bc41b5b25e30906d5c8369e49a3624c9b106d0c832b447a3f23d199065588b4b64646022d2b906538832844193e20c9d10cd088326c4193220c2700207c814704034900a2d8fcd78026b63e2481e6308f4538794c0013571dd24804d3c6a474352391a91c0e4da06a46c3513a1bc970d44e06a26c358281ac120d40d8026863334f19d1c0ccd0c024b42ab511811f8c08ec6046e30233155a80aa970554a02e4601551f8ad180564d82bb5015cae0ac4a05546601256009270a31445129c0124313dae070d6c4b8c02596c12cb0070d5c4747423a3611c1b070d04382b61c15710e280704fc414981c13b0fa3407cd403826e1e13c0e5220744d0392c81c133009210048f8308a419c500cca6060d48314a01815e0091d85c4d82c6841614e0091d050d6028684143400091b03f1781f8a41245007da90449401f2bc1013c07ca90048cc024640d34a06d24034538022860c13c0089d8044cc046920935104c1f0245400448a0223f0353601a4a00d05002233029a80141400648a0425c0191880c12404264020500082b0040780102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 1011 bds_23 (dagTraceF m_23 s_23 9 f_23) (cur_23 0) s_23 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 448 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_14 : treeBlockF 448 480 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_15 : treeBlockF 480 512 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_16 : treeBlockF 512 544 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_17 : treeBlockF 544 576 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_18 : treeBlockF 576 608 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_19 : treeBlockF 608 640 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_20 : treeBlockF 640 672 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_21 : treeBlockF 672 704 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_22 : treeBlockF 704 736 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_23 : treeBlockF 736 768 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_24 : treeBlockF 768 800 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_25 : treeBlockF 800 832 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_26 : treeBlockF 832 864 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_27 : treeBlockF 864 896 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_28 : treeBlockF 896 928 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_29 : treeBlockF 928 960 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_30 : treeBlockF 960 992 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nj_23_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_13 (fun _ h1 h2 => treeBlockF_at nb_23_14 h1 h2)
theorem nj_23_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_14 (fun _ h1 h2 => treeBlockF_at nb_23_15 h1 h2)
theorem nj_23_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_15 (fun _ h1 h2 => treeBlockF_at nb_23_16 h1 h2)
theorem nj_23_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_16 (fun _ h1 h2 => treeBlockF_at nb_23_17 h1 h2)
theorem nj_23_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_17 (fun _ h1 h2 => treeBlockF_at nb_23_18 h1 h2)
theorem nj_23_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_18 (fun _ h1 h2 => treeBlockF_at nb_23_19 h1 h2)
theorem nj_23_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_19 (fun _ h1 h2 => treeBlockF_at nb_23_20 h1 h2)
theorem nj_23_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_20 (fun _ h1 h2 => treeBlockF_at nb_23_21 h1 h2)
theorem nj_23_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_21 (fun _ h1 h2 => treeBlockF_at nb_23_22 h1 h2)
theorem nj_23_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_22 (fun _ h1 h2 => treeBlockF_at nb_23_23 h1 h2)
theorem nj_23_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_23 (fun _ h1 h2 => treeBlockF_at nb_23_24 h1 h2)
theorem nj_23_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_24 (fun _ h1 h2 => treeBlockF_at nb_23_25 h1 h2)
theorem nj_23_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_25 (fun _ h1 h2 => treeBlockF_at nb_23_26 h1 h2)
theorem nj_23_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_26 (fun _ h1 h2 => treeBlockF_at nb_23_27 h1 h2)
theorem nj_23_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_27 (fun _ h1 h2 => treeBlockF_at nb_23_28 h1 h2)
theorem nj_23_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_28 (fun _ h1 h2 => treeBlockF_at nb_23_29 h1 h2)
theorem nj_23_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_29 (fun _ h1 h2 => treeBlockF_at nb_23_30 h1 h2)
theorem nj_23_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := block_join nj_23_30 (fun _ h1 h2 => treeBlockF_at nb_23_31 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1011 (dagTraceF m_23 s_23 9 f_23) cur_23) i = true := nj_23_31
theorem lb_23 : LowerBin m_23 s_23 g_23 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f
def s_24 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_24 : Nat := 0x107050f050f0f0f
def ep_24 : Nat := 0x4080a000000040800000a000006000a000a0000000000000000000001020000000000000104050005000000
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 7, g_13), (m_12, s_12, 5, g_12), (m_17, s_17, 5, g_17)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_12
  · exact lb_17
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 7 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def g_25 : Nat := 0x1117155f151f3fff
def ep_25 : Nat := 0x4082aa00000044800002ae00006004a000a00c00006040a040e0c0011121000101030001114155015100000
theorem epk_25 : ep_25 = edgePack fullMask g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 10, g_23), (m_22, s_22, 8, g_22), (m_24, s_24, 8, g_24)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_23
  · exact lb_22
  · exact lb_24
theorem sub_25 : ∀ b ∈ bds_25, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 fullMask g_25 ep_25 0 bds_25 (dagTraceF fullMask rootStock 10 f_25) (cur_25 0) rootStock 10 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_25 ep_25 bds_25 0 (dagTraceF fullMask rootStock 10 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin fullMask rootStock g_25 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def wg : List Gate := [⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3940597760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241824 * 2 ^ 32 + 3940597760)) (12 - 1) := by
  rw [show canon fullMask (4008241824 * 2 ^ 32 + 3940597760) = g_25 by decide]
  exact lb_25

end PEqualNP.Outside.L_meta_86975

theorem PEqualNP.Outside.L_meta_86975 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3940597760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3940597760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86975.table2_from_lowerBin (4008241824 * 2 ^ 32 + 3940597760) 12 PEqualNP.Outside.L_meta_86975.root_lb PEqualNP.Outside.L_meta_86975.wg 17 rfl PEqualNP.Outside.L_meta_86975.wfits PEqualNP.Outside.L_meta_86975.weval

