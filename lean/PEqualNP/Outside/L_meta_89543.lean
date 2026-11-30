import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89543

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

def m_0 : Nat := 0x88008800880088
def s_0 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_0 : Nat := 0x800080088
def ep_0 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x88008800880088 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa000a000a000a0
def s_1 : List Nat := [0x20002000200020, 0xa0000000a0, 0xa000a0]
def g_1 : Nat := 0x20002000a0
def ep_1 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0xaa000000aa0000
def s_3 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_3 : Nat := 0x20000002a0000
def ep_3 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa000000aa0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xa0a0a0a00000000
def s_4 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_4 : Nat := 0x2020a00000000
def ep_4 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a0a0a00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaa00aa00000000
def s_5 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_5 : Nat := 0x2002a00000000
def ep_5 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaa00aa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc00000000
def s_6 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_6 : Nat := 0x44c00000000
def ep_6 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_6 : ep_6 = edgePack 0xcccc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf0f00000
def s_7 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_7 : Nat := 0x10700000
def ep_7 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_7 : ep_7 = edgePack 0xf0f00000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x2222222222222222
def s_8 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_8 : Nat := 0x2222202222222
def ep_8 : Nat := 0x220000000002220000020000002000000200000000200000200000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x2222222222222222 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x8888888888888888
def s_9 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_9 : Nat := 0x808088888
def ep_9 : Nat := 0x808888000000008000080800000000800000000000000080808000000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x8888888888888888 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xa0a0a0a0a0a0a0a
def s_10 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_10 : Nat := 0x2020a0a0a0a0a
def ep_10 : Nat := 0xa08080000000208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0xa0a0a0a0a0a0a0a g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_10 : ∀ b ∈ bds_10, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a0
def s_11 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_11 : Nat := 0x20200020a0a0
def ep_11 : Nat := 0x208080000020200000a0800000000000200000000000000000000000002020002000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaa00aa00aa00aa
def s_12 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_12 : Nat := 0x2002a002a00aa
def ep_12 : Nat := 0x28008000000028000000800000000000000000000200080008000000020020002000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaa00aa00aa00aa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_5
theorem sub_12 : ∀ b ∈ bds_12, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_12_1 (Nat.sub p 32)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 43 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 43 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 43 (dagTraceF m_12 s_12 6 f_12) cur_12) i = true := nj_12_1
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x44004c004c00cc
def ep_13 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000044004000400000
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f0
def s_14 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_14 : Nat := 0x500070007000f0
def ep_14 : Nat := 0x20008000000020000000800000000000000000000000000000000000000020002000000050004000400000
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaa0000aaaa0000
def s_15 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_15 : Nat := 0x200000a2a0000
def ep_15 : Nat := 0xa28000000000000000000000002000000200000000200000a08000000020000002000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaa0000aaaa0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccc0000cccc
def s_16 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_16 : Nat := 0x44c0000cccc
def ep_16 : Nat := 0xc88000000000000000000000004800000000000004080000000000000000000000000000044000000000
theorem epk_16 : ep_16 = edgePack 0xcccc0000cccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x3333000033330000
def s_17 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_17 : Nat := 0x1113000013330000
def ep_17 : Nat := 0x220000000000000000000000002000000200000000200000200000000000000000000001110000010000000
theorem epk_17 : ep_17 = edgePack 0x3333000033330000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f00000f0f00000
def s_18 : List Nat := [0x5050000050500000, 0x3030000030300000, 0xf0000000f00000, 0xf0f00000]
def g_18 : Nat := 0x1050000010700000
def ep_18 : Nat := 0x20000000000000000000000040000000600000000000000000000010000000102000001050000010400000
theorem epk_18 : ep_18 = edgePack 0xf0f00000f0f00000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f00000f0f00000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff000000ff0000
def s_19 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_19 : Nat := 0x570000007f0000
def ep_19 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000054000000400000
theorem epk_19 : ep_19 = edgePack 0xff000000ff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaaaaaa00000000
def s_20 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_20 : Nat := 0x2222a00000000
def ep_20 : Nat := 0x2228000000000002000800000000000200080000000000022220000000000000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaaaaaa00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc00000000
def s_21 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_21 : Nat := 0x444044c00000000
def ep_21 : Nat := 0x8000000000040004800000000040004080000000000000000000000000444044000000000
theorem epk_21 : ep_21 = edgePack 0xcccccccc00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0
def s_22 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_22 : Nat := 0x1070f0f0
def ep_22 : Nat := 0xe0800000000000600000000000000000000000000000102000000000000010400000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f00000000
def s_23 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_23 : Nat := 0x507070f00000000
def ep_23 : Nat := 0x208000000000002000800000000000000000000000000020200000000000504040000000000
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00000000
def s_24 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_24 : Nat := 0x57007f00000000
def ep_24 : Nat := 0x28000000000000000000000000000200080000000000020020000000000054004000000000
theorem epk_24 : ep_24 = edgePack 0xff00ff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff0000
def s_25 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_25 : Nat := 0x1f7f0000
def ep_25 : Nat := 0x600000000000000e08000000000000102000000000000010400000
theorem epk_25 : ep_25 = edgePack 0xffff0000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_25 : ∀ b ∈ bds_25, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff00000000
def s_26 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_26 : Nat := 0x377f00000000
def ep_26 : Nat := 0x4800000000000004080000000000003220000000000000044000000000
theorem epk_26 : ep_26 = edgePack 0xffff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff000000000000
def s_27 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_27 : Nat := 0x1557000000000000
def ep_27 : Nat := 0x42000000000000040200000000000010020000000000001554000000000000
theorem epk_27 : ep_27 = edgePack 0xffff000000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_27 : KnownBin bds_27 := by intro b hb; simp [bds_27] at hb
theorem sub_27 : ∀ b ∈ bds_27, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_27] at hb
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_27] at hb
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_27_2 (Nat.sub p 64)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 64 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 64 (dagTraceF m_27 s_27 5 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 64 (dagTraceF m_27 s_27 5 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 64 (dagTraceF m_27 s_27 5 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 64 (dagTraceF m_27 s_27 5 f_27) cur_27) i = true := nj_27_1
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x2222a0a2aaaaa
def ep_28 : Nat := 0xa288880000022280000a0800002000800200000000200080a08000000022220002000000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_8, s_8, 5, g_8), (m_20, s_20, 5, g_20), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_9
  · exact lb_10
  · exact lb_15
  · exact lb_11
  · exact lb_8
  · exact lb_20
  · exact lb_2
  · exact lb_4
  · exact lb_3
  · exact lb_1
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe087c1038206f44d5a57dba9d7d04d895f1202240440288010f060e440c47f0afa11ec23d41780af001d432e7157169564fcb9c4d284219dc02c0001 0x4b50202501f05c0494c1d13c068181c01404b4b04b432214f2114b1e1471b1430493f049330684f0684b06847068430483f0483d068350681f068170681304c5b04c534025f3e25b392573525304a4f04a430695f0695b06957069530494f0494d069450692f0692b06927069230485f0485d3405c0485b0485a04857058560485533054048530484f0484e0484d0483d2b03c0482f0382e0482d2a02c0482b0482a0482723026048251a024048230382207c5f07c5b07c5707c5303a5f03a5b03a5703a5303a4f03a4b03a4a03a4708a4603a430395f0395b0395a0395705956039530394f0494e0394b0394703943039420392f0392e0392d0785f0685b07857068530884f0684b08847068430382b0382a068290382703826038230382103817038161701505a5a05a5604a4e04a420394a089460685a078560382e0382d0381e038120381108c5f07c5b07c5708c5307a5f03a5b07a5703a5308a4f03a4b08a4703a430695f0695b0695a0695707956069530694f0694b06947069430392f0392e0692d069270692503923039220685f0685b0585a0685705856068530684f0484e0684b0684706843048420682717026068250381f0381e0381d04b40142300494005a6804a5015248132440394812144068481104407a6805a54091540785407b640593c07864058180381408a5804a50089440b04404b5c08b5408a54069240494004a5004a4c04a40068480b04405a6803a5805a5403958091540585408c5f07c5b07c57104530f25f07a5b05a5a07a5705a560e2530d24f04a4e08a4b08a470c24304a420795f0395b07957039530a14f0394b0894a0894708946039430692f0692e0692d0805f0685b0785a0785707856068530884f0684b08847068430382f0382e0382d0381f0381e0681b068190381303812068110393f0393b03937039330683f0683b06837068330381f0381b0381705b4f05b4b05b4705b430394f0394b03947039430393f0393b03937039330584f0584b05847058430683f0683b06837068330381f0381b0381a038170381604b4f04b4b04b4704b430394f0394b03947039430393f0393b03937039330684f0684b06847068430483f0483b04837048330381f0381b038170394f0394b03947039430684f0684b06847068430381f0381d0381b038170681507b4f07b4b07b4707b4307a4f07a4b07a4707a4308a3f08a3b08a3708a330394f0394b03947039430393f0393b0393703933039230684f0684b06847068430683f0683b0683706833068230381f0381b0381707c5f07c5b07c5707c5303a5f03a5b03a5703a5303a4f03a4b03a4703a430695f0695b06957069530694f0694b06947069430392f0392d0392b0392a0392703926069250385f0385d0605c0385b0385a03857058560385505054038530384f0484e0384d0404c0384b03847038450304403843038420383d0203c0382f0382e0382d0381f0681e0381dc034fbe34bbc347b7343b614fb414ba1147941439213f9013b8f1378d1338704f8504b84047820437903f6d03b41037190331801f1601b07017010130001f 15 32767 6 63 11 2047 20 1048575
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f4478228b1028613d31d4ae246e1b22974e9b04d026813409624b0258118a59a1c80d846c03601818c005080140000000000000 0x5864c4130383ca00d0382c120a3f0240e0805854c00f3d0340e0b2702416111f014c0940395013183c360ec5b06960e81b0486816190486016152f03c0e0b2602416152e03c260d0382c940905854b40f0382c700904954b84f0492412973824c1a4a3712416192c04c0e0f24034120a36024124fc4933120fc681f1a06c68171a04c4b4b12d0c594f1652c59471650c493f124cc584f1611c5843120fc681f1a06c68171a04caa5cc0940494cb84f0a9341a062d01412d2c4b432a93caa4b2a91caa43128cf214fc452ef147b050c493f124cca92f2a4aca9272a48c684f1a12c68471a10c483f1a07c681b1a05c681312d2c4b430e53c394b0e51c39430e4fc39331a13c684b1a11c6843120fc381f0e06c3817125204b509c941f05c12532513c1a061c014169685a56129384a42a457a815a9855a4152125384942124b8492d1213468450e0b438251a07468191a0546811 13 8191 5 31 11 2047 18 262143
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20d85ab7aa0a24a01a009659419409029009008c28448407a57817807427406e35c95c05c05a146a4223470f3026001 0x5f15cbc2a812530340c04814d849fac92f5123e5243b629f6452e88a3ce1438627b904bf1895e0127ba2462213c3425888470d0861a0c424178881f0d0362205c340987c58b64811c5301ca00494c0bad164d42c0ae0395009299488c2a92652240a64b9489402e3456460a84c14490024a64c13c9e2681a062500a4c23013499309002e2c4a2408c298175a271a84525c074a13457024a64b13c0d03124052300a05b5a0b6ad1c57a28a90483d07072120d41c188881d1102a1a0e4241885c5a0969b0c9001ca08484d0d072120c42e2d5c240b42bf5c56e80abc81538829a0e506109e8885f0d0b62215c34298484d0d0622207c340d888170d02616190242c07854640780e0b1481204924 12 4095 5 31 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0601f001800b433499904c806012f05780a855402a015009453848b445802c0140890448024010082181000800400200004000 0x8b6c04b6805b6404b607f2607e06c068600495c0494c089447c13c068187b01404c5b04c5304b5f04b5b04b5a04b5705b5604b5304b4f04b4e04b4d8115f8015b7d1577a1530494f0494d08945049430493f0493d0493b03939049370893504933039310885f0685b08857068530684904843048410881f0681b088170681305864078540382c770240585404c60753607406c058640585404a5c7224c06928711247002405a5a05a560684d0382d04829038250482106819068117825f7625b732576f2530695f0695b06957069530694d0692f0692b0692706923058560382e6e0260481e6924067124672446935404a4c681286612406828048246235861350 13 8191 6 63 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3ab9b33187e300c6018c031026200c2097736c2b554c96d1175a06a3b956f20ba917012c475490a901482a4533ab84da0475060b03a205080028000 0x9a3f09a3b09a3709a330393f0393b0393703933039237c03f7203b4b037380330982f0982b09827098230381f0381b03817038130393f0393b03937039330683f0683b06837068330381f0381b038170381303a550494e049420392e0392a03926039227b04e7104a49046370420382e0382a038260382205c58992404614c03940058549703c0382c1c024039450393f0393b03937039339b03f9a03b98037960330381f0381b038170381303a5503a4f03a4b03a4703a430494ea014c9f1449e13c0392e7a04f6f04b48047350430382f0382b0382703823068199d0189c0159501405b5a05b5603b4e03b4203939039310484e048420483e0483d0881a0b01604c5b04c5a07c5604c5304b5f04b5b04b5a04b5705b5604b5303b4f03b4e03b4d0795f0395b07957039530394903943039418805f0785b07857088530484f0484d42045048430483f0483d0483b06839048379303504833048310381f0881b0a0170381307a4f07a4b07a4707a430394f0394b03947039430393d039230784f0784b07847078430882f0882b08827088230381f0381b038170381303a5f03a5b03a5703a5303a4d059569113c0392e0785f0785b07857078530382f0382d0382b038270882503823068190881505c5a07b5a0795f0395b07957039530494d039310885f0785b07857088530884d068410883d0381f0881d0881b08817088150381303a4d03a450595a059560494e049420392a039260785a078560484e048420382e038220381e0381d04c5b04c5303a5f03a5b03a5703a5303a4f03a4d03a450395f0395b0395a0395705956039530394f0494e0394d0785f0785b07857078530484f048430382f0382b03827038230381f0381d0381b06819038178e0150381303811039490584505c5e05a528c2500394905859068510584504b5904b510585d0385905855038510781d0901507c6404c5805b6404b588935408b5504b498b155039498a1458813f0793b089370793306859058450883f0683b08837068330781f0681b080170681305b4b05b4705a4b08a3f08a3b08a3708a330594b059470793f0793b07937079330792f0792b07927079230684d05847058450683f0683b06837068330681f0681b068170681305c5b05c5705a5b05a5707a4f07a4b07a4707a430695d05957059550694f0694b06947069430692f0692b0692a0692707926069230585705856058550584f0484e0584b0584705843048420583d8603c0582f0382e0582b0582a0582707826058230382205c5f05c5e05c5d05b5f05b5b04b5905b5705b5304b5108b4d05b4b05b4705b450595f0795d0595b03959059570595505953039510794d0594b05947059450793f0793b07937079330584b05849068410883f0683b08837068330781f0681b0781a07817078160681304a4e04a420794a08946068550382d058290382505821068190681108a4f07a4b08a4707a43069550694f0694b06947069430692f0692b06927069230484e0382e830260581e04b5807b540495c0494c039480894403940 15 32767 6 63 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd7ba54d847600ce2b380c42adcda54a5ce7391cc07301c817105c407101c016b15ac06a05a806a01a026801a00641119e38384280430004 0x595b059570494f0494d07945049430493f0493d0493b03939049370793504933039310585b058570484f048430483f0483d0483b0683904837bf03504833048310781f0781b078170781304a4b0594b059470793d0792f0792b07927079230884d0584b05847058450882f0882b08827088230781f0781b078170781304c5dbd2500795d039510594b059470793d0885d068510884d0584b05847058450781f0781b078170781304b4e04b420494e04942bb03d0683913035068310781d1201504b4e04b42b913d0393913135039310484e048420881a1101604b4e0494f0494303939ba1350484f0484306839b80350781f0881b100170781304b4903959059450793f0393b07937039330785506849078458103f7803b5a037400330381f0781b078170381303a5d03a550595a059560494e049420392a039260585a058560382e038220381e0381d05c5b05c5703a5d03a5703a5503a4f03a4b03a4703a430395705956039550394f0494e0394b0394703943039420585b058578004f7604b570473e0430382f0382b03827038230381f0381d0381b0681903817b50150381303811b0230ae024ae234b034403a5403928af028ad02405854a9348a834003854a604ca50440382c05b4b05b4703a4bb323fb223bb1237ac2330394b03949039410793f0393b07937039338c04d0584b05847058457f03f7503b540373c033ab02faa02ba7027a40230381f0781b078170381303c5d03c5504b5904b51039590395105856058550584a058467e03e3b0320781a0781603c5f03c5e03c5d05b5f05b5b04b5905b5705b5304b5105b4b05b4705a52a32500394b03949039410793f0393b07937039330585fa205d0585b05859058570585505853068518b04d0584b05847058457d03f7303b50037390330381f0781b07817038130393f0393b03937039330483f0483b04837048330381f0381b03817038130381f0381b0381703813 14 16383 6 63 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x555920c 0x7954224d069242245069040f49c151422550692422450787c221b0885c1e1304d341f4507cf40f3907cd40f31059681656049381242048f8123d 9 511 4 15 9 511 18 262143
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_6 (Nat.sub p 192)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x304a280b4fbf06a02d2ef52800b47bb07b704d6e49edc035016860253ed40a8094ba447f488ee911bd6b44ad0515c8d2b41252233a405f480aea1a454340a404f4a132942252023a24a14417404a3ca94c952892a4f2540c4a8159607f2c0ee65204b037970792c0ce540a009439306a024fe449e0093b0126f1c0540499c6250882ab1051625aa4413f0109f0c0f00425808478304c0210de8afbd15b7e4c0fc1b1e8abbd93c7b028f454c041fb725f77048dc96dd1b03a06c6e4aee0931c092380246e4a6dc098041daea4f5d496ba91d99aa3312867488cc4917521ae92f5d256c2d6185a82e9275e2b8bc5517491a12405b4808457d61a82c15c422b6a3181552628a60524b8a49414520211574f26892d4124ae262404927894901240a21153452bc8c05114a92114d43480844f4041b8d25f3f0483496cf41a1d3603a2d8741b0692b9b24c362486c09069298d05c1a0a85853cb0a5982502c28e5a4f0b40a161431a078340b090af1215a274a048558949e121521a04c3653c6ca58fa501f0b83651c709e0e0141b2863409004198081f1704c0206c45240a2301148822510442204453084be1094c2127842430b0881053c24aa0405f0102e04170082a0104c02088040f004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 194 bds_28 (dagTraceF m_28 s_28 8 f_28) (cur_28 0) s_28 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 194 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 194 (dagTraceF m_28 s_28 8 f_28) cur_28) i = true := nj_28_6
theorem lb_28 : LowerBin m_28 s_28 g_28 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcccccccccccccccc
def s_29 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_29 : Nat := 0x444044c0c4ccccc
def ep_29 : Nat := 0x808c880000000080000c0800040004800400000040004080c08000000000000000000000444044000400000
theorem epk_29 : ep_29 = edgePack 0xcccccccccccccccc g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_9, s_9, 5, g_9), (m_16, s_16, 5, g_16), (m_21, s_21, 5, g_21), (m_0, s_0, 4, g_0), (m_6, s_6, 4, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_9
  · exact lb_16
  · exact lb_21
  · exact lb_0
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0c63c60c22a30a20a20a01a008108008008007c27c07a17057006e16e06c14734414404024003e13e03e028b033001 0x1daa1f2383c2700f140e12803c5e406ba64d6489aa9d3513668a12964252884a490b2b2165441c248383a1806c160781c0918250326b45cd581da703b4d2c472088c42c9c85931070940e1245023038411406c0e0d42c0f03812264a0485405826039350709434118581f038321a0602c100a22d114560769c0ed342124902410b29c1652478a1059411c2800e168602b0a04e0709a280f81c1c83832070620e8d01d1c071380a25020d28252d04a560c49c109281923022420747a164a42c90838319269708d1c2525bf23b74466d852d809daa133422460e12cd0239503f07076240dc1c198102f070461607c1c098001f 12 4095 5 31 11 2047 19 524287
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x841082104116f4dc1b0b60558a8150291520a40e69c03806c4d81b021640080100200400801001a603400000 0x3c241f34a132d0995be47be9298890840b43853d8250e10f28e35495c14ecca56e51af284253e129907084583a1c19160a870474279aa5aad21508cb32b59156c49f4c4cab25a2c2d160e87064582a1c11b9285692af2b56956b09f444cab25a1c21160e87064582a1c1190aa0706230294b4aa125095684aad394e98a54a51a22841c21160e87064582a1c11 11 2047 4 15 10 1023 17 131071
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0a85fb785d1741b26c1b0378d03400d 0x12c4c2422ac8355094b2128e42518cc1395e262640f41c1cca0350706318942322e463493808b2117a41a484a5e094b31c9482528c5250662b310546182e83859220aa0e144d82284b5a7c68412968252b3e23d52263044a530908803d0805a0e0a6001283821 10 1023 4 15 11 2047 19 524287
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_29_2 (Nat.sub p 64)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x25139964c2503502d2e1b498694a3349869421951861740b47804a60025028edda3d764a5e120760940a33728e1b94e6e518094b62969a13c625698956624f8093b56569725056559593e564b4093344d29124a44539114a4451919544605111420248cdb5d3c8e0f13836d44e25036d1408472cd68c2502cd58b239020fc545a2494091501515852411450851401a0c0505616100503e020dc134a0e4e0124e0a4a0124a049181242020bc001f 7 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 77 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 77 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 77 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_2
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f
def s_30 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_30 : Nat := 0x507070f0f0f0f0f
def ep_30 : Nat := 0xa08080000000208000000000002000800000000000000000000000000020200000000000504040000000000
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_23, s_23, 5, g_23), (m_4, s_4, 4, g_4)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_23
  · exact lb_4
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0f0f0f0f0
def s_31 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_31 : Nat := 0x105030701070f0f0
def ep_31 : Nat := 0x20c080000020200000e0800040004000600000000000000000000010003020102000001050004010400000
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0f0f0f0f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_11, s_11, 5, g_11), (m_22, s_22, 5, g_22), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_7, s_7, 4, g_7)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_11
  · exact lb_22
  · exact lb_18
  · exact lb_1
  · exact lb_7
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ac1ac0ac096b9609419407cc7c07c07a17a07a060d6006005e15e05e048b48048048048048048048042328d033001 0xf02842d28265a09958fa4e3a928e246369081e3d074c42c290b084ca382a5281d2230138984a2e1187842090f82432070b82c2a0b0981c22280f0a95a1650841320b4a8985a24158883e0c0c81c2e0b0a82c2607088581d1c940594a07488785a1a158603e040c81c2e0b0a82c2607088581d081501c2c060904b4a105281d220916824560e138304a0a1181042070b82c2a0b0981c2292d2e13470992dfa3b748cc1d4b6651d713f074ed1137074ccd12f0748cb04b200ec50330208c2c1b0704c001f 12 4095 5 31 10 1023 18 262143
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20a20a01a008ca8c08c08c08638608226306206206016004104004004003c23c03a13813613603602c5073041040002 0x3d020f8d284a5a1295be23d6c4b43929f04943921ec0a420210ed538238dc0e03c50d49403c5ee4d772359a8d576351d0d144a59129444a490e524393aa04d858591614458190e0471250c8d6b03560ed383b4dbc8e5b2310e52839499c51839419c4d83935160e45831160643811b0942b050940c2404090530394a9451a413e0e4c83835b516aa4560ed383b4d7492692410e56a81569c538394d9c4f839390e4c839311613858499810858418c1003a340e8e20038 12 4095 5 31 11 2047 18 262143
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2a1a81fb785d1741b26c1b0378d03400d 0x1300c2422ac8355094b2128e42518b213d072732c4d41c98ca0391e06318942322e463496a28b2117a41a484a5e094b31c9482528c5250882ba0e56550aa839516828a4c166182884b5a7c68412968252b3e23d4227a744b41c94c112507242240c6001486021 10 1023 4 15 11 2047 19 524287
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_31_2 (Nat.sub p 64)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x26030944d6503902d2e1b498694a334986942195d861440b47804960029028edda3d7a081d925760a40a3368d75ba386e0e1a3516a941a3450251d7b5a629417b565e8e4093f471695a50561411c56469051956464f9184248519213e46100093736d29003836938f02836928da4636908092f328e0b84e2e118084b22568a03c221688856220f8083b16168725016158583e16074083304d28114a04138104a0411818540609010420208c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 77 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 77 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 77 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xff00ff00ff00ff
def s_32 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_32 : Nat := 0x57007f007f00ff
def ep_32 : Nat := 0x28008000000028000000800000000000000000000200080008000000020020002000000054004000400000
theorem epk_32 : ep_32 = edgePack 0xff00ff00ff00ff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 7, g_12), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_13
  · exact lb_14
theorem sub_32 : ∀ b ∈ bds_32, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 7 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff00
def s_33 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_33 : Nat := 0x150037001f00ff00
def ep_33 : Nat := 0xa00c800000022000000e0000000000000000000040004000e00000010003200100000001500040010000000
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_33 : KnownBin bds_33 := by intro b hb; simp [bds_33] at hb
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_33] at hb
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_33] at hb
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40dc2dc0dc0d42d40d40d40d40d40d40d40d40d40d40bc6bc0bc0bc0bc0bc0bc0bc0bc0bc0a46068001 0xf2383a8d0d85c34150c14c2e500885c20150784c1c110682c18090385c0c150284c08110183c040d3234fc6d2f1347b6d0ed24fb292ec247a290e723f968ee42378e8ce214f8252df1477a50de13f764edd137664cd812f5a4ad51275248d304f4612d00473e10ce03f320ecb0372a0cca02f260ac90271608c501f1206c40170204c001f 12 4095 6 63 10 1023 18 262143
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9290909090909090909090666060525050424040323030302220201210100200 0x80d71fb5072571c1546e4f1b1346a061a014649318a445e5717154580f158305052139444a1312044449710a50 8 255 3 7 10 1023 18 262143
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b08680808080808080808056505042404032303022202020121010020000 0x3091c60234be271784d2e81c5c034ae49958912a89454124a605148092801c4f0349a25130492522c494508c09114112189e42134 8 255 3 7 11 2047 19 524287
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_33_3 (Nat.sub p 96)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xb4f02d2c0b47b88e2e234b84e2e134b80e2e03402d0c0a4f0292c0a47a49329244a44a29124a40a290240290e78389e0d00a3f984a26124028ee4c58931400a37028ce28488a110094f844f211340252dfb5c7ed4009470250c093f024ec093768571a154684f1a13468061a014024cd8a4c62910092f5c5717154024ad583c560c009270248d39484e510084f4813120440212d0a5c4294008470210cea383a8d0083f34170d054020ecb94c2e5000837020cc082f020ac0827181706054181306044180b060240208c081f0206c0817041701054041301044040f010340204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 101 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 101 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 101 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := nj_33_3
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffff0000ffff0000
def s_34 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_34 : Nat := 0x155700001f7f0000
def ep_34 : Nat := 0xa28000000000000000000000042000000600000040200000e08000010020000102000001554000010400000
theorem epk_34 : ep_34 = edgePack 0xffff0000ffff0000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 6, g_27), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_15, s_15, 5, g_15), (m_2, s_2, 4, g_2), (m_25, s_25, 5, g_25), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_15
  · exact lb_2
  · exact lb_25
  · exact lb_3
  · exact lb_7
theorem sub_34 : ∀ b ∈ bds_34, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x87030e021c0430285830a0614042418306f73d9d4b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x19130070d400695001a4e0181440604d0192440125701715408c9782025207c9281e2460228e808a360125781d15a06c558049520685381614201a4b80692d01a1585545f15116c5045712d14c06b5f012d7806b5b118d6806b5701ad5806b53012d4806b4f01ad3806b4b01ad1c06b430f4d0808a5f02295c08a4f02291c3b15f0e856c361570c454c2e14f0b052c2914709050c0693f00e4f40693b01a4e40693700e4d4069330544c40892b02249c0685602c5700814c0165200594401a5000a24c00e9b0122600445b0069600245300625c01a4b00681400ed500525c01a0500393401b17806c5d020d640d35102297408a5500e5740794901e5040892a01e4980385601a1180684401a0b803816012d100a15001a0500b45a02515804b5e020d6807356012d4806b4e01ad3408a4902290408a3d0228d4061490145040892a0224980685601a0b807c5f04d16c1045701f14c07b5f022d6c08b5701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f03c92c03a4703890c03a3f0228ec08a3a00e8dc08a360228cc0695f0125780695b01a56806957030558069530125480694f0105380694b01a51c0694301a5080693f01a4ec0693a01a4dc0893601a4cc0685601a0f80382600e05807c5e01f14808b4d022d1403a4d00e91408a3a00e8d80495e01e568079560125480394e00e5340893a0224d80685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4e00e92c03a4700e90c0224200e8fc03a3b0228e803a3700e8d803a3300e57c0395b00e55c0395300e53c0394b00e51c0394300e4fc0393b0224e80393700e4d80393301a1580382e00e07a4f34f938d2e3b3478c4d0e2f24f8a492e2024786890dfd23f7e48edf62377c08cded14f79852dc61476f050db413f6bc4edad13756c4cd5712f4484ad041273a848ce904f35c128cb0472901189303f2440dc5702f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa017f17e07076846806806805c65c058258054240a3e13e03453402c42c02a11e61a21a01811800a7081080080023001 0x694c8a8bd0914845a688b45094bd04969f92b04a520d49c1a93580a6aa1450725af84a41c92961210d0ac0ed71e1ac06b54076a00e4f11898068540f2981a52034a21d140728d8e118035b603b68076c8dcd801c9e2213007258844801d26202406a2b8d055198a6049480d28812501909a068140d488c0d401da62f3480d6880ed001d261f2405a2981a510c89006b5c566a0a8d0140a00393c3c2609c4f0c89827144504a89853034a4069442c280944d0340a0684444488848d0349206924 12 4095 5 31 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x98098098098098098082b5b45a05244a44a04a04a04244204014003e12c92c02822802610ec0c10c00c0063060060003 0x6125a5f2565e24e5d2420495e5c15a5b156049525a14e59142068568f45f8e45b8a4578545304a5e822567b24e7915f7815b741576f1536d14f6a14b68147621435812903925068560684e0681e5635806b54453400685406b4c05b4805b444134006b6c533605216c5116044240432404235004b4c4f34806b4404b404e2444d1484c144068444a138039344814c08b5d08b5506a5606a554924e412420392d47129039251d1210685606854068444434406a444314406b500395c40150 12 4095 5 31 11 2047 20 1048575
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03c0f02fdbc2c39d67094a5079de0781e078186601354c13040cf130cb12c0a1280910601004001 0x8145a7f45604b5e7e35a7d35604b526c149671410393d7c13903935591310685603a5c7a254068546123803a345c138079340681c60128039247746c764607526c03a645f128039240686c7315c721547114404938701340681403a4c6e2445e12803924068446c35c6b13406814661406925c651400685c03a446624c0683c6735c652545d23803a346414459138631340681c60350 10 1023 4 15 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x881e1048011fc17f01f817e01f417d01f406b48fec333081320007821a106801a006411414500140050014003860d04301012c0400100001 0xa04609f36c03b6803b6406b60991380393406b4c9814803944068349724803a440394c06814049249a3500681408b4d08b459b25a992569824e9724208a3e08a320495e9615a95156049520893a089360692e0692d068560683e05c5b05c5305b5f04b5e06b5b06b5a06b57a235605b5304b5205a5f08a5b08a5705a5308a4f08a4d08a4508a4306a3f06a3d06a3b06a3708a3506a330595fa115b9e157059539d14f9c1430693f0393d0693b94139069370393506933069310892f0892b0892708923068560682e08b4d05a5e05a5208a3a08a360495e0595a05956049520893a089360585605c5a04c5205a5f05a5b05a5705a5308a4d08a3d0595f0595b05957059530394d921410892f0892b08927089230585690254068548125c7e24c05a440684c8024c8d26c7f24c8c16c8b1600686c8934404a4c8824487148861440684404a34049347e359843510395d5c15903955831510685606846068440683e0681e80150 14 16383 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa562844a1026c6990a5c29606580940a44390064008f063c07e45f807e01f80791562158015c157015c05508f5817985c0083c0860008000 0x6a5908a5107a4d08a450395d0695a06956039550794a079460793eb91320792e089220385e0385d0384e04842bf03eb60320882a088260681e0681d0393406854b40440383405a340593407924bc05cae054ad02403934b204406854b104404b400484cb7024059340485c0383c038240382404a4e07a4205a3eb4232b314dae145b212d059250484e058420783eb10320382d0382505824aa01a0781606a58af25004a4cae244ad14405b5ebd35204b4e04b4205a4dbb245ba23d05a350795eb91520494e049420393d0393505934a912a07926b805e0685a06856b60520484e0584d0484c0584a05846b5045b0044048420383e0383da602aac026aa0440484ca704408a5e08a5207a4d08a450695a069560794a079460793ea91320392d039250885e0685a06856088520484e0784a0784604842a803ea6032038260382505a4f06a4b05a47c924304a3f05a3b05a3704a330894f0694b06947089430493fc813d0893bc7137c213504933c012f0592b05927089230784f0684b06847be0430483f0783b07837048330782f0582b05827ab0230781fa501b078170881306c5e05c5d05b4905b4108a5d08a5508a3d05a350395d9615903955a315105846068440682e9b24803a440694c9614807944069409a14803944 14 16383 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa815502aa0518fa301401a35340598080ef49de037526d06d905b00b6006b04d50592624f649807e54bd010db21023f0c7c08ec30b4a160000b0000 0x7a5a07a5607a4ede24203a3d03a350495e0795a0795604952dd14edc14203936039350785603a350495e07956da14e0792e0785605a4f05a4b05a4705a4304a3f04a3b04a3704a330694f0694b06947069430493f0493d0493b0493708935049330592f0592b05927059230684f0684b06847068430483f0483b04837048330582f0582b05827058230781f0781b078170781304b4f05b4b05b4704b4304a4fe824be724704a43e523f05a3b05a37e32330494f0794b07947049430793f0593b05937df1330792fdb12b07927d9123d804605c5a05c5605b4e06b4d05a4908a4108a3d08a3505949d21410393dd613903935ce1310585605836048340682e07a5a07a5607a4ed124207a3e08a320395ed414ece1420893a089360692e0692d068560683e03826068160481403a4403944068140681404844cf1340481405934d246003a6cd126005a44d016c0696806964ce1600495ccd1540681c0681405b5f06b5b06b5905b5706b53d535104b4f05b4b05b4704b4306a5f08a5d06a5b06a5706a5506a5304a4f08a4d08a4b08a4708a4504a4308a3f05a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0593b05937cc1330792f0892b07927089230485e0484e0683e058360682e068260681e0681606b5a05b5605b4a05b4604a4205a3e06a3d06959089510594d0894505939089310892d0892505839bd0310382dca02903825b602104b4f08b4e04b4d05a4f05a4b05a4705a4304a3f04a3b04a3704a330894f069470493704936089350592f059270784f0684b06847078430483f0483b04837048330582f0582b05827058230781b0781706c5505a5905a5104a3d05a3905a3504a310495e0495d0894e089420493e0493d0493c049320592a059260385d0785903855078510483d0783907835048310781d078150592405b5405934049240782407954079240482406b4708b4305a4fc624b05a47c524305a3f06a3b05a3708a330494f0494e0494d0893f0893e06937089320892f0592a05927059260784fc404b07847c30430783f0683b06837088330782f0582b05827bb0230781d0881b078170781506b5a05b5605b4a05b4608a5e06a5a06a5608a5204a4e05a4a05a4604a420895e089520594d0894505839ba0310382dc102903825a6021 15 32767 6 63 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd03244c903105c10f040af4abc0af02b81ae02b80ae02b80ae027909e027809e0231272690713920a50290070d1c0058615045401404014 0x3b447f1223c8571e024803b547e1223c4571dc278ec12c0251a00e4d00d068f43597d1a881ed35f268a0395d03cac80e5540f2a20794903ca080e4940d0ba0685503c2681e1280f08c08845044223d8541ee8b4f5456025af3d0d69e66ac04b52790a4bc4505e0272ec1316d02d0221581109a088450341e81a0d40f4b403a5601d273b89080746a0495e03cad01e558092a4ed14e760a100e4d40f0b4078560441680e0940d03a0681503e2fc0d16dfe8ae07c5301d2f81e96c074ae07a5301d27bf492c0748efb24301d1a812579f02acef14e7589701e17db20b4088570442b02213c1108e0882f01c1381a054096be04b5b025ab812d4c0969e04b4b02da4812d1c0968604b410252f812974094b604a570452a81294c0949e04a4d0252581291c1148a04a4302d1f8168ec0b46e05a33024af81256c092ae04953024a780e5340929607949024a380e514092860494102c9f8164ec0b26e0593303c9781e4ac0f24e079230242b012119b008804b5e02da30129580b49c0793503c9480e494090ac05b5902da8812978094ba04a4e025210168e80b46c0395d03cac80e5540f2a20792d03c928121181108805c5a02e2b012d780b6b405b56025a9016525c42820393d7309c80e4d5b8262058560252f0169580b49ce412901c9281615807488e103c0262f013149c469a05b450252f0129480749a03a4502d223788e80f46c0495e02cad016558092a40394e01ca6b704e9c026c05856 14 16383 6 63 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207c41f103b44ed03b01eb07ac0e90ba40e80768ea3de4529006400891e20188022008022000800200068612200cf024309001830600006 0x47c5322e2991825c8f12a47451238278a70448b89a45c5322a25915134024af46856a322ac04952768a74605361a26d16135780974504b5b80b4a60560340e81a0540f8bf5645ba922b81f14c0f6bf51357a81a7d3cd1c074be07a5ba712d00e95e904ac07a5301d27d1893a8a49603a47a2121cf49080747a03a3701d1a81e57c092bd3b15b9c0ad4d855e642ac07953024a94c053e4c29d2214b900a3c6c50e262840393701c9b00e4d40f0bedb05a0442ba941581109e088470441b8220bc1105a038270441282207c0d03a088170340a81f1780f8a51034d861a28129780f4b407a560252900e9380749aec23a8691b00e5340728a0785a03c2b01a0b40d04a03944881a800ed31d868109150878a400e510110780683c01dae434d42186800395c858a8420500110b80883c03e2f01f148076bc04b5201da680ed140f4b407a5684926c209140747cee23d03cad01e5580729c0394d01c9f41c4f40f0b40785601c1f00e0c80d03a0681503da781ed2c0f68e07b430352781a92c0d49406a4703d2301a90c0d47e06a3b0351b81a8cc0f29e079470449f8224dc0d25e0692701c2780e12c0708e0384301c1f80e0ec0706e0383301c1380e08c070360381703e2f81f16c0f8ae07c5301daf80ed78076b607b5a01dab80ed58076a604b5201da780ed380769603b4701da1c44d080f4be07a5a03d2b81e95a1c49f0a24701d1f80e8f9d647a0395f01cad81e568072ae0395601ca980e53c0729c0394b01ca380e50e0c2840392b01c9480e4840f0be0785a03c2b81e1581109e0884701c1f80e0f80d07b0503c01c1b80e0d4070640882701c0f8220740702e038157b8ae3d05300b28902234024ae3d8530074d901260800b6012571f22a8f514c 14 16383 6 63 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0a34a209669609607ae7816c66c06a16a04724603e43c13c03a13a03a03a03a03a0381152121120120085080004000 0x7c5e03e2950cd368468a04a5e025294c49364248a03a3601d1ad0456a802ac0394e01ca6cfc4f67c26ade05a5482b01a0740d02a07a6c9a93200e9100f2893c13c0249600e8f40746a079569a8aace853a342840793603c9a81e4ba7225a0785a03c2b01a0740d02a03a3401d324dc960092d93515803ca800e4d0072693545e03e2ecb0d66686a203a5d01d2a81e9366648a0395d01caa81e5240f2820392d01c9281a1740d0aa0784a03c234c494007499251588c0a8012d125c2a11713497a2d4b5158096bd2c35a959ab012d49d869d1834d95126ca49140747a03a35940a4c9c505ba0b4a80560341e81a0d63e2892525c920a248c4f1d82580881401d2e484901da2b91e140 12 4095 5 31 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc13f00fa0b03aac526148d2dc1d68219c167019c061195ca51192873848dc13700dc02e24b801d447010c40204021808002000800008000 0xaf9aa0145712e27806824ae9aa01a0700f8bc05c5b02e2981f1480b6bfa835bd19ab816d4f4469f9f34dce9a2e6cd0c074be05a5e03d2d80e95c0b4a605a5201d2780e9340748b9724401d1fd108ee7a47403a378311b3ec8cc0b2be0495ecb0ade4c56b242af8d15602ca98125480729e0394e01ca6e204ff062771313abe09bdc04dac22660585f6f82d33015d560ac9c04f3101f8900dc1c05e03827af00f81a076b802e0681503e2f01f1680f8ac07c52025af01ed680f6ac04b5201ca680e5240728a0394101c9e80e4d40f0b407856044268221140d07a0683503da781ed2c0f68e07b4301ca780e52c0728e0394301c9f80e4ec0726e0393303c2781e1280f08e078460441f8220dc0703e0381702d2300e53c072960394701ca181613c0b0940584702c2300e07c0702e07c5f03e2d81f15c0f8a607b560252f01e95ab449d5924cac12200e57c072b60395701ca980e53c072960394701ca180e4e40724a0785f03c2d01e15c0f0ac0884f0442381a0940703e0381703d2e00e932824812f15c960a60165200b2891a1409712600e9b2aa4c007a4caa0b654c5825a29803a6c9e13000e5b00f2d003964024b0012572662a8039340442a50c9423849003a44950ae00e531d828003a5c91928508900072b8ec150948a6022170094bc07a5d9b92a8129480746c03a3501cab00e5540f29d4114203c9e81e4d40925a0492503c2d01e1580d03a0681502c9a5308ea9646c0494e024a10164d80724c0392503c2501e118078bc07c5d01daf00ed64076a54d351a51a800e57a922ba0494e024a100e4980724a0685d01c2a81e1280f08c0392403e2d01f158076b407b56771a700ed34092bc0495201c9b51c4d40724c0392503c2d01e1580707a068359412e490511dc278ec12c01dae00ed50076892725c8e8a23b0480076a0aa044 14 16383 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c17c87a17437407407406c46a16a06a06a06623973802e52a22a02242012001e11a21a0181180161122028020001 0x5f8510078b98235cbf92a00e9127c47116138b58985f41300d05803b500342e2b8112f06a004a50bb8a82b41122a271720540341e012d7af66b57a356025a900ed38076857925abb12b5d493ae84851623e7611ec744a5f8242e005a5602b5cc0f80d07a0683c0341adc40c8c805a25025b691a016572d42a96f14cb280a5a4512c80296d244b40aa5b04f2c602969124b489a5a8912d026964124b209a594912c62696e354b59220165b2ce2c8f115cb309e3b04b2c40296014c 12 4095 5 31 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xab026d09a065068a2a2808419ad9641d8c162052d741290013f04f033a08565150054015004c20c1c3000b04281090410504001000400004 0x131480b6b405b56ce1a68169780b4a403a4da111d4208d80b2b405956cf0a68161680b0ac0681d0340a80e913386b96623801d1a5d0511d827003934025a7012d080b29405946c089ee284d71625b8012502c250161180969c04b42c091ee648d40b09405846025a101693c0b49605a4702d21e688f40b29e0594b02ca501651c0b28c05943cc09ee244bf0c2577f127b709181613c0b0940584702c231940bc5004f5f01fae80b816d500b4d99126401d2e01e5700b2780492c01d2201a0f0098bc04c52ca9a6816d14094bc04a5201d2680e9140b4894123a03d1b01655b222aa0594e03ca6c684eb2826c0592e02c968161680b0ac0681d0340a80f1800f8a003a6c02d28016910092d99115802ca800e5316a0a805a445982a0168d00b2680792401c9a2c8113228bc05c5d025af00ed640f6a403b5101da8012d380b69204b4202da0e40976f44aa05a4dc7922e388f40b46a0495e01cae80e5540b2a40494e03ca48125080b2820393d01c9a8164d280254079260342e81a1540b09a0584a02c23334115600898b34cc5126631170076b9892549f92400e8d30a2910d134c38a65b04d22a26986354c29264589124e2b98413cc09a6600932da2417e03c 14 16383 6 63 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf26ac26884888008506850082858280828077965c375c00560c4e104512361e2d911e9e1e011e001e001d81190917041602158114820d8e0b050a810a800015 0x25a7812d2c0968e04b4301d2781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0593e02c9d80e4dc0b2660593201c9781e4ac0724e07923024278121280908e0484602c1f8160df8205fbf02703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252381290c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0593b01c9b8164cc0725e0792b01c9381e48c0709e04847024218160fc0b0760583702c1981a0bc0d056068270341181a07c0702e068130262f81316c098ae04c53025af812d6c096ae04b5302da7816d2c0b68e05b4301d2f80e974094b604a5a01d2b812958074aa03a4f02d2701692c0748e05a4302d2100e8fc0f47603a3703d1980e57c072bc0395d024a78165380929bc514c024a581251c0928bc4144024a18125080927e0493de189e0124ec0927404937e109b0124d77c268049330249781e4b80925a0485f0242d01215c090ac0584f02c239bc0fc6206e0782f01c1381207c0903a0481a0240b8120580d02bbd014ce22e3b0d2007681b7244dd89c00e4d36c68803a4c769226e44a00724804c5e03e2d01f158098a407b5a03dab3b0d25da68207a5a03d2b00e9380749bb723edb11900e4e4072620392d01c9281e1680f0ac0684d0342281716c0f8b407c5602e2980ed7c096bc03b5b01dad00ed5c0f6ac03b5301da900ed3f6069c03b4d02d2f81e96c0f4ae05a53dd127ee090c0747e03a3d01d1d80e8df6a46a03a3301caf80e578072b60395701ca9816548072920394301ca080e4bc072574612a01c9380e498072460585f03c2d01e15c0f0ac9d04f01c1f80e0f40706e06835368178b809c0703e038170262f0131480b4b405a5601d2680e9140b2adb3146ce0970161680b0ac06815025af016d680b6ac04b5202d2d0169580b2b4059567609cbc04c648252fe12102c2d0161580d07a0683502e29670d34074bc05a5201d26bb88e80746c0495e02cad016558092a40394d7609d4344d80b0b4058560340e81a0540b8a405b5f02dad816d5c0b6a7b234d01d2f81696c0b4b403a5702d2b01694c0749a03a3fa291d80e8ddfa4660495e02cab6c44db6025c0585f02c2d01615c0b0ac6a03f1601b83c0bc0704e0681502e2d012d780b6b405b56025a9016568072ac03941cd0a000e4f40726a0392d01c928161680b0ac0683d0341a817168098a405b5a02d2f81696c0b4ae05a53d712680e57c072b60595a01cab80e558072a60394d01c98e5c4c00725e0392b01c9380e48c0b0be0585a02c2b8161580d09a6802f1481380e07c0702e03a4403416017153586b805a5403d226ac8e00746979144d509c6a44d00968803a4401ca25e04d009469771345e0220124d00d029a746002da200e9b34c4c005a4403d1a6945b2342d17a164d20b00125731e2a9761345d82a610920074880394c760a05d44d00748804c5e026290169780b4a403a4dd09256809180748a03a44a191d4248db2a2b58e15601ca680e5171827b821357102d2e81580d03a06815 16 65535 7 127 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x850285008481848084018106800280006c286c006410630263006281628062015e085e005b855b805b805b805b015787364325221a161014011e010001000002 0xee92276c093ba469db234ef1a2012973b84a9c912801c927680913427003934025a781ed2c0f68e04b430252781e92c0f48e04a43f111ff848efbe46fd923301ca780e538072960394701ca18125080727e0393b02c9d00e4dc0726c0393301c9780e4ae942540392701c9300e48c0909e0784a03c2381e11bb007fd70373b0178e009c0703e0381703e2d01f15baa693d134103d2d01e9580748c03a4501ca680e5140725a0392503c2d01e1580d09a06845e80a400e51007269d0350e9a30748db0076d003b64e89b00165239e27003934e69a201297007489c912801c92724d43988c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daf80ed7bca6b803b5b01dac80ed5c076a603b52f19a8f58d400969e05b4b02da3812d0c074bfd425d01d2d80e95c074aa03a530252781e92c0f48e04a43e711f8168ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393b02c9d00e4dc0726c0393301c9780e4ae902540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1193c07e058373a0178d809c0703e03817025a7812d2c0968e03b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0728e0494301c9f8164ec0726e0593301c9781e4ac0724e07923024278121280908e0484602c1f8160dce605e3502703c0f80e05c0949e04a4b0252381290c0729e0494b024a500e51c0928c0494301c9781e4ac0724e07923024278121280908e04846390178d009c0f03e03817025a7812d2c0968e04b4301ca781252c0728e0494301c9f8164ec0726e05933024278121280908e0484602c1f8160dc0f03e0381701daf00ed480b69c05b420252f012968094ac04a5202d270169280b48c05a420251f0128f4092b40495602ca70165080f2720793101c9681e4a40724a079210242d0121580d07a06835388168c809407279c0130 16 65535 7 127 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf885e1aeda8ed58ad00bc712c00eb614a89ba7829f11978f97808f9085157a1667264740468146804288428042804084213f1714158304a20382020302000004 0x450921ff2444a85700394c5d44d005c5b86516a1345601714c05b5f012d7a1235b83cd6a0d357828d5805b53012d4805a5f81c95c0595f7a856dce15701654dba14f6c8525a214367c5060613f00e4f60413b8084e60113700e4d5fe13344c4c55012b43849c0585f394168088573001580884f022134088450220fc0683d0220dc0683502209c0881f02205c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05a4600e53c0394b00e51c0394301613c0584a01611c0584600e07c03817016d5804a5e0169580595f01656c0595701654dfc1297ec4a0039257e84900585f016168058570161580682502207c0881701697805a5248c8e90b2360125780595a016558049523b04e90d1360161680585601a07406815016d3c05b4b016d2805b47016d1805b4301653c0594701a4fc0693701613c0584b01611c0584301a0fc0683b01a0dc0683302206c0881701716804c52016d6805a5f01696805a57016959f324d01657c0595b01655c0595300e535f81416744c54f12b42849c0585f016168058570161580684d7dc1300883d02209c0881f02205c0493401a05005b59016d4405b49016d040395d7a0564039557d45440594d7285140685d01a1540584d016128058460221140884401716804b5e016d6805b56012d499c14100e4f4f013900e4d4ec131016168058560221340683d01a0d5e925a720959b924e5989080495e7a0569f2156012548ed14e3b0508e405a0221580882d0220940681d01a05405c5b01714c04a5e7d0959f324e01657de715b71c55c059536e053d9b1437c44a40392501617ce305a02215c0885602213c0682502207c0881701316404c51016d6405b5100e97803a5d01293804a420168e805a3600e574039550125280394600e4f80593200e4b40392501a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0494f01252c0494701250c0693f01a4ec0693701a4cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed2c05b4900ed1c03b4300ed0404a5f01296c04a5701294c03a4f00e93403a4b00e91def24500e90c05a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4f80393b00e4dc039330164c80392f00e4ac0392700e48c0485f012168048570121580384f00e1340384a00e11c0384601a115ee0440160fc058371e40bc3b02700e07c0381701249005a587b092003a446545400794c7ac52007944468501e923800e8d1e813801e4d004c5f01716c05c5701314c04b5f01ed6c07b57012d4dea34f016d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c05a4b01692803a4701691807a4300e8fc07a3b5388e803a3701e8d807a3300e55c0395600e5540794f01e5380594b01651c0794364c5080793f01e4ed3813a01e4dc0793601e4cc0492f0124b80492d01217c0785a01e15c0785628413c058471e00fc3a03701e0bc0382701e07c0681d01e05c0681501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058461dc0bc3902700e07c0381700ed01cd24001a0f004c5e01716805c5601314805b5a016d5803b4e00ed35d324d01692405a45730905d123d7908d40395e0125480394d00e5240594800e5140394400e5040393d00e4d80393500e4d14d12a00e4980585a016158a004d0161140683d01a0d5d013800e4d14c1380164a0039247788c00394452c4a1e004c 16 65535 7 127 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05de529eb21771fb0c1840bc35e02f0159096b462a30118070e3801a10d0068026713009804061a30c845482a00580090040001 0x4a4601253c0494b01251c0494301213c0484a01211c0484601e07c07817012d3c04b4b012d1c04b4301253c0494b01251c049430164fc0593b0164dc0593301213c0484a01211c048460160fc0583701e07c07817012d3c04b4b012d1c04b430129180394f00e52c0394700e50c0393f00e4ec0393700e4cc0484f012128048470121180583f0160dc0381f00e05c04b4f012d2c04b47012d0c0494f01251c049430164fc0593b0164dc0593301213c0484b01211c048430160fc0583b0160dc0583301a07c0681b01a05c0681301317c04c5b01315c04c53012d5804a5e01693a1f24c8789100495f01256c0495701254c0594f01652c0594701650c079298744a0039258704900485f012168048570121580584f01611c0682586c0900781f01e05c04c5e0171760e45501314804b4d012d1405a3a0168d80394d00e514059396544c40585a0161580683d0160d403a4c00e91007944012d3804b4200e4f4079358584b615125016128058460171761835d012d3804b4285c5461415000e4f40393501a1740584a01611805c6c8311920935c012d3005a34016d5a0c355016d3a1134d0168d805a3500e4f61013900e4d51a1310161680585601a0f40683583916004b6c830d6005b5083117805c5d016d2405b410169360824500e575eb15900e5560b15101a174068550161280584682518005b68012d8004b5c820d5008854440d70ec34c6dc8d20514800e510088348004d1a12508149311424000e511ec25a73c959bb24e6109091c23a43c8d80495e7ac56a03156012548ec12e4504b4e605a3041580681d01a054f034c6805400393c7fc4c20013c 13 8191 5 31 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x910191008b5783de800f791c7900790078c1715e6ada635e5bde4c7e44de373732d132c02ed02ec02a52235c220520c520c01bd41a4618c618c0131705380014 0xa14c012d0804a4f01692c05a4701290e1423d01253c0594b01651c0494301e4f64812f91c4ae451278fc48c0484f016128058470161188b02f14409e3e01f8f405c05c5d012d0a4c25d01293c05a4b01691c04a4384c8f40395d92c572491518f05400494f01652c0594701250c0793d01e4bd5212b01e49cff12301a1740484f016128058470161188a02f14009c1001f01e05c04b4b012d0c0494f01252c0494701250c0593f0164cc0484f012128048470121180583f01e07c0781701316804c56016d3805b4201297804a5a01295804a5201693805a420128f804a3d0165240794100e4f40793900e4d40793101e4b40792901e494079210121680485601a0f4068352240b44e0258dcd0004b4b012d2804b46012d0c04a4b01291c04a430168fc05a3301253c0494b01251c049430164fc059390164cc0793101e4bc0792b01e49c0792301213c0484a01211c048460160fe3802f8d809c0781f01e05c04b4b012d0c04a4f01292c04a4701290c05a3f0168cc0494f01252c049470164fc0593301e4bc0792b01e49c0792301213c0484a01211c048460160fc8702f13409c0781f01e05c04b4b012d2804b46012d0c03a4b00e91c03a4300e8fc03a3900e8cc03a3101253c0494b01251c049430164fc0593300e4bc0392b00e49c0392301213c0484a01211c048460160fc0382f00e09c8601f13005c04b4b012d0c04a4701290c05a3f0168cc0494f01252c0494701250c0593f0164cc0692f01a4ac0692701a48c0484f01212c0484701210c0583f0160cc0682f01a0ac0682701a08c0781f01e06c0781701e04c04c5b01316804c56012d3c05b4e012d3404a5f01296c04a5701294c05a4f01690c04a3f0128f404a3b0128ea3a2380128dc04a368e48d6352340128cc0495f01256c0495701254c0594f0165240594301e5040493f00e4f40493b0124e8079398d04e0049370124d8039358cc4d0049330124c40792f01e4ac0792701e48c0485f012168048570121580584f0120fc0483d0120e8048370120d8068358c80d08502f12c09c0781f01e05c04b47012d0c04a4f01292c04a4701290c05a3f0168ec05a370168cc0494f01251c0693f01a4dc0592f01649c0484f01212c0484701210c0683f01a0ec0683701a0cc0582f0160ac0582701608c0781b01e05c04b5f012d6c04b57012d4c04b4f012d2c05b49012d1c04b43012d0404a5a01295c04a5601291c04a468b891405a3f0168dc0495f01256c0495701254c0494f00e5340494b01e5240494700e514049430125040593f0164ec059370164cc0792b01e49c0485f0121740485a01215c04856022154c805401213c0484d01212804847012118068458c01100583f0160dc0882701e07c07817016d6405b5101297804a4e0168d80395d01e5640395501e5440792501a174068550121340484a0121180884502211005c5a01715805b5a016d58059496b05040393d8b44e4039356a84c40585a0161580884d0161140683d01a0d407a5a01e95807a4e6ac90803a3500e5780795a01e558039528ac539aa14200e4d40785a01e1580882d01e0940681d01a05404c5f01716c05c5701314c04b5e016d1a2e2568b09380495f01e56c0795701254c0794f01652c059476a050c079358a84a40392501217ce805a02215c0885602213c0584701a0940881f01e05c05c6c845182083540168d0c60548451a005c6401691004a3431415005c5a01715805b4e844d360924d01691404a3d0168d804a350128d00594969c5040393d8984e4039356904c40585a0161580683d01a0d407a6c4e4980039644cc550079343101513926801e99007a3400e5b00493430c15007a5a01e95807a4e69890803a3d4f08e807a3600e8d40395e00e54a2214e6905080393d0124e80493601e4d40493401e4b93912d01e1680785601a07406815016d7e2835b83cd6405b5789cd4e25351012d3c05b4b016d1c04b4301297c04a5e01297404a4f01293804a4281c8fc05a3a0168dc05a3601e57c0395d89056d3815901e55c0395588c54e2115101253c0794b01e51c0494301e4fc0593b0164dda313301e4b55112b01e49c0792502217c0685d02215c0685501213c0884d39c1280884731c118088453081100883f0160dc0882702207c07817012d3c04b4b012d1c04b4301253c0494b01251c049430164fc0593b0164dc0593301213c0484a01211c048460160fc0583701e07c07817 16 65535 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x2cd09c5e01c4bd52c03f30ad429084190e083410d0024407081c006041800504005 0x4c5e01314804b5a01297804a5200e5340794900e5140794101e4c40792d01e4940485a0121580684d01a11404b4f012d1c04b4301253c0494b01251c0494301a4fc0693b01a4dc0693301213c0484b01211c0484301a0fc0683b01a0dc0683301e07c0781b01e05c0781301317804b5a01297c04a5b01295c04a539449140495f01256c0495701254c0794900e5140793101e4bc0792b01e49c0792301217c0485a01215c0485601a1165004423c0bc5502701e07c0781701317804c5301314804b4f012d3804b4d01297c05a5b01695c04a5301693e1924d01691405a430168fe0f23d0168ec05a370168d405a3301257c0595b01655c0495301653c0794d016514059430164fc0393d0164ec059390164dc039350164cd9313101e4bd5612b01e49d0312301217c0585a01615c0585601613c0583f01a0f4058370160d48e02f15009c1301f01e05c05c5d01715405a4a0169180395d9345640395554c5440685d01a1540584a01611803b4f00ed2c03b4700ed0c0394f00e52c0394700e50c0493f0164ec059370124cc0384f00e11c0483f0160e8058370160d88c01f14805d0212001a0f004c5285cd3404a5e01696805a5601294803a4d01e93007a3e5548e807a364048c80395e0165680595600e5480394d54c4ea4a136016168058560480b40782501a07406815858d3007a4c4b853003b4c854932441209180f2431449040524312490449244234012572421543d853240014 14 16383 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_18 (Nat.sub p 576)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x25048b28044005a7802d2e4d2b31e25d8f0ae4944da3c2a31e92f8f495c8c0f23d24f2023490c9248055241249200148f491c7a07e3d02f1e150005a3c648e23246b1b02f8dda046c09e32469191388c89a4640d0016871804400527c5495a2d2731524e8aca74544a40149710b5b885a9c4c4e6216a31095b884a9c4453a212a200a4786d264369121b2510d92486c1200290dfe8b50a35d850a8c2a4b61524b0a1507fa2b3fcd6e1069b081397f9ad41d161fe6af05c5e82ca8bfcd5a088c1043547f92bbfc4fe05498ff13b80cab3fc4e5fe26f0013c7fd223fc4cc0147efd1297e8943f449001476fb9417dc260028ddf52a2f8a567c5273e4559f125200a337b922bdc1100129ef5a487aca43ced3de8470f413879da180252dc76b8f223571da8bae8fdd7476f004c75d1bbb4d11dd468ed25476d1a3b4091d7466eb83f75c1bb8ed41d5692e3a5d73e3039edb1cf6c0e835073c9c38e8fdcd688e446072136390951c96a0e412871d1980251dbd298de9446f49e37a4d9bf05ee01306fc13b7a4d1bd028009436ec9c36a93db9250daa436d91f36c8c9b546a0093f6cca3360d35b026cd812e0049db5c9340126ed4b5c6a51c3524e1a9268ae35b69230348981a42d8d2160571abab8d3da0494d0246571a6b3c5355c68ace35c571a1b308f59946acc13d571222b856d9469aca136570ad2b855d8e8bcc725d63922b1c8f55c2acc4c5c629a6314931894a8ae13f61ca6308d5184498c213c5709dafad7180698c024c5f52a2fc5117d098ae1375c5ad2e2d59714b4bbb505dca82e29597149cb8a425c41f2e415171064ae1365bca62c4d516c488b613c589222d091169268b4134588b22c44f163488b213458c9a2c40515c266b014c57daa2b807d5d6a8ae01700499ab093958498ac24400497a2716d534c0a996c54cb022715d136ae89b4f44da3a26969496a2a5a3a52d1b292d41492ba89a5651c9aa269391349689a434f9a6a7cd153e2b49f1564f89ea7c4d5134849e13c44cada725393925a8995a4dd2c22655d338bc99b514cd22a26559314a08994f49e2d25c541278ac93b5a49dab24e9352748a9394949ca0a26539234b89194448c9e22652d214808994747ca62389511c2888e13c44ca1a28569142ac8a14d45ca62284d5152688a12d44ca10024ad0568487b5043ca420a93d0b6a085b4042ca820a91d0749a83a4541c9ea0a50905078009273ae2da048d1004c08016c3ae2b9fc910eb4967e2443ad219f2d44f968a759563c22d1ec540f08ac7835a3c1ab1e0524f0282781393aca71d8908ec29c761423ac9700248c0109e6c24b361239cc4e4d847e72129361199c0d34e107870136360999b8908dc29c6e142360959b4538d82466c046004251ac4e4cc6a26a14e330a899b180cd4c06696c33c9a19a580cd2a866133004239940a4a54865293d2949b98692cc34866184b30c2194a4d4c10525292f2fc1f14a10cac6a45e05c2b1229588f4ac2a45605e2dc12158148ac08a58a322c4a69624b4b1064560442b52815a910ad2885602629411954110a62645303e29c2214c0c8a50360084628ca8928d58942b64fc6027db612855c9429e4a1432552d134d40954ac4aa4e2552112a568952ac4a1390041f9245040106e482541622f8b116c8b4d84596c22cb00b115c8668843244218a410c510588a641b5120ca88b09587c8b4401501f22b0f8d687c6ac3e139161270f4950582be2c15b1d6360eb180754d82c1571c0ae0e05507028838134160a98dc9105829e35b5c1ac9a0b052c694b82c14718dae0cc930634a83194418c9a0b050c594b4303501652b0b2938594842c95a164ab0b2538592842c129004178acd60158be0ac5b145b00a25b0512c00ac57131a40989104c29026144056298944e04749c2414c11c9482ad683e8bc21b4410ca207d1483e4b4201500f92b07c4a4156841e358054af82a56c378d81bc600ddb002a55c322b8191540c8a60644d0152a617b500bda402a53c2d2980a94b0a9a8054d001528e12a5409ca204a530252680a9430592f042910214680b2520592502c918162b40e350058ab02c538174880c13405caa02c50815262008270122d822980112d8024570112580890c0d6a2021560162d014540058ac02b5a015ab00a524052820214e0040f8049080102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 594 bds_34 (dagTraceF m_34 s_34 8 f_34) (cur_34 0) s_34 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 594 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 594 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := nj_34_18
theorem lb_34 : LowerBin m_34 s_34 g_34 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1557377f00000000
def ep_35 : Nat := 0x2228000000000042004800000000040204080000000010023220000000001554044000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 6, g_27), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_20, s_20, 5, g_20), (m_4, s_4, 4, g_4), (m_26, s_26, 5, g_26), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_21
  · exact lb_23
  · exact lb_24
  · exact lb_20
  · exact lb_4
  · exact lb_26
  · exact lb_5
  · exact lb_6
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96832d02580cb0095832b02560465276d8e1319c9b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x124901d25001a05008b4a022d181e25a07095808a4e0229081b23e0688c80495e064568181560125480894a0225180692e01a4b40685601a13805c5f02316c08c5701714c05b5b016d4c08b4b022d2808b46022d0c05a5f01297806a5b01a96806a5709495805a5301294806a4f01a92c06a4a01a91c08a4601a90c0595f09056c2115701654c0894f02252c0894702250c2013f07c4cc0692f00e4b40692b05c4a40692700e4940692301a4840685601a13808b4a01697805a5202292808a460125780595a016558049520225280894601615805c5f01716c05c5701714c05b5a012d4808b4a0229280595f01656c0595701654c0894f02252c0894702250c0393d0544c40585602c5300813c0164e00593401a4c00a23c00e9b0122600445b0069600244f00624c01a4b00681400ed100524c01a0500392401b17806c5d022d7408b550209640d25100e5740794901e5040893a01e4d80385601a1180684401a0f8038160128d00a15001a0500b35a024d5808b4e022d0804a5e0209680725601294808a4a02291806a3e01a8f40894a022518061390144c40685601a13807c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f01a52c0694a01a51c0894601a50c0693f0104f80693b01a4dc0693301a4c80685601a1380382600e05807b5e01ed4808b4a022d1808a4a00e91803a3d00e8d40495e01e568079560125480894a0225180393e00e4f40685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4b02292803a4700e91803a4300e8fc03a3e00e8ec03a3700e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc0393301a1580382e00e07a5034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f35c128cb0472901186a03f09c0dc1602f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428005c4f7005c006b15a816a01984660194164057865c097005b056815a01641560d5804f1c9a926005cf11183c20f002070410004 0xf894034a806928864bd00948452508a466e474c88d824af3f15a7a2ac12549e09f2a1320d25c1a4b4342b06a34746a0e49701d2c06a54074a01a4901d2e372506c2b81a55168902d1200d6b0d0d4199280395c642a0c048178a62d1405e248b051160922d234092b8ac551811a2e15c0d2b01a55150a8291440d0281b17c262f06c5bca8b41b15c362b06c53098a422d7c45abe325fc44b77895ec92986a4f0d4961a924352386a43a0482228ec451bce15f9a2b72455e20a98694f0729a1a52c34a4869470728a1a50dd8a08893b1126ee04bda895b1127502461a158362f05c5d116ba22d542d2485a4111474168d81cae99159072aa985442c23068440d07c788e01d1a0693c322701e4d034981d138072688cd81113603a68074c81a980e094039240d4786c4e01c9a06824344700e8d01c9e06814 14 16383 6 63 11 2047 19 524287
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48e08c18c08a17897617607607037007006a36814714603873043003003002462402022001c208a061060060003000 0x1b1b30a306016cbe2c15c8c2b12055350ba4b812960352a04a50b84896c4a2d092068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520d47c1a8f5d09eb31350725b444a41c92aa1210d0ac0f1727a2c06c54078a00e53218a0068540f2b81a56034aa3f1500d8d80f1a01e324c460964d9289801c9e4213007299045001d2e40250902b81256034aa049508e289184f2289a068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a084b8408407a57a07a07437216c36a16a06a06816806806615682f42e02a22a028110c100084004000000000 0x8125a7f2567923e712320495e7e15a7d156049527c13e6d1320685603a487a24479148039440682477348761440681470130743486f1200683c03a34702380684c723487124803a446f2346e1546d1486c1440681c04b5ea13569f25f9e25b9a257952538e2398c15f8b15b87157821537b139039357812f7512b731276b123068560682e0681e69128039246713c08c5d08c5506b5606b5568239542310393d66139039353f13106856068546445806c54582400685405a5c06a5805a5454250 12 4095 5 31 11 2047 20 1048575
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8311b16c0b02c0b02669826094650942506358054d0540100388771c0701c0700581004001 0x251a448a4805c880d0b24d1c4eb6c92471385b26cb00346c994a80992261224b928962480d0924ca84a35a926ac0997a452d4825604ca4ee4e5c89881d2d8f25207495b4908345603eb91ad501a2a40a4803c88fc5201ea20341c80270074d229b601f64894d910981fc9c01d34068d90c55012a44294484279064d01a0a40250 10 1023 4 15 10 1023 19 524287
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6274085621407f19ec47909dc27605d417501cc2700dc006f05b816e01b805d457405b096c05b016c05614d610f983810d0408b0200002 0x375908ea20fd3423a281d5d06ab40d5580eaa83d4a07a8c0f4f8229903d2eb7244071780e2e81c4e04884110e8221b5f82eb30440d0781a0e8475e08ea40fd3423a28355a06aac0f5281ea301d3d03a6a0f4bad8910445e068b40d15822290244e078940f118122101c360386b7a0baa81102e3407a680b492ec2e54054a7068074901a2a580440384807492bc2203454ae0895a11013a00244cb40680b490122e01c2c0382807052c526d424504a9c0f508169f58132af2540b498122702c420787d5c0cab41503c260383a07054160a0244cab0880dd62a5a80274ca86894e91017a6dd34505cbd72948132702642b84740b8d81eaf5b95204a9c0950ad89d03d3603a5a0749416925a85e068b40d15acc290244e0589a09130162502c46b208b5811012215503aa606c070b80e168464f06c960d91c23218263fca47a118ef251be223504c660b53c1aa582d47c2286094fc169d82d3704a660b4bf009582d2708a460f13c1a2583447be086090fc1e1d83c37048660f0bef01583c27088460f07c160d82c17a50260991012a248a59a34a207575f8ac81d55a22a20d1581a23034440685c0d07a81aa03454 14 16383 6 63 10 1023 19 524287
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa835502aa05540aa03405235340598080ef49de037526d06d905b00b6006b04d50592624f639c0586cae095032982500c5728ac00b2a160000b0000 0x3a34db04c04b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d03a3505a340495e0595a0595604952dc14ada1460393e0393d0585606a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d9123d804605b5a05b5605b4e08b4208a4a08a4605a3e06a3d05939d21310392dd612903925ce121058560684e058260482407a5a07a5607a4e08a4207a3ed12320395e0894a08946d413ece1320692e0692d068560684e03826068160481403a3403934068140681404844cf1440481405924d236003a6cd126005a34d016c0696806964ce1600495ccd1540681c0681406b5f08b5d06b5b06b5706b5506b5304b4f08b4d08b4b08b4708b4504b4305a5f06a5b06a5905a5706a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230485e0484e0683e068360682e058260681e0681604b4f08b4e04b4d08a4f06a4704a3704a3608a350594f0594b05947059430493f0493b04937049330592b059270784f0684b06847078430483f0483b04837048330782b078270581f0581b058170581306c5504a5e04a5d08a4e08a4204a3e04a3d04a3c04a3205959059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a34049340783407954079340483406b4708b4304a4f04a4e04a4d08a3f08a3e06a3708a320594fc814b05947c71430593f0693b05937089330592d0892b05927059250784fc604b07847c50430783f0683b06837088330782d0882b07827078250781f0581b05817ba01306b5908b5105b4d08b4506a5a05a5605a4a05a4605a3e08a32049420893a089360592e0692d05829b90210381dc301903815b301108b5e08b5205b4d08b4506a5a05a5605a4a05a460895e0695a06956089520494e0594a059460494205829b80210381dc101903815aa011 15 32767 6 63 11 2047 20 1048575
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b180c213041c103001be0af80be02f80bd06f40bc06e82b222c80b106b44ad02ac271e90313820a1028006cd1b00546150018f0600006 0x7d0a23cc051fc468f91547e8a63c8051f4268fa1247d91a3e4511e6268f31247a11a3c8511fe688fc25402cb63e0591ee298f613c7a8963c4051de278ee344028a60684f00d048ec3440340e01717eae8b75245702e2981ed780b6b605b5303da9544d2e9c6954c346a51a180e97c0b4bc07a5b01d2b81694c0b4a403a4fa4925d109280748f402469f12180e8fc0747a03a359d11a01657c092bd3915b9a8ad4d055e5c2ac05953024a94a053e442971a14a890a3c04519e02860393f01c9f00e4f40b0bed905a6602ba94158d609e280470f81f8380bc0704eed01f0340ebac05c0d02a04b5f025ae812d6c096ae08b55025a9812d3c0969a04b4b025a3822d140968604a5f0252d81295c094a604a4f025258169240948e04a43025208168fc0b47605a3702d1981257c092b604957024a981253c0729a0494b03ca481251c0728a04943024a081e4fc0f2760793703c998164bc0b2560592702c918121580908cd80440262f012d580b48a05a3903ca281e4e40726a04856025af012d740969c04b4202d2c8169440b47a05a3501cae81e564072aa0795103c9e81e4d40908c0884402dad016d58094bc05a5a02d2b0129480b272de13101c96b984a40724adc12102c2b0129780b4ac05a3e7209480e4940b0ac07a5a03d2b00e9340748a07a3e6e9190125780f2b407956024a900e5180728ae213e6e09901e1580748a0495e03cab3804f80f25c07856 14 16383 6 63 11 2047 21 2097151
def cc_35_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a16ee6e06e06e06e06646606415485214c34c04c04c04444024003e13e03e03c13c03c03c03820b70a0005 0x41c512142880495e908ad480558092a51f146858a2c784fa3a27b1c12e8d896b70169540ac0681d0340ac5c9222c470fe1308a026450490076b11934801d2a4609222a4690b1487e0a044c1700d07803a500342e2a0110096a10e250868a829c1120e2790a12c8509441c4f2060a80684c0262f44516a208ac04c52879ad430d5a1669cf534d01d2480e90612473082318309cc144c5b40b4a60568202701a1340d09806845810211b80f45206afe24402cae3ec55200278f4014 12 4095 5 31 11 2047 21 2097151
def cc_35_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95162ca8b021466c659476405900630531742290414004f433b08e421494500140050014004820b1c2c00a0424108041c102140800104001 0x7688f724c9f91e414551ea25004a4e025210165280b28d2b13d8b09ac5c4b65424a0584a02c23012938094851723a9e11b0161280b08c05b4f02da5816d1c0b68604a429e91d01653c0b2960594a02ca38165180b2872913f9309dc544ddfe2673b12d02c278161280b08e058463781f8c00dddc03eec01702da20169b2664c803a4c03ca60164f00925803a3403426012d78096a53834a02da3012978094a53724a03d2300e8f40746a05a3402cab4cc556422953614602c9f01e4f40b25c0592d02c2d0161580d03a0681501db001ed40074d805a5002d1a0125b2662b00595001c9e2c81500b468b105402d1a01e4d00b248039245782200e9415a0893345e02e2ecc8d76206aa05b4d989a2812978074b207a5201d2880e9400949c05a49025210169066047405a36024af00e574072aa05952024a701e52409284059419789d01e4d80725a0392502c9201a1740d0aa0584d02c250161199a08aac044959244a88e25a6b003b489612c00e91252469251588f8a249c4f1fa28907144850a2498d124a4b90b254920a648c4f1560880684c 14 16383 6 63 11 2047 21 2097151
def cc_35_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5f52461bd0a18504282102f697723a89d02e426472f95782bc049aa480e607013231618b005802c016006283001800c00030000 0x1717c0b8b605c5702e29816d4ace69403a5f02d2d816968074ae05a5602d2980e93eca49603a47b192180e8f4092bc05956b00a357c4b80b0be0585a02c2b816158ea09e350470781780e09c0d02a05b5a0252f0169680b4ac04a5202cad00e5580729a0394501c98cf44c00725a0392502c2d0161580d05a0682502e2f81716c0b8ae05c5302dad012d4aba69405a5a01caf80e56c0b2b40395701cab00e54c0729e0394b01ca380e50c0727a039219d09001617c0b0b40585702c2b1cc13c6208e0683d01c0f80e05c074680683c02daa56cd200f4a95a24801d220168d21e2a959148ac0a2012d10074690e14401c9a0129121a288bb044024a201a052ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c455218288ba0549191c00e8d2122a80393c7a89800e8d0096bc04b5202d2f01694a904954324601d1ed408ea9e46c03a3501d1a4e056a602ad2d14d8c8a280e4f40726ade05a5c02b01a0740d02a04c5202dad016d5a9669a05a5e02d2900e9368e4754223602cad01655a9a29a0585a02c2b01a0740d02a03a34a59a63d88e007469081547a89c00e4d0076a803b4c01da24909320c2a8f512003daf01ed4a90695473460252f0129480748c03a45a311ed148d66e2b52f156960a6c605140727c0393d6e82d2d81580d03a0681501e2f0131480f6b407b5601da74fcd340f4bc07a5201d2500e91a864754223603cad01e5580729d4114d01c9700e4b40f0b40785601c2700e1080d03a06815 13 8191 5 31 11 2047 21 2097151
def cc_35_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf11bb83ee03712dc03700db076c0db032d0b94a7da9f02646990250594025007e59f416d40db73600a8c2a00984260088422008801240012 0xe9b3004c17f16c024ae5f0552f027804a4401c9201a092ee4b37d25103d26df0914072ba0795901caa81e5440f2920794101c9a81a1740d0aa0784d03c2501e1181108a08844bc8a85e8d6af06ac04a5ebb92d5d8958094a5641397b898c704a5ea242e005a0442b0220f41106a0682d0341281e968074ac03a4501d1f4fc8c8092bc0795a03cab0125480728b1e13e7a89901e1680f0ac0882d01c1281a0740d02a07b5fc11addf8d5c0f6a603a5f03d2d80e95c0f4a603a4501d1fd8c8ec0746f3e233024af5ec55aea27d7412e03c2fb7c168110ae088560441f8220dc1105e038270340adb8d5296698f523801d185c84a0072496d35401d1e4788d2e0250039240262f01f1680f8ac04c5203dad01ed580769c03b4d03d2d01e959ea4931e241b711cdb48c40727a0393501c9480e4840f0b4078560342681a1140728807b5a03dab00e9680f4ad3f23e01d1e812578092a40394601ca280e49ad624a0785a03c2b00e0b40d04a05c5f03e2d81f15c0b8a605b5b03dad01ed580b6a77134bb79a180e97c094bc03a5b01d2d00e95c0f4ac03a5301d2900e93c0749603a4a01d23db09180748603a3faf91f00e8f4072be0395e01cad80e55c072a60595201ca780e52ed42940394701ca300e50c072720393301c9881617c0f0b40785703c2b1e013c7008e2003f01c1780e0b40704e0682501c0f80e05c096bc04b5202d2d0169580747a03a3502cab5a04da9625c0585a02c2b01a056c44a93f23cb30a63d44a0076a961254b20a6470490098bc05c5a02e2b0131480b6b405b5602cad016559ea2931c141b109cd844c40b0b4058560342681a1140b6a54b34a01d2f01694a7e49403a4601d1e8125780b2b405956024a93d452a3e28c0393d02c2d0161580d03a06815 14 16383 6 63 11 2047 21 2097151
def cc_35_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24b784dd07740dc07700dc03700dc03292c907240c417004c002fc1bf02ec484ddc927105c406a1da806a0188842801bc030c0c0000c000 0xd0a2f01f174076ba03b5503da6e80d172e4b39f25101cae80e5540f2920794101c9e80e4d40d0ba0685503c2501e11a8c48003a3cca0a4474500094699b150ce1ad668d5b32695983460252f65c96b2c4ac04a5201d2500e919ea47d1d23db309cc904c5c40b4bd0560341681a097202699424cb10aa64c4f1ea2580881401d265148c23c2998f130c809e4749331e48906154c709e01f17f6e8ae07b5fdb1adec8d5c0f6a7b134bd81a380e97c0f4b7af25a01d2bea49580f4a603a4d01d2380e9140747f6a23eb291d80e8de924674423203caf81257b4e2b7a415ad10abe785580f2a60495201ca380e5180728b9d13fca89f6484ef2226f8d1338d09901e17dc20b4088575e02b02211c1107e08837044178220b40704e088250440f81a0741102e0681503daf01ed4b14695873460252f01e9680f4ac04a527a92547c9180747c03a3d01c9e80e4d40f0b4078560341681a094072698a35001d2c3d4942862618912801c92022170078b91f450c392000e5730c2a1421200442e0221300d69e06b4b035a501ad1c0f68c06b4303d2781e91c0d47e06a3703ca781e52c0f28e079430349f81a4ec0d26e069330449582249c0709e0384b01c2380e10c0706e0383301c1580e09c0703e0381b01c0b80e04c078be03c5e01e2d81f168078ae03c5601e298131480f6be07b5a03dab81ed580769e03b4eba1a681e97c0f4b607a5703d2980e93c0749603a4901d2380e90f164838823bc291b80e57c072b60795a01cab80e558072a60393b01c9c80e4c40725e0392e01c9580e49c072474012203c2f81e1680f0ae0785601c2780e1380d09b8404c01c2380e11407084088370441782209c0703e0881d01c0b80e056f42997713c02c9a604910092b97913c 14 16383 6 63 11 2047 21 2097151
def cc_35_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x969683a65fc855944b94460b379d328a2e882e012e002e002b06280624871b921b011b001b00168916800e110e000b060b000b00040e03810086008000800001 0x12d3c0969604b47025a180e53c092960494a01ca3812518092860393f03c9d80e4dc0f2660484f0242501211c0908c8303f2281b81e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f024a580e51c092860393f03c9d80e4dc0f2660392f02c9580e49c0b2460384f0242381210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e038170340981317c098b604c5702629812d7c096b604b57025a9816d3c0b69605b4702da180e97c074ba04a5b0252d00e95c094ac03a5501d2781e92c0748e07a4301d1f8168f80b47603a3702d198168c8072be0395e01cae81253c0929bc514c024a58125280928fc4146024a2f00510092860493f02c9f0124f77e2780493b0249b8124d77c26804933024990124bc0f25c0492d0242f812168090ae048564102791011c0b07e0583703c1780e09c0903e0481d0240d01205c0902c06815de80a01ed780f6b407b5603da90129780f4b407a560252900e4f4072720393501c9880e4b40724a0785a03c2b0220f41106a0682d0341281e93c0f49607a4703d2180e53c072960394701ca180e4bc072560392701c9181e13c0f0940784703c230220bc1104e0381f01c0b8169180729e0394b01ca380e50c0b09e0584a02c238161180703e0381703e2b012d780f6ac07a5f03d2d81e95c0f4a7bb239dd11c6e48d0072be0395b01cab80e54c072920393501c9780e4ac0724e0392303c2f81e1680f0ae078560341a8220bc1104e0381f01c0b80e9b3504c00396c03cb400e590092c00495cd00aa00e510110a807a4c01d1e4dc8c3382999713c02c9c0164d2422619b23c01d366d49800f479b416cd98b06684f2904818e23801d1a66453007278f513001d2e64c9428e4600395c7a8a86604f0110b804a5e03d2ee8c954094a403a4601d2280e558072aa0794d03ca281e4fa6e2640492d0249281e1680f0ac0681d0340a8164935a47bac235024a70125080726c0393502c9301e1280f08c03c5e03e2e80e978074b203a52d7128eac940072bdaa15d024a70125080726c039350342e80e1540f0940784603d36684990074a807954d409e0124b00749a03a4503cab6845540f28c07945d309f4844c80f25da512d03c2d01e1580d03a0681501d2200e993464b00496cd08ac01e5400728803924 16 65535 7 127 11 2047 21 2097151
def cc_35_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88008604850285008481848084018106800280006c286b026b006a816a806a0166086600638563806380638063015f873e433414251e25002500240211260022 0xee11800e51358271de04ced922764093b6469d9234ee1a2012973b44a9c912801c927600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0784a03c2381e1191007e4a037eb017f5409c0703e03817e809c00e4d007249d0250e99b07489b0074d003a64e89300164e39e25003924e69a201297007469c912801c92724943986c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daff90d74076b603b5701daa80ed4c0969e07b4b03da3812d0c074be03a5ef192e00e96c074b203a5701d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1190e07e490371081781609c0703e038170252781292c0948e04a4301ca781252c0728e0494301c978164ac0724e05923024278121280908e0484602c1781609c0f03e0381701e2f00f148096bc04b5a025ab012d480969c04b4d02d248169040b47a05a3902d1a8168c4092b40495603ca481e5040727a0793901c9a81e4c40b25c059220242d0121580d09a068454301e91c0d407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b24605922024278121280908e04846e181ff040dc0b05e0582703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0484a024238121190807e4603702c1781609c0f03e03817 16 65535 7 127 11 2047 21 2097151
def cc_35_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe910e704e700e681e405cd2ec60ebc14ae9bad82a5119d8f9d8095908b1580166d264d404c814c804888488048804684273f27001f101514138302a201030002 0x7b0969cf256638929892465c88f923232012579eb15a7fc558049523d44b91b12d398168c105601a074068154708f14f14000e4b1fb1207f04b11b2387ec8d1091546645300393c01717e15457016d6e1435a838d5805b5301697c04a5e83096e0925a81c95e0325601694c04a5201657dea15b73855c059536c452d881475c44fd671395444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617ce505a02215cc005602211c0883f0220f4088350220bc0682d02209c0682502207c0881701697805a5264c929862460125780595a016558049523d45291f1460161680585601a07406815016d3c05b4b016d2805b47016d1805b4301693c05a4701a8fc06a3701613c0584b01611c0584301a0fc0683b01a0dc068330220ac0882701716804c52016d7c05b5a016d5c05b567ccd3405a5a01657c0595b01655c0595300e535f81416c04ed851375304840585f016168058570161580684d7dc130088370220b40881f02205c0494401a05005a5901694405a490169040395d7a0564039557d45440594d7285140685d01a1540584d0161280584602211408844016d6804a5e01696805a560129494b13100e4b51c12900e494f5121016168058560220f40682d01a095e925a7209597023e3d88c80495e7a0569f21560125491e13e3d44c8e405a0221580882d0220940681d01a05405b5b016d4c04a5e7d0959f323e01657de715b71c55c059535bc4fd4a1337c44a40392501617ce305a02215c088560220fc0682502207c0881701316404c5100ed7803b5d012d3804b4201696405a510168f405a3500e574039550125280394600e4f40393500e4b80592201a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed3403b4b00ed1def34500ed0c04a5f01296c04a5701294c03a4f00e92c05a4900e91c03a4300e90405a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4b80392b00e49c039230164880485f012168048570121580384f00e1340384a00e11c0384601a115ee0442300fc4e0370160bc0582700e07c0381701249005a487b08e003a344e05000793c7ac4e0079344844c1e923800e8d1e813801e4d004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f01e52da414a01e51c0794601e50c0793f01e4f80593b0164dc079334d44c80492f0124b80492d01217c0785a01e15c0785622c13c4d0470900fc0583701e0bc0382701e07c0681d01e05c0681501f16807c5601ed6807b5600ed1803b45794925d124100e5340394500e4f40393501e1680785601a1340684501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058462240bc4b02700e07c0381700e901cd23001a13004b5e016d6805b56012d4805b4e74cd2805b46730d0805a5a016959d124a78891803a3e00e8f40395e012549ae14a00e5180393d00e4e40593800e4d40393400e4c40392d00e4980392500e4900585a0161582303d0160d40682d01a095ad1480164e0039347404a003924 16 65535 7 127 11 2047 22 4194303
def cc_35_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x92bd0b69daf33de48fc8338f251b8b2e2456188c81180218643008600ec8181630005628ac015801d383a006440c80190032002ce028c04040020000 0x4b4b012d1c04b4301292c04a4a01291804a430168ec05a3301253c0494b01251c0494301e4fc0793b01e4dc079330164bc0592901648c0792101213c0484a01211c048468840fe1f0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494f01252c0494701e4fc0793b01e4dc079330164bc0592301213c0484a01211c0484625c0fc5b0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01292804a4601290c05a3b0168cc0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392900e48c0392101213c0484a01211c048462580fc5a0370160bc0381f00e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0693f01a4ec0693701a4cc0592f01648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f01608c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d2c05b4301293c04a4d88c93004a4b01292804a4788891804a4587891004a430128fc05a3e0128f40495f01256c0495701254c0794f01e52c0794701e50c0593f0164e40593301e4c40492f00e4b40492b0124a8079298744a00492701249803925870490049230124840485f012168048570121589504f16411c0583f0120bc0482d0120a8048270120980682586c0900781f01e05c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05b4600e93c03a4b00e91c03a4301613c0584a01611c0584600e0bc0382701715804b5e016d580595f01656c0595701654e191398604e00393585c4d00585f016168058570161580683502207c08817834d8005a6801298004a5c81495008854012d7805b5d820d5404b5201693405a450128f404a3500e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290a1113d8404d40392d01e4940584a01611805c5d84c97404a4e01290a1215183c5400392d00e4940685d01612805846016db2063640169520d24c0128f005a5681895405a4601691405a3e82c8f40392d8284a4039254844840585a0161580682d01a096083580129b2062580169420645e01717405b4d814d1405a490169040395d7ac564039558105440685d01a1540584a0161196e254628930f523c8044e003934022091fc1245409020123c46c8c003934 15 32767 6 63 11 2047 22 4194303
def cc_35_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8295b5688bc95f8aa0fe5dc4e2b755680a1311aa22c239327008de09bc035886908d201a0134006704c42984130804a5c58f074f00b801000200001 0x1293c04a4b01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484a01211c048460160bc0582701e07c07817012d1803a4f00e92c03a4700e90c0494f01252c0494701250c0392f00e4ac0392700e48c0484f012128048470121180382f00e09c0581f01605c04a4f01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484b01211c0484301a0bc0682b01a09c0682301607c0581b01605c0581301315804b5e01297c04a5b01295c04a530168e6402388fc8d00495f01256c0495701254c079398f84e0039358f44d00592f0164ac0592701648c0485f01216804857012158068358f00d00582f01609c0781f01e05c04c5901314404b4e012d0804a4a00e5740795900e5540795101e4f40793501e4840685d01a1540484a01211804b4f012d1c04b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782301317804b5f012d6c04b57012d4e3a3450129680495f01256c0495701254c0794900e5140793f01e4ec0793701e4cc0792101217c0485a01215c0485601a1163904427c0fc6303701e07c0781701317c05c5b01715c04c53012d7804b53012d4805b4b850d2805b46016d0c05a4f01692e0924a01691c05a4601690c04a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d0164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0585a01615c0585627813c620470160fc0582f01a0b4058270160941301f01e05c05c5a01715805b5a016d580394d8d8524039456cc5040585a0161580684d01a11403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90c04a3f0168ec05a370128cc0384f00e11c0483f0160e8058370160d89c02f18009d8113001a13004b52848d2804a5e01696805a5601294807a4e6d492807a4660090803a3d01e8f00395e0165680595600e549b314a8cc5180393d016168058560480b40782501a0740681584492007a3866c4f003a488408e22d1308bc1322c1448a80522c1348a84d22d2440125722b1545e44f2290140284f004b4f016d2c05b47012d0c04a4283c8e80494f01652c0594701250e3113f8c04ee2e1378a04cc0792d01213c0584a01611c0584626c0fc5f03789c07e260170171763535d012d3c05b4b016d1c04b4301290a0e23a00e5763415c8c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13301e4b40685d01213c0584a01611c058462680fc5e03704007c0781701292c04a4301253c0494b01251c049430164bc0592301213c0484a01211c048460160bc0781f01e05c04b5e012d6804b56012d4804b4e012d3404a5a01295805a4901690405a390168c40394d01e5240394501e5040793d01e4e40793501e4c40592901e4840485a0121580684d01a1149903d1700d620240 15 32767 6 63 11 2047 22 4194303
def cc_35_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x11e79cfbb5916b00c6418c02d124c3893151c2a3803d287418dc31b802bae1fe016a000b 0x12d1c04b4301293c04a4701a8fc06a3701253c0494b01251c049430164fc0593b0164dc059330164ac0592701213c0484b01211c0484301a0fc0683b01a0dc0683301e0ac0782701607c0581b01605c05813012d6804b57012d5804b47012d1a4f34501297c04a5b01295c04a5301293c04a4b01692404a4701290c04a410168ec05a3701257c0495b01255c0495301253c0394d01252c0794901251c0394501250c0494101e4ec079370164bc0592b01649c0592301217c0485d01216804857012158088553281500484f0121340484a01211c0484601a116510440220dc0582f01609c0781f01e05c04b5e012d3805a5901694405a3500e5740795900e5540795101e4d40685d01a1540484d0121280484602211408844016d6805b5601696805a560164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40682501e96807a5600e91407a3e5688c80395e01e5680795600e548039459304f95913201e168078560220b40782501a0740681501317a4f35601297c05a5b01695c04a530169164d23901257c0795b01e55c0495301e5164b13900e4d40792f0164ac0592755c48c0485f3a016808857022158068350220bc0582702207c07817016db20b36081495005a443201520b368016d9005b44012910c7054016d6805b56834d2805b4601292804a4601691404a440168fa0b23d0164e55613100e4b64712900e495531210161680585601a0b40682501e9b1a526000e591a015401e510c60546949a007a6401e9100396c012510c505401e96807a5600e935a824a01e91803a4501e8f95523200e5780395200e5340494a012518079450125124313e54c4c80792e6944b40785a01e1580681d01a05404b5f012d7804b5d012d3c04b4e012d0805a5f92496e0925901695e4825391894404a4f01692c05a4701290c05a3d8548ec05a370168d40795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0793d6dc4ec0793701e4d40792f0164ac0592754848c0885f01a1740885701a1540484f022134e704a02211cc9046022114c40440220dc0882f01609c0881f01e05c04a4f01292c04a4701290c0494f01252c0494701250c0592f0164ac0592701648c0484f012128048470121180582f01609c0781f01e05c04b4601253c0494b01251c0494301213c0484a01211c0484601e07c07817 15 32767 6 63 11 2047 22 4194303
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_18 (Nat.sub p 576)) (cc_35_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_35_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_35_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_35_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_35_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_35_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_35_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_35_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_35_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_35_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_35_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 594 bds_35 (dagTraceF m_35 s_35 8 f_35) (cur_35 0) s_35 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 224 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_7 : treeBlockF 224 256 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_8 : treeBlockF 256 288 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_9 : treeBlockF 288 320 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_10 : treeBlockF 320 352 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_11 : treeBlockF 352 384 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_12 : treeBlockF 384 416 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_13 : treeBlockF 416 448 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_14 : treeBlockF 448 480 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_15 : treeBlockF 480 512 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_16 : treeBlockF 512 544 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_17 : treeBlockF 544 576 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_18 : treeBlockF 576 594 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nj_35_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_6 (fun _ h1 h2 => treeBlockF_at nb_35_7 h1 h2)
theorem nj_35_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_7 (fun _ h1 h2 => treeBlockF_at nb_35_8 h1 h2)
theorem nj_35_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_8 (fun _ h1 h2 => treeBlockF_at nb_35_9 h1 h2)
theorem nj_35_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_9 (fun _ h1 h2 => treeBlockF_at nb_35_10 h1 h2)
theorem nj_35_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_10 (fun _ h1 h2 => treeBlockF_at nb_35_11 h1 h2)
theorem nj_35_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_11 (fun _ h1 h2 => treeBlockF_at nb_35_12 h1 h2)
theorem nj_35_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_12 (fun _ h1 h2 => treeBlockF_at nb_35_13 h1 h2)
theorem nj_35_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_13 (fun _ h1 h2 => treeBlockF_at nb_35_14 h1 h2)
theorem nj_35_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_14 (fun _ h1 h2 => treeBlockF_at nb_35_15 h1 h2)
theorem nj_35_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_15 (fun _ h1 h2 => treeBlockF_at nb_35_16 h1 h2)
theorem nj_35_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_16 (fun _ h1 h2 => treeBlockF_at nb_35_17 h1 h2)
theorem nj_35_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := block_join nj_35_17 (fun _ h1 h2 => treeBlockF_at nb_35_18 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 594 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := nj_35_18
theorem lb_35 : LowerBin m_35 s_35 g_35 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def g_36 : Nat := 0x1557377f1f7fffff
def ep_36 : Nat := 0xa28c880000022280000e0800042004800600000040204080e08000010023220102000001554044010400000
theorem epk_36 : ep_36 = edgePack fullMask g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 9, g_28), (m_34, s_34, 9, g_34), (m_35, s_35, 9, g_35), (m_32, s_32, 8, g_32), (m_29, s_29, 8, g_29), (m_31, s_31, 8, g_31), (m_33, s_33, 7, g_33), (m_30, s_30, 6, g_30)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_34
  · exact lb_35
  · exact lb_32
  · exact lb_29
  · exact lb_31
  · exact lb_33
  · exact lb_30
theorem sub_36 : ∀ b ∈ bds_36, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8822dd698931d2a8835d0130001 0xbadd35b66374c6d98bd71666294c5176dbada9db4eb6876cced95db24b5a76ad6d29da33a6e74dae9b1d2f4a5a74ace949d274a4a748ce909d1f6a3d98bf717a62ecb5f96bd2d765a7cb4e96976d265a1cb429682e97dd2efa5bd4b2e95dd2ae253d4a2e93e525ba479486e8fed1dba37b466f17de2f3c5b78b4f15de2b4c5398a4ed7e5adcb5a96af2d5a5a9db4fd69d6d35d2fba5774a6e93dd26ba4b7492e91dd22ba437482e8fdd1dba39746ee8cdd18cc5f98b7315e629bb5f76bced75dabbb5576a72d49da7bb4b768eed0dd2bba5674ab693ed276a4bd495a91e1235a43b484e8fdd1f4a3d98bfb17a62ebb5f76baed6ddacbb5776ab2d4e5a8cb4f969aed2e5a3db459686e97dd2eba5b74b2e95dd2aba5374a2e93dd25ba49748ee90dd20ba3f746ee8ce62fdc5bb8af314ddafbb5b76aeed4dda7bb4e769aed1dda2bb43b685297e52f6a5bd4b5a95d12b4a5394a4e91dd233a45747ee8fad1ecb4fb6974d1e5a1ba4f6496e91e521ba3f2476e8ded19803f 14 16383 6 63 11 2047 15 32767
def f_36 : Nat → Nat × Nat := unpackForestF 0x694ce8f246325a958c7603f 3 10
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 fullMask g_36 ep_36 7 bds_36 (dagTraceF fullMask rootStock 10 f_36) (cur_36 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 7 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 7 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 7 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 7 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin fullMask rootStock g_36 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def wg : List Gate := [⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3936929920 * 2 ^ 32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3936929920 * 2 ^ 32 + 3766484992)) (12 - 1) := by
  rw [show canon fullMask (3936929920 * 2 ^ 32 + 3766484992) = g_36 by decide]
  exact lb_36

end PEqualNP.Outside.L_meta_89543

theorem PEqualNP.Outside.L_meta_89543 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929920 * 2 ^ 32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936929920 * 2 ^ 32 + 3766484992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_89543.table2_from_lowerBin (3936929920 * 2 ^ 32 + 3766484992) 12 PEqualNP.Outside.L_meta_89543.root_lb PEqualNP.Outside.L_meta_89543.wg 17 rfl PEqualNP.Outside.L_meta_89543.wfits PEqualNP.Outside.L_meta_89543.weval
