import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92597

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

def m_0 : Nat := 0x202020202020202
def s_0 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_0 : Nat := 0x200020202
def ep_0 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x202020202020202 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x202020202020202 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x44004400440044
def s_1 : List Nat := [0x4000400040004, 0x4400000044, 0x440044]
def g_1 : Nat := 0x400040044
def ep_1 : Nat := 0x4004000000004000000400000000000000000000000040004000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x44004400440044 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x44004400440044 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xa000a000a000a
def s_2 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_2 : Nat := 0x20002000a
def ep_2 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000000000000000000
theorem epk_2 : ep_2 = edgePack 0xa000a000a000a g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xa000a000a000a &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xc000c000c000c
def s_3 : List Nat := [0x4000400040004, 0xc0000000c, 0xc000c]
def g_3 : Nat := 0x40004000c
def ep_3 : Nat := 0x4000800000004000000080000000000000000000000000000000000000000000000000000000400040000
theorem epk_3 : ep_3 = edgePack 0xc000c000c000c g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc000c000c000c &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xa0a00000a0a
def s_4 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_4 : Nat := 0x20000020a
def ep_4 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a00000a0a g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x505000005050
def s_5 : List Nat := [0x101000001010, 0x5000000050, 0x5050]
def g_5 : Nat := 0x1000001050
def ep_5 : Nat := 0x104000000000000000000000001000000040000000000000000000000010000010000000000000000000
theorem epk_5 : ep_5 = edgePack 0x505000005050 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x505000005050 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcc000000cc
def s_6 : List Nat := [0x4400000044, 0xc0000000c, 0xcc]
def g_6 : Nat := 0x40000004c
def ep_6 : Nat := 0x4800000000000000000000000000000000000000040000000800000000000000000000000400000040
theorem epk_6 : ep_6 = edgePack 0xcc000000cc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcc000000cc &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x330000003300
def s_7 : List Nat := [0x110000001100, 0x30000000300, 0x3300]
def g_7 : Nat := 0x10000001300
def ep_7 : Nat := 0x120000000000000000000000000000000000000001000000020000000000000000000000010000001000
theorem epk_7 : ep_7 = edgePack 0x330000003300 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x330000003300 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0000000f0000
def s_8 : List Nat := [0x5000000050000, 0x3000000030000, 0xf0000]
def g_8 : Nat := 0x1000000070000
def ep_8 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040000
theorem epk_8 : ep_8 = edgePack 0xf0000000f0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0000000f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x22222222
def s_9 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_9 : Nat := 0x20222
def ep_9 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x22222222 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x44444444
def s_10 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_10 : Nat := 0x40444
def ep_10 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x44444444 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xa0a0a0a
def s_11 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_11 : Nat := 0x2020a
def ep_11 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0x50505050
def s_12 : List Nat := [0x10101010, 0x500050, 0x5050]
def g_12 : Nat := 0x101050
def ep_12 : Nat := 0x10400000000000100040000000000000000000000000001010000000000000000000
theorem epk_12 : ep_12 = edgePack 0x50505050 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0x50505050 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_12 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 1 bds_12 (dagTraceF m_12 s_12 3 f_12) (cur_12 0) s_12 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12 : treeBlockF 0 1 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) i = true := fun _ h1 h2 => treeBlockF_at nb_12 h1 h2
theorem lb_12 : LowerBin m_12 s_12 g_12 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xc0c0c0c
def s_13 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_13 : Nat := 0x4040c
def ep_13 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_13 : ep_13 = edgePack 0xc0c0c0c g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_13 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 1 bds_13 (dagTraceF m_13 s_13 3 f_13) (cur_13 0) s_13 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13 : treeBlockF 0 1 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) i = true := fun _ h1 h2 => treeBlockF_at nb_13 h1 h2
theorem lb_13 : LowerBin m_13 s_13 g_13 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x30303030
def s_14 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_14 : Nat := 0x101030
def ep_14 : Nat := 0x10200000000000100020000000000000000000000000000000000000000000101000
theorem epk_14 : ep_14 = edgePack 0x30303030 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0x30303030 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_14 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 1 bds_14 (dagTraceF m_14 s_14 3 f_14) (cur_14 0) s_14 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 1 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin m_14 s_14 g_14 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaa00aa
def s_15 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_15 : Nat := 0x2002a
def ep_15 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_15 : ep_15 = edgePack 0xaa00aa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 1 bds_15 (dagTraceF m_15 s_15 3 f_15) (cur_15 0) s_15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15 : treeBlockF 0 1 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) i = true := fun _ h1 h2 => treeBlockF_at nb_15 h1 h2
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x55005500
def s_16 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_16 : Nat := 0x1001500
def ep_16 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
theorem epk_16 : ep_16 = edgePack 0x55005500 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0x55005500 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_16 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 1 bds_16 (dagTraceF m_16 s_16 3 f_16) (cur_16 0) s_16 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16 : treeBlockF 0 1 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) i = true := fun _ h1 h2 => treeBlockF_at nb_16 h1 h2
theorem lb_16 : LowerBin m_16 s_16 g_16 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcc00cc
def s_17 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_17 : Nat := 0x4004c
def ep_17 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_17 : ep_17 = edgePack 0xcc00cc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_17 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 1 bds_17 (dagTraceF m_17 s_17 3 f_17) (cur_17 0) s_17 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17 : treeBlockF 0 1 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) i = true := fun _ h1 h2 => treeBlockF_at nb_17 h1 h2
theorem lb_17 : LowerBin m_17 s_17 g_17 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x33003300
def s_18 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_18 : Nat := 0x1001300
def ep_18 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
theorem epk_18 : ep_18 = edgePack 0x33003300 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0x33003300 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_18 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 1 bds_18 (dagTraceF m_18 s_18 3 f_18) (cur_18 0) s_18 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 1 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 1 (dagTraceF m_18 s_18 3 f_18) cur_18) = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 1 (dagTraceF m_18 s_18 3 f_18) cur_18) i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf000f0
def s_19 : List Nat := [0x500050, 0x300030, 0xf0]
def g_19 : Nat := 0x100070
def ep_19 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_19 : ep_19 = edgePack 0xf000f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_19 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 1 bds_19 (dagTraceF m_19 s_19 3 f_19) (cur_19 0) s_19 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19 : treeBlockF 0 1 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1 (dagTraceF m_19 s_19 3 f_19) cur_19) = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1 (dagTraceF m_19 s_19 3 f_19) cur_19) i = true := fun _ h1 h2 => treeBlockF_at nb_19 h1 h2
theorem lb_19 : LowerBin m_19 s_19 g_19 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf000f00
def s_20 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_20 : Nat := 0x1000700
def ep_20 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_20 : ep_20 = edgePack 0xf000f00 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_20 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 1 bds_20 (dagTraceF m_20 s_20 3 f_20) (cur_20 0) s_20 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20 : treeBlockF 0 1 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1 (dagTraceF m_20 s_20 3 f_20) cur_20) = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1 (dagTraceF m_20 s_20 3 f_20) cur_20) i = true := fun _ h1 h2 => treeBlockF_at nb_20 h1 h2
theorem lb_20 : LowerBin m_20 s_20 g_20 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf000f00000000
def s_21 : List Nat := [0x5000500000000, 0x3000300000000, 0xf00000000]
def g_21 : Nat := 0x1000700000000
def ep_21 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400000000
theorem epk_21 : ep_21 = edgePack 0xf000f00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xf000f00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_21 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 1 bds_21 (dagTraceF m_21 s_21 3 f_21) (cur_21 0) s_21 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21 : treeBlockF 0 1 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1 (dagTraceF m_21 s_21 3 f_21) cur_21) = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1 (dagTraceF m_21 s_21 3 f_21) cur_21) i = true := fun _ h1 h2 => treeBlockF_at nb_21 h1 h2
theorem lb_21 : LowerBin m_21 s_21 g_21 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaa
def s_22 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_22 : Nat := 0x22a
def ep_22 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_22 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 1 bds_22 (dagTraceF m_22 s_22 3 f_22) (cur_22 0) s_22 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 1 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1 (dagTraceF m_22 s_22 3 f_22) cur_22) = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1 (dagTraceF m_22 s_22 3 f_22) cur_22) i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin m_22 s_22 g_22 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x55550000
def s_23 : List Nat := [0x11110000, 0x5050000, 0x550000]
def g_23 : Nat := 0x1150000
def ep_23 : Nat := 0x140000000000000104000000000000011000000000000000000000
theorem epk_23 : ep_23 = edgePack 0x55550000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0x55550000 &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_23 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 1 bds_23 (dagTraceF m_23 s_23 3 f_23) (cur_23 0) s_23 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23 : treeBlockF 0 1 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1 (dagTraceF m_23 s_23 3 f_23) cur_23) = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1 (dagTraceF m_23 s_23 3 f_23) cur_23) i = true := fun _ h1 h2 => treeBlockF_at nb_23 h1 h2
theorem lb_23 : LowerBin m_23 s_23 g_23 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccc
def s_24 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_24 : Nat := 0x44c
def ep_24 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_24 : ep_24 = edgePack 0xcccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_24 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 1 bds_24 (dagTraceF m_24 s_24 3 f_24) (cur_24 0) s_24 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 1 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 3 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 1 (dagTraceF m_24 s_24 3 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x33330000
def s_25 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_25 : Nat := 0x1130000
def ep_25 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_25 : ep_25 = edgePack 0x33330000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_25 : KnownBin bds_25 := by intro b hb; simp [bds_25] at hb
theorem sub_25 : ∀ b ∈ bds_25, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_25] at hb
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_25] at hb
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_25 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 1 bds_25 (dagTraceF m_25 s_25 3 f_25) (cur_25 0) s_25 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 1 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1 (dagTraceF m_25 s_25 3 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 1 (dagTraceF m_25 s_25 3 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0
def s_26 : List Nat := [0x5050, 0x3030, 0xf0]
def g_26 : Nat := 0x1070
def ep_26 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_26 : ep_26 = edgePack 0xf0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_26 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 3 f_26) (cur_26 0) s_26 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 3 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 3 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0000
def s_27 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_27 : Nat := 0x1070000
def ep_27 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_27 : ep_27 = edgePack 0xf0f0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_27 : KnownBin bds_27 := by intro b hb; simp [bds_27] at hb
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_27] at hb
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_27] at hb
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_27 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 1 bds_27 (dagTraceF m_27 s_27 3 f_27) (cur_27 0) s_27 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 1 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 3 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 3 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00
def s_28 : List Nat := [0x5500, 0x3300, 0xf00]
def g_28 : Nat := 0x1700
def ep_28 : Nat := 0x60000000000000012000000000000001400
theorem epk_28 : ep_28 = edgePack 0xff00 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_28 : KnownBin bds_28 := by intro b hb; simp [bds_28] at hb
theorem sub_28 : ∀ b ∈ bds_28, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_28] at hb
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_28] at hb
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_28 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 1 bds_28 (dagTraceF m_28 s_28 3 f_28) (cur_28 0) s_28 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 1 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1 (dagTraceF m_28 s_28 3 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 1 (dagTraceF m_28 s_28 3 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff0000
def s_29 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_29 : Nat := 0x170000
def ep_29 : Nat := 0x6000000000000001200000000000000140000
theorem epk_29 : ep_29 = edgePack 0xff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_29 : KnownBin bds_29 := by intro b hb; simp [bds_29] at hb
theorem sub_29 : ∀ b ∈ bds_29, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_29] at hb
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_29] at hb
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_29 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 1 bds_29 (dagTraceF m_29 s_29 3 f_29) (cur_29 0) s_29 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 1 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 3 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 3 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x2222222222222222
def s_30 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_30 : Nat := 0x2200020222
def ep_30 : Nat := 0x2020000000022000002200000002200020020000000000002020000000000000000000000000000000000
theorem epk_30 : ep_30 = edgePack 0x2222222222222222 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_9, s_9, 4, g_9)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_9
theorem sub_30 : ∀ b ∈ bds_30, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x4444444444444444
def s_31 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_31 : Nat := 0x40400040444
def ep_31 : Nat := 0x4004000000404000004400000000000040040000004040004040000000000000000000000000000000000
theorem epk_31 : ep_31 = edgePack 0x4444444444444444 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_10, s_10, 4, g_10)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_10
theorem sub_31 : ∀ b ∈ bds_31, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xa0a0a0a0a0a0a0a
def s_32 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_32 : Nat := 0x20002020a
def ep_32 : Nat := 0x2020800000002000002080000000200020008000000000000000000000002000202000000000000000000
theorem epk_32 : ep_32 = edgePack 0xa0a0a0a0a0a0a0a g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_11, s_11, 4, g_11)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_4
  · exact lb_11
theorem sub_32 : ∀ b ∈ bds_32, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_32_1 (Nat.sub p 32)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 43 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 43 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 43 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := nj_32_1
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0x5050505050505050
def s_33 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_33 : Nat := 0x10001000101050
def ep_33 : Nat := 0x104000000000000010400010001000100040000000000000000000100010001010000000000000000000
theorem epk_33 : ep_33 = edgePack 0x5050505050505050 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_12, s_12, 4, g_12)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_12
theorem sub_33 : ∀ b ∈ bds_33, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x303030303030303
def s_34 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_34 : Nat := 0x101010301030303
def ep_34 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_34 : ep_34 = edgePack 0x303030303030303 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_34 : ∀ b ∈ bds_34, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xc0c0c0c0c0c0c0c
def s_35 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_35 : Nat := 0x4040004040c
def ep_35 : Nat := 0x4000800000404000004080000000000040008000000000000000000000000000000000000040400040400
theorem epk_35 : ep_35 = edgePack 0xc0c0c0c0c0c0c0c g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_13, s_13, 4, g_13)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_13
theorem sub_35 : ∀ b ∈ bds_35, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x3030303030303030
def s_36 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_36 : Nat := 0x10003000101030
def ep_36 : Nat := 0x100000000020000010200010003000100020000000000000000000000000000000000010000000101000
theorem epk_36 : ep_36 = edgePack 0x3030303030303030 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_36 : ∀ b ∈ bds_36, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0x55005500550055
def s_37 : List Nat := [0x11001100110011, 0x5000500050005, 0x5500000055, 0x550055]
def g_37 : Nat := 0x11001500150055
def ep_37 : Nat := 0x4004000000004000000400000000000000000000000040004000000110010001000000000000000000000
theorem epk_37 : ep_37 = edgePack 0x55005500550055 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_37 : ∀ b ∈ bds_37, 0x55005500550055 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xaa00aa00aa00aa
def s_38 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_38 : Nat := 0x220002002a
def ep_38 : Nat := 0x2000800000022000000280000000000000000000000000002000800000022000200200000000000000000
theorem epk_38 : ep_38 = edgePack 0xaa00aa00aa00aa g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_15, s_15, 4, g_15)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_15
theorem sub_38 : ∀ b ∈ bds_38, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0x5500550055005500
def s_39 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_39 : Nat := 0x100050001001500
def ep_39 : Nat := 0x100000000400000014000000000000000000010005000100040001000000010010000000000000000000
theorem epk_39 : ep_39 = edgePack 0x5500550055005500 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_39 : ∀ b ∈ bds_39, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := fun _ => []
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 4 f_39) (cur_39 0) s_39 4 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 4 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xcc00cc00cc00cc
def s_40 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_40 : Nat := 0x40004004c
def ep_40 : Nat := 0x4004800000004000000480000000000000000000000040004000800000000000000000000000400040040
theorem epk_40 : ep_40 = edgePack 0xcc00cc00cc00cc g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_17, s_17, 4, g_17)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_3
  · exact lb_6
  · exact lb_17
theorem sub_40 : ∀ b ∈ bds_40, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_40_1 (Nat.sub p 32)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 43 bds_40 (dagTraceF m_40 s_40 6 f_40) (cur_40 0) s_40 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 43 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 43 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 43 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 43 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 43 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := nj_40_1
theorem lb_40 : LowerBin m_40 s_40 g_40 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0x3300330033003300
def s_41 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_41 : Nat := 0x100010001001300
def ep_41 : Nat := 0x120000000000000012000000000000000000010001000100020000000000000000000100010001001000
theorem epk_41 : ep_41 = edgePack 0x3300330033003300 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_18, s_18, 4, g_18)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_18
theorem sub_41 : ∀ b ∈ bds_41, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := fun _ => []
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 4 f_41) (cur_41 0) s_41 4 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 4 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xf000f000f000f
def s_42 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_42 : Nat := 0x100070007000f
def ep_42 : Nat := 0x6000800000006000000080000000000000000000000000000000000010002000200000001000400040000
theorem epk_42 : ep_42 = edgePack 0xf000f000f000f g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8), (m_21, s_21, 4, g_21)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_8
  · exact lb_21
theorem sub_42 : ∀ b ∈ bds_42, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_42_1 (Nat.sub p 32)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 43 bds_42 (dagTraceF m_42 s_42 6 f_42) (cur_42 0) s_42 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 43 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 43 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 43 (dagTraceF m_42 s_42 6 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 43 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 43 (dagTraceF m_42 s_42 6 f_42) cur_42) i = true := nj_42_1
theorem lb_42 : LowerBin m_42 s_42 g_42 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xf000f000f000f0
def s_43 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_43 : Nat := 0x10003000100070
def ep_43 : Nat := 0x4000000020000000600000000000000000000000000000000000100030001000200010000000100040
theorem epk_43 : ep_43 = edgePack 0xf000f000f000f0 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 4, g_19)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_43 : ∀ b ∈ bds_43, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := fun _ => []
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 4 f_43) (cur_43 0) s_43 4 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 4 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xf000f000f000f00
def s_44 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_44 : Nat := 0x100050001000700
def ep_44 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_44 : ep_44 = edgePack 0xf000f000f000f00 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 4, g_20)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_20
theorem sub_44 : ∀ b ∈ bds_44, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := fun _ => []
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 4 f_44) (cur_44 0) s_44 4 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 4 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0x555500005555
def s_45 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_45 : Nat := 0x51500001555
def ep_45 : Nat := 0x104000000000000000000000001000000040000005040000040000000010000010000000000000000000
theorem epk_45 : ep_45 = edgePack 0x555500005555 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_45 : ∀ b ∈ bds_45, 0x555500005555 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := fun _ => []
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 4 f_45) (cur_45 0) s_45 4 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 4 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0xaaaa0000aaaa
def s_46 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_46 : Nat := 0x220000022a
def ep_46 : Nat := 0x20800000000000000000000002200000028000000000000020800000022000002200000000000000000
theorem epk_46 : ep_46 = edgePack 0xaaaa0000aaaa g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_22, s_22, 4, g_22)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_22
theorem sub_46 : ∀ b ∈ bds_46, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := fun _ => []
def f_46 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 0 bds_46 (dagTraceF m_46 s_46 4 f_46) (cur_46 0) s_46 4 = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_46 g_46 ep_46 bds_46 0 (dagTraceF m_46 s_46 4 f_46) cur_46 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_46 : LowerBin m_46 s_46 g_46 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0x5555000055550000
def s_47 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_47 : Nat := 0x111000001150000
def ep_47 : Nat := 0x4000000000000000000000010000000140000010000000104000001110000011000000000000000000000
theorem epk_47 : ep_47 = edgePack 0x5555000055550000 g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 4, g_23)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_23
theorem sub_47 : ∀ b ∈ bds_47, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_47 : Nat → List (Nat × Nat) := fun _ => []
def f_47 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 0 bds_47 (dagTraceF m_47 s_47 4 f_47) (cur_47 0) s_47 4 = true := by decide +kernel
theorem nc_47 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_47 g_47 ep_47 bds_47 0 (dagTraceF m_47 s_47 4 f_47) cur_47 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_47 : LowerBin m_47 s_47 g_47 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0x333300003333
def s_48 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_48 : Nat := 0x13300001333
def ep_48 : Nat := 0x120000000000000000000000003200000020000001000000020000000000000000000000010000001000
theorem epk_48 : ep_48 = edgePack 0x333300003333 g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_48 : ∀ b ∈ bds_48, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 4 f_48) (cur_48 0) s_48 4 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 4 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0x3333000033330000
def s_49 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_49 : Nat := 0x111000001130000
def ep_49 : Nat := 0x2000000000000000000000010000000120000010000000102000000000000000000000111000001100000
theorem epk_49 : ep_49 = edgePack 0x3333000033330000 g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 4, g_25)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_25
theorem sub_49 : ∀ b ∈ bds_49, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := fun _ => []
def f_49 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 0 bds_49 (dagTraceF m_49 s_49 4 f_49) (cur_49 0) s_49 4 = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_49 g_49 ep_49 bds_49 0 (dagTraceF m_49 s_49 4 f_49) cur_49 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_49 : LowerBin m_49 s_49 g_49 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xf0f00000f0f
def s_50 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_50 : Nat := 0x5070000070f
def ep_50 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_50 : ep_50 = edgePack 0xf0f00000f0f g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_50 : ∀ b ∈ bds_50, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := fun _ => []
def f_50 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 0 bds_50 (dagTraceF m_50 s_50 4 f_50) (cur_50 0) s_50 4 = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_50 g_50 ep_50 bds_50 0 (dagTraceF m_50 s_50 4 f_50) cur_50 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_50 : LowerBin m_50 s_50 g_50 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xf0f00000f0f0000
def s_51 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_51 : Nat := 0x101000001070000
def ep_51 : Nat := 0x6000000000000000000000000000000060000000000000000000001010000010200000101000001040000
theorem epk_51 : ep_51 = edgePack 0xf0f00000f0f0000 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_27, s_27, 4, g_27)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_27
theorem sub_51 : ∀ b ∈ bds_51, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_51 : Nat → List (Nat × Nat) := fun _ => []
def f_51 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 0 bds_51 (dagTraceF m_51 s_51 4 f_51) (cur_51 0) s_51 4 = true := by decide +kernel
theorem nc_51 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_51 g_51 ep_51 bds_51 0 (dagTraceF m_51 s_51 4 f_51) cur_51 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_51 : LowerBin m_51 s_51 g_51 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0xff000000ff
def s_52 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_52 : Nat := 0x370000007f
def ep_52 : Nat := 0x4800000000000000000000000000000000000000040000000800000032000000200000000400000040
theorem epk_52 : ep_52 = edgePack 0xff000000ff g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_52 : ∀ b ∈ bds_52, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_52 : Nat → List (Nat × Nat) := fun _ => []
def f_52 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 0 bds_52 (dagTraceF m_52 s_52 4 f_52) (cur_52 0) s_52 4 = true := by decide +kernel
theorem nc_52 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_52 g_52 ep_52 bds_52 0 (dagTraceF m_52 s_52 4 f_52) cur_52 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_52 : LowerBin m_52 s_52 g_52 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xff000000ff0000
def s_53 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_53 : Nat := 0x11000000170000
def ep_53 : Nat := 0x6000000000000000000000000000000000000000000000006000000110000001200000011000000140000
theorem epk_53 : ep_53 = edgePack 0xff000000ff0000 g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_29, s_29, 4, g_29)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_29
theorem sub_53 : ∀ b ∈ bds_53, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_53 : Nat → List (Nat × Nat) := fun _ => []
def f_53 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 0 bds_53 (dagTraceF m_53 s_53 4 f_53) (cur_53 0) s_53 4 = true := by decide +kernel
theorem nc_53 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_53 g_53 ep_53 bds_53 0 (dagTraceF m_53 s_53 4 f_53) cur_53 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_53 : LowerBin m_53 s_53 g_53 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0x55555555
def s_54 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_54 : Nat := 0x1151555
def ep_54 : Nat := 0x14400000000000140040000000000104040000000000011010000000000000000000
theorem epk_54 : ep_54 = edgePack 0x55555555 g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_16, s_16, 4, g_16), (m_23, s_23, 4, g_23)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_16
  · exact lb_23
theorem sub_54 : ∀ b ∈ bds_54, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_54_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_54_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_54 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_54_1 (Nat.sub p 32)) (cc_54_0 p) (Nat.blt p 32)
def f_54 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 m_54 g_54 ep_54 43 bds_54 (dagTraceF m_54 s_54 6 f_54) (cur_54 0) s_54 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_0 : treeBlockF 0 32 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 43 (dagTraceF m_54 s_54 6 f_54) cur_54) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_54_1 : treeBlockF 32 43 (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 43 (dagTraceF m_54 s_54 6 f_54) cur_54) = true := by decide +kernel
theorem nj_54_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 43 (dagTraceF m_54 s_54 6 f_54) cur_54) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_54_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_54_1 h1 h2)
theorem nc_54 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_54 g_54 ep_54 bds_54 43 (dagTraceF m_54 s_54 6 f_54) cur_54) i = true := nj_54_1
theorem lb_54 : LowerBin m_54 s_54 g_54 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def m_55 : Nat := 0xaaaaaaaa
def s_55 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_55 : Nat := 0x2022a
def ep_55 : Nat := 0x2280000000000020028000000000002020800000000000202200000000000000000
theorem epk_55 : ep_55 = edgePack 0xaaaaaaaa g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11), (m_15, s_15, 4, g_15), (m_22, s_22, 4, g_22)]
theorem kn_55 : KnownBin bds_55 := by
  intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_11
  · exact lb_15
  · exact lb_22
theorem sub_55 : ∀ b ∈ bds_55, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_55_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_55_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_55 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_55_1 (Nat.sub p 32)) (cc_55_0 p) (Nat.blt p 32)
def f_55 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 43 bds_55 (dagTraceF m_55 s_55 6 f_55) (cur_55 0) s_55 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_0 : treeBlockF 0 32 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 43 (dagTraceF m_55 s_55 6 f_55) cur_55) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_1 : treeBlockF 32 43 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 43 (dagTraceF m_55 s_55 6 f_55) cur_55) = true := by decide +kernel
theorem nj_55_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 43 (dagTraceF m_55 s_55 6 f_55) cur_55) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_55_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_55_1 h1 h2)
theorem nc_55 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 43 (dagTraceF m_55 s_55 6 f_55) cur_55) i = true := nj_55_1
theorem lb_55 : LowerBin m_55 s_55 g_55 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0x33333333
def s_56 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_56 : Nat := 0x1131333
def ep_56 : Nat := 0x12200000000000120020000000000102020000000000000000000000000001101000
theorem epk_56 : ep_56 = edgePack 0x33333333 g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_14, s_14, 4, g_14), (m_18, s_18, 4, g_18), (m_25, s_25, 4, g_25)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_14
  · exact lb_18
  · exact lb_25
theorem sub_56 : ∀ b ∈ bds_56, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_56_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_56_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_56 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_56_1 (Nat.sub p 32)) (cc_56_0 p) (Nat.blt p 32)
def f_56 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 43 bds_56 (dagTraceF m_56 s_56 6 f_56) (cur_56 0) s_56 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_0 : treeBlockF 0 32 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 43 (dagTraceF m_56 s_56 6 f_56) cur_56) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_56_1 : treeBlockF 32 43 (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 43 (dagTraceF m_56 s_56 6 f_56) cur_56) = true := by decide +kernel
theorem nj_56_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 43 (dagTraceF m_56 s_56 6 f_56) cur_56) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_56_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_56_1 h1 h2)
theorem nc_56 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_56 g_56 ep_56 bds_56 43 (dagTraceF m_56 s_56 6 f_56) cur_56) i = true := nj_56_1
theorem lb_56 : LowerBin m_56 s_56 g_56 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0xcccccccc
def s_57 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_57 : Nat := 0x4044c
def ep_57 : Nat := 0x4480000000000040048000000000004040800000000000000000000000000040440
theorem epk_57 : ep_57 = edgePack 0xcccccccc g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_13, s_13, 4, g_13), (m_17, s_17, 4, g_17), (m_24, s_24, 4, g_24)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_13
  · exact lb_17
  · exact lb_24
theorem sub_57 : ∀ b ∈ bds_57, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_57_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_57_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_57 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_57_1 (Nat.sub p 32)) (cc_57_0 p) (Nat.blt p 32)
def f_57 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_57 : dagCheckRootsV4 m_57 g_57 ep_57 43 bds_57 (dagTraceF m_57 s_57 6 f_57) (cur_57 0) s_57 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_0 : treeBlockF 0 32 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 43 (dagTraceF m_57 s_57 6 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_1 : treeBlockF 32 43 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 43 (dagTraceF m_57 s_57 6 f_57) cur_57) = true := by decide +kernel
theorem nj_57_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 43 (dagTraceF m_57 s_57 6 f_57) cur_57) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_57_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_57_1 h1 h2)
theorem nc_57 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 43 (dagTraceF m_57 s_57 6 f_57) cur_57) i = true := nj_57_1
theorem lb_57 : LowerBin m_57 s_57 g_57 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_57 kn_57 sub_57 gl_57 rc_57 nc_57

def m_58 : Nat := 0xf0f0f0f
def s_58 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_58 : Nat := 0x107070f
def ep_58 : Nat := 0x6080000000000060008000000000000000000000000010202000000000001040400
theorem epk_58 : ep_58 = edgePack 0xf0f0f0f g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13), (m_20, s_20, 4, g_20), (m_27, s_27, 4, g_27)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_20
  · exact lb_27
theorem sub_58 : ∀ b ∈ bds_58, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_58_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_58_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_58 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_58_1 (Nat.sub p 32)) (cc_58_0 p) (Nat.blt p 32)
def f_58 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 m_58 g_58 ep_58 43 bds_58 (dagTraceF m_58 s_58 6 f_58) (cur_58 0) s_58 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_0 : treeBlockF 0 32 (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 43 (dagTraceF m_58 s_58 6 f_58) cur_58) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58_1 : treeBlockF 32 43 (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 43 (dagTraceF m_58 s_58 6 f_58) cur_58) = true := by decide +kernel
theorem nj_58_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 43 (dagTraceF m_58 s_58 6 f_58) cur_58) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_58_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_58_1 h1 h2)
theorem nc_58 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 43 (dagTraceF m_58 s_58 6 f_58) cur_58) i = true := nj_58_1
theorem lb_58 : LowerBin m_58 s_58 g_58 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def m_59 : Nat := 0xf0f0f0f0
def s_59 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_59 : Nat := 0x101070
def ep_59 : Nat := 0x10600000000000100060000000000000000000000000001010200000000000101040
theorem epk_59 : ep_59 = edgePack 0xf0f0f0f0 g_59 := by decide +kernel
def bds_59 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12), (m_14, s_14, 4, g_14), (m_19, s_19, 4, g_19), (m_26, s_26, 4, g_26)]
theorem kn_59 : KnownBin bds_59 := by
  intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_19
  · exact lb_26
theorem sub_59 : ∀ b ∈ bds_59, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_59 : ∀ b ∈ bds_59, canon b.1 g_59 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_59_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_59_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_59 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_59_1 (Nat.sub p 32)) (cc_59_0 p) (Nat.blt p 32)
def f_59 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_59 : dagCheckRootsV4 m_59 g_59 ep_59 43 bds_59 (dagTraceF m_59 s_59 6 f_59) (cur_59 0) s_59 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_0 : treeBlockF 0 32 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 43 (dagTraceF m_59 s_59 6 f_59) cur_59) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_1 : treeBlockF 32 43 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 43 (dagTraceF m_59 s_59 6 f_59) cur_59) = true := by decide +kernel
theorem nj_59_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 43 (dagTraceF m_59 s_59 6 f_59) cur_59) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_59_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_59_1 h1 h2)
theorem nc_59 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 43 (dagTraceF m_59 s_59 6 f_59) cur_59) i = true := nj_59_1
theorem lb_59 : LowerBin m_59 s_59 g_59 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_59 kn_59 sub_59 gl_59 rc_59 nc_59

def m_60 : Nat := 0xf0f0f0f00000000
def s_60 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_60 : Nat := 0x101050700000000
def ep_60 : Nat := 0x406000000000000000200000000000000000000000001010002000000000101050400000000
theorem epk_60 : ep_60 = edgePack 0xf0f0f0f00000000 g_60 := by decide +kernel
def bds_60 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 4, g_21)]
theorem kn_60 : KnownBin bds_60 := by
  intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_60 : ∀ b ∈ bds_60, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_60 : ∀ b ∈ bds_60, canon b.1 g_60 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_60 : Nat → List (Nat × Nat) := fun _ => []
def f_60 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_60 : dagCheckRootsV4 m_60 g_60 ep_60 0 bds_60 (dagTraceF m_60 s_60 4 f_60) (cur_60 0) s_60 4 = true := by decide +kernel
theorem nc_60 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_60 g_60 ep_60 bds_60 0 (dagTraceF m_60 s_60 4 f_60) cur_60 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_60 : LowerBin m_60 s_60 g_60 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_60 kn_60 sub_60 gl_60 rc_60 nc_60

def m_61 : Nat := 0xff00ff
def s_61 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_61 : Nat := 0x17007f
def ep_61 : Nat := 0x680000000000000000000000000006000800000000001200200000000000140040
theorem epk_61 : ep_61 = edgePack 0xff00ff g_61 := by decide +kernel
def bds_61 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15), (m_17, s_17, 4, g_17), (m_19, s_19, 4, g_19), (m_29, s_29, 4, g_29)]
theorem kn_61 : KnownBin bds_61 := by
  intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_19
  · exact lb_29
theorem sub_61 : ∀ b ∈ bds_61, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_61 : ∀ b ∈ bds_61, canon b.1 g_61 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_61_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_61_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_61 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_61_1 (Nat.sub p 32)) (cc_61_0 p) (Nat.blt p 32)
def f_61 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_61 : dagCheckRootsV4 m_61 g_61 ep_61 43 bds_61 (dagTraceF m_61 s_61 6 f_61) (cur_61 0) s_61 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_61_0 : treeBlockF 0 32 (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 43 (dagTraceF m_61 s_61 6 f_61) cur_61) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_61_1 : treeBlockF 32 43 (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 43 (dagTraceF m_61 s_61 6 f_61) cur_61) = true := by decide +kernel
theorem nj_61_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 43 (dagTraceF m_61 s_61 6 f_61) cur_61) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_61_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_61_1 h1 h2)
theorem nc_61 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 43 (dagTraceF m_61 s_61 6 f_61) cur_61) i = true := nj_61_1
theorem lb_61 : LowerBin m_61 s_61 g_61 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_61 kn_61 sub_61 gl_61 rc_61 nc_61

def m_62 : Nat := 0xff00ff00
def s_62 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_62 : Nat := 0x1001700
def ep_62 : Nat := 0x16000000000000000000000000000100060000000000010012000000000001001400
theorem epk_62 : ep_62 = edgePack 0xff00ff00 g_62 := by decide +kernel
def bds_62 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16), (m_18, s_18, 4, g_18), (m_20, s_20, 4, g_20), (m_28, s_28, 4, g_28)]
theorem kn_62 : KnownBin bds_62 := by
  intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_18
  · exact lb_20
  · exact lb_28
theorem sub_62 : ∀ b ∈ bds_62, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_62 : ∀ b ∈ bds_62, canon b.1 g_62 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_62_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_62_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_62 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_62_1 (Nat.sub p 32)) (cc_62_0 p) (Nat.blt p 32)
def f_62 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_62 : dagCheckRootsV4 m_62 g_62 ep_62 43 bds_62 (dagTraceF m_62 s_62 6 f_62) (cur_62 0) s_62 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_62_0 : treeBlockF 0 32 (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 43 (dagTraceF m_62 s_62 6 f_62) cur_62) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_62_1 : treeBlockF 32 43 (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 43 (dagTraceF m_62 s_62 6 f_62) cur_62) = true := by decide +kernel
theorem nj_62_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 43 (dagTraceF m_62 s_62 6 f_62) cur_62) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_62_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_62_1 h1 h2)
theorem nc_62 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 43 (dagTraceF m_62 s_62 6 f_62) cur_62) i = true := nj_62_1
theorem lb_62 : LowerBin m_62 s_62 g_62 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_62 kn_62 sub_62 gl_62 rc_62 nc_62

def m_63 : Nat := 0xff00ff00000000
def s_63 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_63 : Nat := 0x11003700000000
def ep_63 : Nat := 0x26000000000000000000000000000000040000000000110032000000000011000400000000
theorem epk_63 : ep_63 = edgePack 0xff00ff00000000 g_63 := by decide +kernel
def bds_63 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 4, g_21)]
theorem kn_63 : KnownBin bds_63 := by
  intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_21
theorem sub_63 : ∀ b ∈ bds_63, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_63 : ∀ b ∈ bds_63, canon b.1 g_63 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_63 : Nat → List (Nat × Nat) := fun _ => []
def f_63 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_63 : dagCheckRootsV4 m_63 g_63 ep_63 0 bds_63 (dagTraceF m_63 s_63 4 f_63) (cur_63 0) s_63 4 = true := by decide +kernel
theorem nc_63 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_63 g_63 ep_63 bds_63 0 (dagTraceF m_63 s_63 4 f_63) cur_63 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_63 : LowerBin m_63 s_63 g_63 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_63 kn_63 sub_63 gl_63 rc_63 nc_63

def m_64 : Nat := 0xffff
def s_64 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_64 : Nat := 0x177f
def ep_64 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_64 : ep_64 = edgePack 0xffff g_64 := by decide +kernel
def bds_64 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 4, g_22), (m_24, s_24, 4, g_24), (m_26, s_26, 4, g_26), (m_28, s_28, 4, g_28)]
theorem kn_64 : KnownBin bds_64 := by
  intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_24
  · exact lb_26
  · exact lb_28
theorem sub_64 : ∀ b ∈ bds_64, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_64 : ∀ b ∈ bds_64, canon b.1 g_64 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_64_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_64_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_64 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_64_1 (Nat.sub p 32)) (cc_64_0 p) (Nat.blt p 32)
def f_64 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_64 : dagCheckRootsV4 m_64 g_64 ep_64 43 bds_64 (dagTraceF m_64 s_64 6 f_64) (cur_64 0) s_64 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_64_0 : treeBlockF 0 32 (dagCheckNodeV4 m_64 g_64 ep_64 bds_64 43 (dagTraceF m_64 s_64 6 f_64) cur_64) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_64_1 : treeBlockF 32 43 (dagCheckNodeV4 m_64 g_64 ep_64 bds_64 43 (dagTraceF m_64 s_64 6 f_64) cur_64) = true := by decide +kernel
theorem nj_64_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_64 g_64 ep_64 bds_64 43 (dagTraceF m_64 s_64 6 f_64) cur_64) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_64_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_64_1 h1 h2)
theorem nc_64 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_64 g_64 ep_64 bds_64 43 (dagTraceF m_64 s_64 6 f_64) cur_64) i = true := nj_64_1
theorem lb_64 : LowerBin m_64 s_64 g_64 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_64 kn_64 sub_64 gl_64 rc_64 nc_64

def m_65 : Nat := 0xffff0000
def s_65 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_65 : Nat := 0x1170000
def ep_65 : Nat := 0x160000000000000106000000000000011200000000000001140000
theorem epk_65 : ep_65 = edgePack 0xffff0000 g_65 := by decide +kernel
def bds_65 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 4, g_23), (m_25, s_25, 4, g_25), (m_27, s_27, 4, g_27), (m_29, s_29, 4, g_29)]
theorem kn_65 : KnownBin bds_65 := by
  intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_25
  · exact lb_27
  · exact lb_29
theorem sub_65 : ∀ b ∈ bds_65, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_65 : ∀ b ∈ bds_65, canon b.1 g_65 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_65_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_65_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_65 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_65_1 (Nat.sub p 32)) (cc_65_0 p) (Nat.blt p 32)
def f_65 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_65 : dagCheckRootsV4 m_65 g_65 ep_65 43 bds_65 (dagTraceF m_65 s_65 6 f_65) (cur_65 0) s_65 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_0 : treeBlockF 0 32 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 43 (dagTraceF m_65 s_65 6 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_1 : treeBlockF 32 43 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 43 (dagTraceF m_65 s_65 6 f_65) cur_65) = true := by decide +kernel
theorem nj_65_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 43 (dagTraceF m_65 s_65 6 f_65) cur_65) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_65_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_65_1 h1 h2)
theorem nc_65 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 43 (dagTraceF m_65 s_65 6 f_65) cur_65) i = true := nj_65_1
theorem lb_65 : LowerBin m_65 s_65 g_65 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_65 kn_65 sub_65 gl_65 rc_65 nc_65

def m_66 : Nat := 0x5555555555555555
def s_66 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_66 : Nat := 0x111051501151555
def ep_66 : Nat := 0x4104000000404000014400010001000140040010005040104040001110010011010000000000000000000
theorem epk_66 : ep_66 = edgePack 0x5555555555555555 g_66 := by decide +kernel
def bds_66 : List (Nat × List Nat × Nat × Nat) := [(m_54, s_54, 7, g_54), (m_33, s_33, 5, g_33), (m_37, s_37, 5, g_37), (m_45, s_45, 5, g_45), (m_39, s_39, 5, g_39), (m_31, s_31, 5, g_31), (m_47, s_47, 5, g_47), (m_5, s_5, 4, g_5), (m_1, s_1, 4, g_1), (m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12)]
theorem kn_66 : KnownBin bds_66 := by
  intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_54
  · exact lb_33
  · exact lb_37
  · exact lb_45
  · exact lb_39
  · exact lb_31
  · exact lb_47
  · exact lb_5
  · exact lb_1
  · exact lb_10
  · exact lb_12
theorem sub_66 : ∀ b ∈ bds_66, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_66 : ∀ b ∈ bds_66, canon b.1 g_66 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_66_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b892b323e646c48d811b0236046428c811902282bfd574acdb396b32a8b4ba67f60d4a9a8030146000be0944e288051009e113421ea0199002c0001 0x2024406928039241f0282524f2424b212471e2430394f0694b03947069430392f0692b039270692304a4f04a4b04a4704a430394f0694b03947069430392f0492b03927049230394f0694b03947069430a85c18050162440692803924150280a8241a24f1924b17247142430394f0694b03947069430392f0692b03927069230a84f0a84b0a8470a8430a82f0a82b0a8270a823068133835f3735b323572e35303a5f06a5b03a5706a5303a4503a3f06a3b03a3706a330595e2d15c261561d1540493e1c13c1b1340692e1301803c5e03c5d07b5d07b5504a5904a5104a4904a4104a3a07a3603959039510394d0394507c5f07c5b07c5707c5304b5b04b5304b4b04b4a07b4604b4303a5f05a5e03a5b03a5a03a571125603a5303a5203a4f03a4b03a4a03a4707a4603a4303a3f04a3e03a3d0395f0395b03957039530394f0394b039470394303939039330393105c5e08c5a08c5605c520695a07956049490494106939069310392d08c5f07c5b08c5707c5303a5f06a5b06a5a03a5708a5606a5303a4f06a4b03a4706a4303a3d0595e089560f1460492e07b4f07b4b07b4707b4307a3a0394f0394b0894a0394703946039430393f0393b03937039330884f0884b08847088430783f0783b07837078330381b07c5f07c5b07c5707c5308b5a05b5207b4a07a4a0395f0395b0895a0395703956039530394f0394b03947039430393d039210d03004b6003a6c06a600b16c0496804164049600595c081540314404a5004c5e04c5d0935d0435508b4d0834503a5903a5104a4904a410395d03955069490694103a500505004b500695005c5e0645a0445605c5207b5a0335604b4e04b4d03a4903a4104a3904a3106939069310392d0392508c5f07c5b0a45707c5304b5b04b5304b4b04b4303a5f06a5b03a5706a5303a4f06a4b03a4706a4303a3f03a3d03a350495f0595e0495b0495a049570715604953049520494f0494b0494a0494702146049430393f0393e0393dc134fbf34bba347b4343b224fb124b9e247912438f23f8923b88237862338414f7e14b7d1477b1436f13f6613b3a137121331012f0e12b0c127011230001f 15 32767 6 63 11 2047 20 1048575
def cc_66_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1028019b15fdc57a15c052153064b052814a011453c24e04350cc05262868c1a006801a0058416004840438100040010004000040000000 0x3e02480268fc171e82a068440d0581ed3c3da3d524fa84974491e692187a3b0f46e0e53c1ca5cc14a0728e0e5181ca18393b0725e0e4ac1c93839239609f2812e3823c40430d0770c0be1015c1027780460f17c1e2f03c5bca8b40f15c1e2b03c530b8a41ed7c3dab83b4f0769c1ad37192fe125bba4af5c94c1d2783a4b074920e91c1d2184a410f4761e8dc1caf8395bac2b40e55c1cab03953072760e4e41c988392f072560e49c1c918384276080165b160b23915409278680602cb62b16409298124f0449a19018462a8601402cae2a1540927860061a00a3646c074d81a981a8b60595c522a8124f19830170180b2b880550249e16018094880e490a8140595c502a8124f0a80c09814626a81a8e01d1a0596c4e2c812530249e301345e070500602d2785a4b0b48e1690c1ca78594b0728e1650c1c978692b0724e1a48d19ae0395c0d2a0a814101220692807248a00a0252c84a515849aac9254922a7241072ba1a5641caa869510729a1a5241ca286941466b80e57034a822050 14 16383 6 63 11 2047 19 524287
def cc_66_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0b44c8b02c02c4a89ec52922481204810240100400b524881200802006218060090200801100400 0x2f82652040078d981182f03051040b44a80e49024984f030b46b012d00251850030130993c102e2b405d60096a16c9701d2c03a54094a1649103494039249a0a1600a01e2f05c520769c1ad341cab039550729c1a5341c214c0400d2900e512982e52050a04881a4a01c924f0289c0480e5181ca283944924b92094034224603c8a0681a0b200103e044 10 1023 4 15 11 2047 19 524287
def cc_66_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4c7073af4a0ad7a21e807905d837601d417015c006e09b8068195d153113c44f013c04b112814a010881c9838e0e0020608000470004000 0x5c5f07c5b8345705c5305b5f08b5b08b5705b5307b4f8134b08b4707b4303a5f05a5e03a5d03a5703a5505a5305a5203a4f06a4b06a4a03a475624606a4303a3f06a3b06a3a03a3708a3606a330395703956039550694f0694b0694a069477f146069430693f0493e0693b0693706933049320592f0592e0592d03c5f03c5e06c5d03b5f07b5d03b5b03b5703b5503b5305b4f07b4d07b4b07b4707b4505b4303a5f03a5b03a5903a5703a5304a5105a4f08a4b08a4705a4307a3f07a3b07a3707a330395f0395e0395d0394f0394e0394b039490394305942039410393f0393b0793a0393703936039330392f0392b0892a03927039260392303c5e03c5205b5e05b5205b4e05b4d04a4904a4107a3d08a350395d0595a05956039550694906941069390693105c5f05c5b05c5705c5305b5f05b5b05b5705b5307b4f08b4b08b4707b4303a5f03a5d05a5b05a5a03a5705a5603a5503a4f06a4b03a4706a4303a3f06a3b03a3706a330395f0395e0395d0594f0594b0594a059477c146059430593f0493e0593b0593705933049320592f0692e0592d04a5904a510395d0395903955039510394d039457935404b4804a4808a4404a387636c04a380396c069607506004b44049487325404a487224406928039247102805b5e7a3567825f7725b742577025304a390395f0395b039570395303949039350392f0392b039270392306a5803a5406958079540493c0693807934049306c46c0796c069606b0600394c6935406a3803a340493c0693807934049306803807c5f07c576e35f6d35b6a3576735307b4b07b4703a5f06a5b06a5a03a5707a5606a5303a4d03a4703a4503a3f06a3b03a3706a330695f0595e0695b0695a069570795606953059520394703946039450693f0493e0693b06937069330493207c5d07c5503b5603b5506b4a06b46622595c25104a3904a310395d0395503939039316445803c5404a400695803954550406256805d6008a5c03a5803a5404a505405052030 14 16383 6 63 11 2047 20 1048575
def cc_66_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1a77c1ed0a5a00b4016802ca1d940b0894f4a7e84bd08ab4e7b9b66344a660aca0988330c15c9499811089f8a389a4e8c3b885c60b800f201c0800e 0x4c5db035d05b4f08b4b08b4705b4305a428c23a0395d069510594f0894b08947059437413f6a13b5d137321339f05004a4b0594f0594b05947059430492f0492305b5e05b5a05b5605b5204b4e04b4d04a5a05a5604a4904a4104a3904a310394d0694903945069417313d6913959135311315a45804a40990400595c201540493c9701805b4b05b4705b4304a4b04a4a05a4604a3b04a330594f0594b05947059439b13f9a13b98137961330492f0492305b4f05b4b05b4705b4304a4b04a3b04a330594f0594b059470693f0693b06937069330492f0492305b4f05b4b05b4705b4304a4b04a3b04a330394b03947039430393f0393b03937039330392f0392305b4f05b4b05b4705b4304a4b04a3b04a330594f0594b05947059437113f6813b581372f1330492f049230983f0983b0983709833048230981f0981b098170981305c5f05c5b05c5705c5304b5b04b5a05b5604b4b04b4304a4f04a4d9d24c04a4b04a4a04a479c24604a459524404a4304a3f04a3e04a3d0595f0595b05957059537014f6714b571472e1430493f049330492f0392d0492b0492a06929941280492704926039259312404923049210482a920280794f0794b07947079430884f0884b08847088430781f0781b078170781308c5605b5e08b560795f0795b079570795306939039359003804b6004a6804a6005a5c8b25405a4e04a4204c5d04a5d05a4e04a420395d8d05004a5004c5e04c5d08b4d8b34504a4904a410395d06959039550695108c5f8e45704b5b04b5a8c35604b5304a5f05a5e04a5b04a5a04a578a25604a5304a520795f8115b07957089530794b079470493f0493d07935049330492f0392d0492b069290492703925049230492108c5a05c5208b5f08b5a08b5708b5604b4d08a5a0795f0895b07957089530394d069410793b079370792d04a5904a5104a4904a410395d0695903955069510794d0794504b5b04b5305a5e8725604a3e0795f0795b07957079530493f04933069290392505b4f05b4b05b4705b4305a4f05a4b05a4705a4307a3f07a3b07a3707a330394b0594a0394703946039430393f0393b03937039330392f0392b0392703923058430783f0783b07837078330882f0882b08827088230381b03c5f05c5e03c5d05b5f05b5d05b5b05b5707b5505b5303b4f03b4d03b4b03b4707b4503b4305a5f05a5b05a5705a5303a4f03a4b04a4903a4703a4303a4107a3f07a3b07a3707a330395b0595a03959039570395603953039510394703946039450393f0393b03937039330392f0392b03927039230384a8504803a6c06a600696803964039548014407a4406a3803a340494c0493c0693882134049300695003c5a03c5607b5a8035606b4e06b4d04a4904a410395d0395505949059410693906931 15 32767 6 63 11 2047 20 1048575
def cc_66_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb13dc4f217b45c5a2e4cb416a0c9c321d57159a095744c6627289c027009c027009422500940201480020007c11e047801e007411718017 0x8b6c04b608b25408a4404b6808b6408b4405a4407a6c06a6003964079548014406a6807a6407a540396c0395c05b5f05b5e05b5d05b4f05b4e05b4208a5fbe25b04a5908a57bd25304a5105a4f08a4b08a4705a4308a3d8e23b08a3708a350795f0395dbc15b069590795703955bb153069510594f0794d8314b0794707945059430793b079370792f0892b079270a12304a4f04a4b04a4704a430594f0594b05947059430492f0492b049270492305b460594f0594b059470594305a4f05a4b05a4705a430594f0594b05947059430692f0692b069270692303a4f03a4b03a4703a430594f0594b05947059430392f0392b039270392305a4f05a4b05a4705a430594f0594b05947059430792f0792b0792707923058430882f0882b08827088230781f0781b078170781305c5605b5e05a5f05a5b05a5705a5304a39b9238b82340595f0595b059570595306939b713803935b61340792f0792b0792707923b503804c5904c5105b4e05b4205a4a0395d06959039550695104c5e05b5f05b5b05b5705b53b334505a5a0595f0595b059570595306949039457813f6e13b631373813305c5f08c5b08c5705c5305b5e04b5304b5204b4b04b4a08b4604b4304a4f04a4b04a4a04a4708a4604a4304a3f04a3e04a3d0595f0895b08957059537714f6d14b61147371430493f049330492f0392d0492b069290492703925049230492104c5a04c5608b5a08b560394d0694903945069416c13936131ad14cac1400585c048540483caa02ca9024a4010a2034a2014a41240585c04854a304ca10440483c05b4f08b4b08b4705b4305a428d23a0594f0894b08947059437513f6b13b5e137331330484baf03fae03bab037a8033a701fa601ba5017a0013 14 16383 6 63 11 2047 20 1048575
def cc_66_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1d9a45812 0x5b5a05b5705b5605b4705b46c034505a5f05a5b05a5705a5305a4f05a4b04a4905a4705a4304a4108a3b08a370595f0595d0595b0595707955059530594f0394d0594b06949059470394505943059410793b079370792f0892b079270892305b5e05b4e04a5904a5108a350395d0695903955069510594d0794505c5ec035605a5f08a5b08a5705a5308a4504a390595f0795b079570595306939039350792f0792b0792707923 11 2047 6 63 11 2047 20 1048575
def cur_66 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_66_6 (Nat.sub p 192)) (cc_66_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_66_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_66_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_66_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_66_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_66_0 p) (Nat.blt p 32)
def f_66 : Nat → Nat × Nat := unpackForestF 0x5a7e0356016977696eed29dd95bbb2a602d1ed51c5aa34b52716a4d2d41c00b43b368a0293c0525cfb5da007f400eeb0a656140a006f520b2a41250033a003f4006e800bd0924a1099440528422500139f0a00291e4926492469627f2c4ee64204b137970312c4ce49224912892249240a00521c80380147f1515e3428453568b68b14958051d80a37874ac028ce14240094f7f8af044d1fda5c03567f28c0252c04a3be14601286e0d59e5aa3825f704b6eadb1d43038257714a8e2911c414382530127eced7d9dadb5c6c6b0c0ced5da1aa34038676a6024ecee2d324583b4bec55a0ed2daf4605f098bc180ed2bac568584b8b4d6161222c0283b4a676568f1279e24b520b8a4140f123a72444e0509c090f1219e14a3c09e7812d212e242503c08e8a0f1141a1e0433c05e780acf0139e9343d0b87c090f42a1e0233b080024dce4aa09b5f136b6671b0ccb61a014330c026d5cbdaa179342f07026d4c4cae13a4d27492541409d2294028274822655879278f24b226b84414079238fa441f0503c90c4caa0993c132682893c51258c0501448e2a91054140a24313030024cc452b0092f0f28c024ac3418009270b2d80515c21ae84345022ac07168142801c56036ac0451804918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_66 : dagCheckRootsV4 m_66 g_66 ep_66 194 bds_66 (dagTraceF m_66 s_66 8 f_66) (cur_66 0) s_66 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_0 : treeBlockF 0 32 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_1 : treeBlockF 32 64 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_2 : treeBlockF 64 96 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_3 : treeBlockF 96 128 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_4 : treeBlockF 128 160 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_5 : treeBlockF 160 192 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66_6 : treeBlockF 192 194 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
theorem nj_66_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_66_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_66_1 h1 h2)
theorem nj_66_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join nj_66_1 (fun _ h1 h2 => treeBlockF_at nb_66_2 h1 h2)
theorem nj_66_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join nj_66_2 (fun _ h1 h2 => treeBlockF_at nb_66_3 h1 h2)
theorem nj_66_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join nj_66_3 (fun _ h1 h2 => treeBlockF_at nb_66_4 h1 h2)
theorem nj_66_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join nj_66_4 (fun _ h1 h2 => treeBlockF_at nb_66_5 h1 h2)
theorem nj_66_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := block_join nj_66_5 (fun _ h1 h2 => treeBlockF_at nb_66_6 h1 h2)
theorem nc_66 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 194 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := nj_66_6
theorem lb_66 : LowerBin m_66 s_66 g_66 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_66 kn_66 sub_66 gl_66 rc_66 nc_66

def m_67 : Nat := 0xaaaaaaaaaaaaaaaa
def s_67 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_67 : Nat := 0x220002022a
def ep_67 : Nat := 0x2020800000022000002280000002200020028000000000002020800000022000202200000000000000000
theorem epk_67 : ep_67 = edgePack 0xaaaaaaaaaaaaaaaa g_67 := by decide +kernel
def bds_67 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 7, g_32), (m_55, s_55, 7, g_55), (m_38, s_38, 5, g_38)]
theorem kn_67 : KnownBin bds_67 := by
  intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_32
  · exact lb_55
  · exact lb_38
theorem sub_67 : ∀ b ∈ bds_67, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_67 : ∀ b ∈ bds_67, canon b.1 g_67 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_67 : Nat → List (Nat × Nat) := fun _ => []
def f_67 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_67 : dagCheckRootsV4 m_67 g_67 ep_67 0 bds_67 (dagTraceF m_67 s_67 7 f_67) (cur_67 0) s_67 7 = true := by decide +kernel
theorem nc_67 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_67 g_67 ep_67 bds_67 0 (dagTraceF m_67 s_67 7 f_67) cur_67 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_67 : LowerBin m_67 s_67 g_67 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_67 kn_67 sub_67 gl_67 rc_67 nc_67

def m_68 : Nat := 0x3333333333333333
def s_68 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_68 : Nat := 0x111013301131333
def ep_68 : Nat := 0x2120000000022000012200010003200120020010001000102020000000000000000000111010001101000
theorem epk_68 : ep_68 = edgePack 0x3333333333333333 g_68 := by decide +kernel
def bds_68 : List (Nat × List Nat × Nat × Nat) := [(m_56, s_56, 7, g_56), (m_34, s_34, 5, g_34), (m_41, s_41, 5, g_41), (m_36, s_36, 5, g_36), (m_48, s_48, 5, g_48), (m_30, s_30, 5, g_30), (m_49, s_49, 5, g_49), (m_7, s_7, 4, g_7), (m_0, s_0, 4, g_0), (m_9, s_9, 4, g_9), (m_18, s_18, 4, g_18)]
theorem kn_68 : KnownBin bds_68 := by
  intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_56
  · exact lb_34
  · exact lb_41
  · exact lb_36
  · exact lb_48
  · exact lb_30
  · exact lb_49
  · exact lb_7
  · exact lb_0
  · exact lb_9
  · exact lb_18
theorem sub_68 : ∀ b ∈ bds_68, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_68 : ∀ b ∈ bds_68, canon b.1 g_68 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_68_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b2c8aa1590a085042820490207d237b9bc0de06f03781ac8d606b033916d89ec4b225812c096049124812408852fa8cd8070001 0x595c171540394c04018098142034406a4804a440596c161640395c0394c1f1441e0480301805b4f05b4b05b4705b430494f0594b04947059430493f0693b04937069331225c0495c06950190500f23406938049341703803b5903b511b34d1a34918345163410495d0695904955069510494d0694904945069411225c0495c06950110500f23406938049340e0381434f1334b103470d3430494f0694b04947069430493f0693b049370693303b4f03b4b03b4703b430494f0694b04947069430393f0393b03937039330494f0694b04947069430a85c07050052340693804934040380a8340934f0834b06347033430494f0694b04947069430493f0693b04937069330a84f0a84b0a8470a8430a83f0a83b0a8370a833068132745f2645b214571d45304a5f06a5b04a5706a5304a4f06a4b04a4706a4304a350595e1c15c151560c1540394e0b14c0a1440692e02018c034fbf34bac3479f3439e24f9c24b97247912438b23f8923b88237862338414f7e14b7d1477b1437913f7713b751376a1335e12f5512b29127011230001f 13 8191 5 31 11 2047 20 1048575
def cc_68_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03b8bd42e80f403a01d00e417203901b84dc06e03683b01d806c0358398594e22a11007452e31604a825402028724188003 0x7e4681a4e0249a3e0387a0681251824a284944706b8dcd41a826340440d0681a0b178182d0445a068bc511702e2c0540d0681a0b221a7c334b8068ef0d0c3d2787a470f47e1e8dc24a78494b762941251c24a3049430927e124ec249b8493309256e813dc825b604766086c80fd881db0037560661a0ae9a2fd245b9c8af2914c25af84b5e096b718d6825ab84b56096a616d4825a783b4e0969612d1c25a183b420f4be1e95c3d2787a470947e128f8351e8495f092b71456824ab84956092a61253c24a58494709286124ac24948492109064a80c02cb61b164502a80e530480c0596c342c80e5701ca608944100304851038280595c322a80e530380c230144a6d8129b035302416c0b2b8605501ca6220600c0301657078aa0394c0a0300e8d01c9a04038 13 8191 6 63 11 2047 19 524287
def cc_68_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8145f447911e407901d447405d006c211a64601006391ce013800d823210c022c10a821e307801e007020e3810a020808002000800008000 0x3422fe745bc88af8114c2d2f5f2560749c1257c24ad84957092a61253c24a58494709286124e4249286a58094a81a5603caa0394c0d2901e5101ca05b36c0f2d81a582d0300393cb06881a92025220394c0d2901e5101ca057048ba8bf7116eca2bd64530f6be1ed5c3da787b47094be1a96c352d04a570f4ac1a94c252786a4b0948e1a90c251e84a370946a1a57c2caf0695b0d2b41a55c3cab069530b2a41a53c1ca70694b0d28e1a50c1ca1049370926c124d6a1ac04b54076801a56024aa44030926d016d801da608b48096880ed02181841020a0079040c025b6513609e0c1000c01c903e020904b00e9001d183f02013078f80c239b405b60076a00ed3269a404b44076813091034a40494496090f00c241a204944928b31d1443dae87b55094ac129541d2703a420d4741a8d824ae84955092521248425af05b520947c1a8f424ab049550927c1a4f424193b0300d29012512102e41050 14 16383 6 63 11 2047 19 524287
def cc_68_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xae6329ce2e93aad6e1cb699565a61340306b54d60184a30806004a471480290050089c10f900d481a0032085830b001504202840007040e001030008 0x5c5f08c5b08c5705c5305b5f07b5b8335705b538134f07b4b08b4707b4304a5f05a5e04a5d04a5704a5505a5305a5204a4f06a4b06a4a04a4708a4606a4304a3f06a3b06a3a04a374523606a330495704956049550694f0394e0694b0694706943039420693f0693b0693a069377f136069330592f0592e0592d04c5f04c5e06c5d04b5f04b5b03b5904b5704b5303b5105b4f08b4b08b4705b4304a5f07a5d04a5b04a5704a5504a5305a4f07a4d07a4b07a4707a4505a4307a3f07a3b07a3707a330495f0495e0495d0494f0494e0494b049490494305942049410493f0493b0893a0493704936049330492f0492b0792a04927049260492304b5e04b5203b4e03b4205a5e05a5207a4a08a4605a3e05a3d0495d0595a05956049550693906931069290692105c5f05c5b05c5705c5305b5f05b5b05b5705b5308b4f07b4b08b4707b4304a5f04a5d05a5b05a5a04a5705a5604a5504a4f06a4b04a4706a4304a3f06a3b04a3706a330495f0495e0495d0594f0394e0594b0594705943039420593f0593b0593a059377c136059330592f0692e0592d03c5e03c5d03b5903b5103b4903b4107a5d07a5503a3d07a3504959049510494d0494503c5b03c5303b5f05b5e03b5b03b5a03b577a35603b5303b5203b4f03b4e03b4d07a5f07a5b07a5707a5303a4f03a4d07a4503a4303a3f03a3d03a3b03a3707a3503a330495f0495b04957049530494903943039410492f0492b049270492305b5e08b5a08b5605b520695a079560494d0393903931069290692108b5f07b5b08b5707b5304a5f06a5b06a5a04a5708a5606a5304a4d04a3f06a3b04a3706a330595e08956781360392e07a4f07a4b07a4707a4307a3d0494f0494b0894a0494704946049430492f0492b04927049230884f0884b08847088430782f0782b07827078230381b08c5a05c5207a5f07a5b07a5707a5307a4d07a3d0495f0495b0895a0495704956049530394d049310492f0492b04927049237604003c6004a6c06a607416c039686d164039600595c711546c13403b5003c5e03c5d03b5903b5103b4903b417225d6d25508a4d712450495d04955069490694103b506e05003a500695005b5e6f35a6d35605b5203b4e03b4207a5a6c25603a4e03a4203a3e03a3d0394d04945069290692103c5b03c5308b5f07b5b7335707b5303b4f03b4304a5f06a5b04a5706a5303a4f03a4d04a4504a3f06a3b04a3706a330395f0595e0395b0395a039577015603953039520394f0394e0394d0393f0393b0393a039376b136039336925403a5c03a4c08a4403a4c6626c03a4c0496c069606506003a34039386334403a4c6224406948049446104803b5903b510495d0495904955049510494d04945 15 32767 6 63 11 2047 20 1048575
def cc_68_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc94d872eea95c44b6896816c62cee897992a163c6448c7eaae759ca137c66a94d4059e2abe0519899291089f8a389a4e8c3b885c60b800f201c0800e 0x5b5f05b5b05b5705b5305b4f05b4b03b4905b4705b4303b4105a5a05a5705a5605a4705a469d24508a3f08a370595f0595d0595b0595707955059530594f0494d0594b06949059470494505943059410793f0893b07937089330792b0792703b5903b5105a5e05a4e08a360495d0695904955069510594d0794505c5f08c5b08c5705c5305b5e08b469d25603a4e0595f0795b07957059530794f0794b0794707943069290492508c6c03c608d35408a3403c6808c6408a4405a3407a6c06a6004964079548013406a6807a6407a540496c0495c08b5f9b35b03b5908b579a35303b5105b4f08b4b08b4705b4305a5f05a5e05a5d05a4f05a4e05a428c23f08a3a08a3708a360795f0495d9915b06959079570495598153069510594f0794d8314b0794707945059430793f0893b07937731330792b0792703b4f03b4b03b4703b430594f0594b05947059430393f0393b039370393305a460594f0594b059470594305b4f05b4b05b4705b430594f0594b05947059430693f0693b069370693305b4f05b4b05b4705b430494f0494b04947049430493f0493b049370493305b4f05b4b05b4705b430594f0594b05947059430793f0793b0793707933058430883f0883b08837088330781f0781b078170781305c5f05c5b05c5705c5305b5605a5e03a4e9624c952440595f0595b05957059530794f0794b0794707943069299412804925931249202805b4e03b4203c5d03b5d05b4e03b420495d9005003c5e03c5d03b4903b4108a4d8d2450495d06959049550695103b4003c6003b6803b6005b5c8d35403c5b03c5a8f45603c5303b5f05b5e03b5b03b5a03b578e35603b5303b5208a5f8c2570795f8115b07957089530394f0394d07945039430393f0393d0393b06939039370493503933039310792b079270794f0794b07947079430884f0884b08847088430781f0781b078170781308b5605a5e08a560795f0795b079570795306929049258a02808c5a05c5208b5a08a5f08a5a08a5708a5603a4d0795f0895b07957089530494d069410793d0792b0792703b5903b5103b4903b410495d0695904955069510794d0794503c5b03c5305a5e8725603a4e0795f0795b07957079530394f03943069290492505b4f05b4b05b4705b4305a4f05a4b05a4705a4307a3f07a3b07a3707a330494b0594a0494704946049430493f0493b04937049330492f0492b0492704923058430883f0883b08837088330782f0782b07827078230481b04c5f05c5e04c5d05b5f05b5b05b5705b5304b4f04b4b03b4904b4704b4303b4105a5f05a5d05a5b05a5707a5505a5304a4f04a4d04a4b04a4707a4504a4307a3f07a3b07a3707a330495b0595a04959049570495604953049510494704946049450493f0493b04937049330492f0492b04927049230484a8504804a6c06a600696804964049548013407a5406a4804a440395c0394c0694882144039400695004b5a04b5603b4e03b4207a5a8025606a3e06a3d0495d0495505939059310692906921 15 32767 6 63 11 2047 20 1048575
def cc_68_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62b580d603580d603502d403500cf173c0cf03381cd07340cd03301c61abd79c4e547815204081020407e0df807a11a1258412102e6802e 0x3c5d03c5508a4a08a460495d0695904955069515b12925121bb13cba1300585c038540384cb802cb7024b2010b0024b0014b21240585c038540384cb103caf03405b4205a4f08a4b08a4705a439023d0594f0894b08947059436512f5a12b4f127221230384bbd02fbc02bb9027b6023b501fb401bb3017ae01303c5d05b42be25d05a4f08a4b08a4705a438f23d0495d069510594f0894b08947059436412f5912b4e12721123ad05003b4b0594f0594b05947059430393f0393303c5a05c5603b4e03b4205a5e05a5a05a5605a5203a4e03a4203a3e03a3d0493d0693904935069316312d581294c125201214835803b40a70300595c0f1540394ca501803b4b03b4a05b4605a4b05a4705a4303a3f03a330594f0594b05947059430393f03933a912fa812ba6127a412303b4b05a4f05a4b05a4705a4303a3f03a330594f0594b059470393f039330692f0692b069270692303b4b04a4b04a4704a4303a3f03a330594f0594b05947059430393f039330492f0492b049270492303b4b05a4f05a4b05a4705a4303a3f03a330594f0594b05947059430393f039336112f5712b4b1271e123038330982f0982b09827098230981f0981b098170981303c5b03c5a05c5603b4f03b4e03b4d05a5f05a5b05a5705a5303a4f03a4303a3f03a3d03a3b03a3aab23803a3703a36aa235a323403a330595f0595b05957059530394f039430393f0393d0393b0393a06939a2138039370393604935a113403933039316012f5612b4a1271d1230383aa0038 14 16383 6 63 11 2047 20 1048575
def cc_68_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc9991026 0x3c5e03c5205b5a05a5e05a520494d06949049450694103c5e05b5a05a5f05a5b05a5705a53c12450595f0595b059570595306949049456812f5d12b531272712305c5e03c5303c5203b4f03b4e03b4d05a5f08a5b08a5705a5303a4f03a4d08a4503a4303a3f03a3d03a3b03a3708a3503a330595f0895b08957059530394f039430393f0393d0393b06939039370493503933039316712f5c12b5212726123 12 4095 6 63 11 2047 20 1048575
def cur_68 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_68_6 (Nat.sub p 192)) (cc_68_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_68_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_68_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_68_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_68_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_68_0 p) (Nat.blt p 32)
def f_68 : Nat → Nat × Nat := unpackForestF 0x3052280b4f016975a976b817d702bba279744c2b813db82cb70495c08eb80fd701bae02f5e492bc1e58014af0695c04eb42800b47a0471408d69097d212ba70614849e940c52123a0469404e2809a50038016860293e752b00a4b986b730d4e60adcc1530148f2493249224912892249240a00521c80508c8ad18d5a35aa462570147f140a0051d80a37874ac028ce14240094f7f6af04511fda7c02567f26c0252c04a3be13601286f4d58049fbc13601276ec100049bba16c6b6aee2975c522b59566c6b4dc141b1ab362566b26c024cda52a2fc5f5f8b6ca9b194302fc5761688c291184242fc535f4ac024bd5a2fab45b5a6d8b41815a2babb4457090ad14c0495aa3582a8be5516d3db02803c4f0c05515d2da425a444b0905514d1e2ca4344478a254d68a8ad15b4f2b69682171042815b473d4687a0e0f41a15b432b2945613cac259bb5c376a05611cd0261a0442b086560fcac1d958372c28858170b41a160542b066540c0049394154028be0516c89b61116c23028441800a2b8f3441e2883c1200a298115c1669a2cd2464280b345170702cd0408ab06b4f0d69622970442806b470e4681c0e035a18115402298045100da781b4b070a006d1c111a02038036860406004918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_68 : dagCheckRootsV4 m_68 g_68 ep_68 194 bds_68 (dagTraceF m_68 s_68 8 f_68) (cur_68 0) s_68 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_0 : treeBlockF 0 32 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_1 : treeBlockF 32 64 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_2 : treeBlockF 64 96 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_3 : treeBlockF 96 128 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_4 : treeBlockF 128 160 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_5 : treeBlockF 160 192 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_6 : treeBlockF 192 194 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) = true := by decide +kernel
theorem nj_68_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_68_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_68_1 h1 h2)
theorem nj_68_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join nj_68_1 (fun _ h1 h2 => treeBlockF_at nb_68_2 h1 h2)
theorem nj_68_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join nj_68_2 (fun _ h1 h2 => treeBlockF_at nb_68_3 h1 h2)
theorem nj_68_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join nj_68_3 (fun _ h1 h2 => treeBlockF_at nb_68_4 h1 h2)
theorem nj_68_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join nj_68_4 (fun _ h1 h2 => treeBlockF_at nb_68_5 h1 h2)
theorem nj_68_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := block_join nj_68_5 (fun _ h1 h2 => treeBlockF_at nb_68_6 h1 h2)
theorem nc_68 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 194 (dagTraceF m_68 s_68 8 f_68) cur_68) i = true := nj_68_6
theorem lb_68 : LowerBin m_68 s_68 g_68 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_68 kn_68 sub_68 gl_68 rc_68 nc_68

def m_69 : Nat := 0xcccccccccccccccc
def s_69 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_69 : Nat := 0x4040004044c
def ep_69 : Nat := 0x4004800000404000004480000000000040048000004040004040800000000000000000000040400040440
theorem epk_69 : ep_69 = edgePack 0xcccccccccccccccc g_69 := by decide +kernel
def bds_69 : List (Nat × List Nat × Nat × Nat) := [(m_40, s_40, 7, g_40), (m_57, s_57, 7, g_57), (m_31, s_31, 5, g_31)]
theorem kn_69 : KnownBin bds_69 := by
  intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_40
  · exact lb_57
  · exact lb_31
theorem sub_69 : ∀ b ∈ bds_69, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_69 : ∀ b ∈ bds_69, canon b.1 g_69 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_69 : Nat → List (Nat × Nat) := fun _ => []
def f_69 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_69 : dagCheckRootsV4 m_69 g_69 ep_69 0 bds_69 (dagTraceF m_69 s_69 7 f_69) (cur_69 0) s_69 7 = true := by decide +kernel
theorem nc_69 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_69 g_69 ep_69 bds_69 0 (dagTraceF m_69 s_69 7 f_69) cur_69 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_69 : LowerBin m_69 s_69 g_69 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_69 kn_69 sub_69 gl_69 rc_69 nc_69

def m_70 : Nat := 0xf0f0f0f0f0f0f0f
def s_70 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_70 : Nat := 0x10105070107070f
def ep_70 : Nat := 0x6020800000406000006080000000200060008000000000000000001010002010202000101050401040400
theorem epk_70 : ep_70 = edgePack 0xf0f0f0f0f0f0f0f g_70 := by decide +kernel
def bds_70 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 7, g_32), (m_42, s_42, 7, g_42), (m_58, s_58, 7, g_58), (m_34, s_34, 5, g_34), (m_44, s_44, 5, g_44), (m_50, s_50, 5, g_50), (m_51, s_51, 5, g_51), (m_35, s_35, 5, g_35), (m_60, s_60, 5, g_60), (m_0, s_0, 4, g_0), (m_27, s_27, 4, g_27), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8), (m_13, s_13, 4, g_13), (m_20, s_20, 4, g_20), (m_21, s_21, 4, g_21), (m_2, s_2, 4, g_2), (m_11, s_11, 4, g_11)]
theorem kn_70 : KnownBin bds_70 := by
  intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_32
  · exact lb_42
  · exact lb_58
  · exact lb_34
  · exact lb_44
  · exact lb_50
  · exact lb_51
  · exact lb_35
  · exact lb_60
  · exact lb_0
  · exact lb_27
  · exact lb_3
  · exact lb_4
  · exact lb_8
  · exact lb_13
  · exact lb_20
  · exact lb_21
  · exact lb_2
  · exact lb_11
theorem sub_70 : ∀ b ∈ bds_70, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_70 : ∀ b ∈ bds_70, canon b.1 g_70 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_70_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb30b4a725aec88b8921033dc3137056e00d42178c2d475a80b20d64029cb5302a1152e525c04b809701262240342967d20ea415601a4214800298001 0x7c6808116003b6c03ad801f3540955a8235660891a82146601b17806c5d036d640db5101697406a4901a9040893201a4a80686a0781980e85e01a1740785c03a1380384a01a1240384801a1080684101a1000d83e01a0c80681d00f16c09c5a00f15c03c5600ed6c09b5a00ed5c03b5600ed3c03b4e00ed3409a5b00e92c03a4900e90c04a4100e8ec03a3301a56c0995700e53c0594d00e4fc0393b00e4e40393301a4c40d92f01a48c06c5e01ed6407b4901ed1404a590129440ba4901a5640694901a5140882201ed2c07b4701ed0c0ba4b02e90c07a3b01e8cc0694b01a51c0694301a4fc0693b01a4dc0692f01a48c0882201ed2c07b4701292c04a470128fc04a3b0128cc0694b01a51c0693f01a4ec069370124bc0492b01248c07c5b01f15c0bb5b01ed2c07b4301a96c06a5701a93c06a4b01a91c06a3f01a8cc0893201a1740685b01a1680685706c158068550681500684f01e1380684d01a0fc0483e01a0f41903c01a0d4068330120c80682f01a0b80682d01a07404b4801e93004a4802691004a40012da00da6c00e9a003a640129801616c01a5800886005d16c15457012d6804b4a01296c04a5a01295c0da5601293c07a4e01292c03a4a01291c03a4601290c04a420128f40695b03655c0d94f01a52c0d94701a50c049310381900785c00e1500784c012120098440121001205402411003834012d801126c01a980089600401b00386800e190048600341500784c00e11003b5c01314004a500245700695002214004c5e00ed7407b5900ed5407b51038d240d34501a5640694901a51404a500245700695002214004a3801a4e00883802cd3c0a34b020d1c0734301a52c0694701a50c0693f01a4ec0693701a4cc07b4b01ed1c0694b01a51c0693f01a4ec0693701a4cc03b4b00ed1c0694b01a51c0393f00e4ec0393700e4cc1345b03d15c06a5b01a95c06a4f01a92c06a4701a90c0485d01216c0485a01215c0c0560121540605401213c0784e0121340504c01212c0384a01211c038460121140404401210c048420120f40482f01a0b80482d0120740cc5b03315c0cb5b036d2c0db4301696c05a5701693c05a4b01691c05a430168fc05a3301656c0595701653c0594b01651c059430164fc0a93e0164cc0593201a16c0685a01a15c0c85601a13c0684b01a11c0684301a0fc0683320116c734571c0d6c6e34b1a4d0c06a5b19c95c6524f01a92c6424701a90c0da3f01a8cc581320084a80685b15c168540570d01582d04f09c1380684b0981281d047070118068430601080d83f0500f80683300c0c80201dfb8d2fd5347f3c92fc723be908cf9914bd7851f4e13fcd84ef1b137bac4cedb12fa3848e7204b96c0ee0303327008c8201b00404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_70_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd11e693113880c025f86fc17a2ba1d542473166862c3021050617e2b171880b48505280124e57e10d87083801440718098040001 0x74a016141c01004c500f6801a541b81003c6c0f8c012d81f93604a687c4c812981e92a360300d8a01a541d82e0c8141b4881e8c034a007b50704a8dc910362f07b590f6a2e8d15c92d362320d2921a484442e888551108a220742c0d058161102a32050362f5335f076bb44d6c3daccf357076ab28d4c3da8c4345864b612966112984a5180476f08cc34a48c93f0d276324dc34998c92f0d246d4088640d06a60112c01a1a034303005407088169b0353008960070c8bc1503628069500d2a0c51b03e3030454076c8bcd5076b5335661d8d4c9198362f06c5d1b69236d04352c86a510b48a224c834950686a5c0cc1a168342c868581d0ac1a1483428868501d08c1a1141c220d83e0d0641a0743e2f2c35e0f6ba1ed2434ac869510726a2e0883e2f06b590f6921296425288395d0d2b20e55434a88b822528d81f18095b605b68076c81ed801c9a07c5b0f8b41f15d5a2b07b5b0f6b41ed5d51ab06b4f0d69c1ad345d2d87a4b0f4861e8ec251c87a33094621a56d40ab8694b0d2921e51c34a1869410f26e0e4d45c9786923170440f16c1e2b89b5b076960ed0c352d86a570749e0e91c1d2186a3f0d4660e16c1c2d03857130ac0e11c1c23038450707e120f81c19838320705e1a0b81c168381d400c81e1307db005a6c0b2c0901b03c2e068480d0801a98044b0038680d0c07c1503c2606c50 13 8191 5 31 11 2047 19 524287
def cc_70_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf4b303cc03108b3467d4799979b5b0d4c83e54e453804d043208ac72b00ac02908a402120840210080120008000d4c28309042010020000 0xeb4e096841a8e42518849550925a124a82c9304925192482e13844210483d09074120d8441a918340903a1a941c02a37044b8494e0918241e848350905a12094240e84815096b574d58351c84a310929a12514249684925110b4d81583c27078420907a120e8241b08835b606832d2c65a38ca4a0b2961651c2c9f8593b0b26e164cc34258884a1108e32118441f8683b1106e1a0cc2c0f8581e1103b8d16efa2bde35ab46841a96c6d2b8da4f0d4963691c352186a31092b62255c44a78494b1128e1250c34978892d09256164a84493859261124b64490342d8885a110aed415844278b84e0d0962211c3421888421107a1207c2c0e8db4b1b6861a93c352586a470d4861a8fc3519889320d2541a15434278784e0d0960e1283423838460d0861a108341f8483e0d066120c834178682e0d05a1a074342c3104c070881b5803530089600d0d01a18180261f044190381b5bab2368ec69468ca3b186aa2a8db691b6c21a96444990692a0d0b21a16170270684a3c08c1a1086c1f068320d03a320703e3606c58a46d00ed9249aa4e344a48d81f1801db22f354076b934d403eb62046c076b930d4281300c96c110c138d72692807c68988c9211501db606b54964701a4e0441c06c5c0f8bc1b1643e2906c510d8a124d383da4c83420f6831c57834acc61520d2a21a540649e8c9358a0a4e8088640d04b601b4a8e40c025b403c50078d81f18025b40ba6c074d02e9901d3041254 14 16383 6 63 11 2047 19 524287
def cc_70_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f0135265e34b429603251e46148428e0b1c023023b6b7680e61d8efb046513ea201324a601488e7474dc316162696326c250034506020a08140000a 0x2ca9621220b0adf81541c1d038362c05c440882c0e85a6cf42c00e1a01c3246054070880e0d01c0a03814f64d9e89801c34038648a0a80e1101c0a06d6c0f8b8165801c3206b59094b2129441caae0022480d81e1503c267503c1dadc3b1647db48fb61fe4dc169b7e93606a690b4cbf0988353086a601949a32917c8b108960be264324abc0377706dec0d80e1a8343483868070cc8c1941c32740620d0c21a182a82ac40540f09ccc13558260384a0708c841141c22078422a07c3c0c8640ef205c070b00e15034280b84c07088120f07e2d0eb5e1f6b5c4d5875a90ca4d0b47a1a8e42d1a86a31bc280324a85c2f0985a130ac2e1486c268484c0907c360f4241e0d83a0d0721a0e07c1b0d83523068120c83418848301903a261b034340b8640d0c104150241e0fc6a1d8a43edab79b30eb4d0b47a1a8e42d1a86a311b254361aa00330785e070b40e1583c290d84d090980e0f86c1e8383c170741a0e4341c0b8361b06a2e0d01c190683107060360742d3606a60112c1744c36836068687c0c81a181e82a5c0301d695ac969f12b03a4a0925b6c0c06c0d0ec5a1d6d5b0d9875a685a3d0d472168d43518da1401b254361a9e0330785e070b40e1583c290483e1b07a120f06c1d068390d0703a0d86c1aea034090641a0c424180d81d070b81a160942a03850520980e1102eb76846d0b8d217194763085b691b6c216964352505a461b264164a82c370686d250d8a01383425098460d084360f834190581d198b43315865ad0cb5607694128e42518859490b282360882c0d0cd6a19acc171a8663306c5e0b8ba36d242da086a5a0b4b2169582d2885a460b48a364c82c950686a190cc0e1681c2b068520b08c1a11730220d83e0d0641607466b505d66198d4331982e2f06c5d0b6b236d44353505a660b4bc169742d2705a490d48416904352005a3e0d464364c82c950686a190cc16178342e8e85c0f09c0e12834210d83e0d0641607425a00c9240f0b81e13034200595c0b2b8ec11025b06226c0d4c1845b024b00c924c00d81a181d02a0b84c 15 32767 6 63 11 2047 19 524287
def cc_70_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x94948c6183e27c5e7b837b4172e271856a1e6904619e5f8857df4f624919480447c1464640d63e0b375b305c295c229b21841fc719d8129d0aa00a4101a30006 0x196960cb4702d2581691c0b47e05a3b02d1b8168cc092960494a024a38325180927e0493b0249b8124cc0925e0592e02496832128198b60cc57065ad01696c194b405a5702d2b01693c0b49c05a4b01d2501691c0748c05a4303d2101656c192b40595702cab01653c0b2969f14a02ca38165180b286059314f0980124bc0925c0492d0642d016048b2021ff45bfa22bfccd6be0685eb25bed12bf4093f8a497ac247c8921e1c8c6f42b5681422c09101216eb80b5570578882b42013df009c0484b7b8253a811dcc08c048436a8213140bd6a05c0482b4181528009d3a04c048230181103b5941d8ca0fb49075a08169740b4aa05a4d035248169140d4820c92203c2f00e168070ac0785203c2702a1340f0980984a02c248161201308c0a84504c2201e1080b082058404301f0320c81903a05a6c01c3400e1900bad80ed6e0762c83eda41f6c20ca6e02d368169b00d4d205a654d13101a984154c005a4d02d22832489320dc0a86d0543600e1a80b0d20386801c3302a194070c80c86202c308161800f09c0384a01c2301e1090a07c0c8320640e822540150b80385801c2a0161401f8b40eb5e07dad25cd581d6a405a4d02d1e81a8e40b46a06a310649102e178130b40985605c29016104090800483e0541e8120f0190740583902c1c03e0d81506a0a834024190160c4090600c81d04c360161a0150c80586007e3503b1481f6d495366075a68168f40d47205a35035188425a81b2441086a4783301e178070b40385603c2900e0f81507a0383c05c1d0160e40b0700b8360541a82a0d0070640583101c180360740b4d806a60044b402a1b00b0d00a86402c302381501d8b40eb6a499b303ad340b47a06a3902d1a81a8c4212d40e93a0449c036488210d48d06603c2f00e168070ac078520241f02a0f4090780e83a02c1c8160e01d06c0a8350541a0120c80b0620483006c0e842d2c2168605a4f0552581691c1548605a3f055198225541129e0594b044a502251c1328c059430449f8424f80b266089320442782212c1108e088430441f8220cc1105e0682e0441681609c1104a088230341102206c0d03410b4b085a181693c0b49605a4702d218168fc0b4660585502c2781e1380b0960384a02c2380e1180b0860584202c1f8120f80b0660483202c138160980b04a0581d05d3600e9a0154c803a60026280329b0094d00aa64025302389501105005c5e055af80ed74156b607b59055ab80ed54156a607b510552d812964154a604a514791da348cc0b28a0593f0549d8164dc152660592f0549181f1780b6b207b490252c8129440b2ba0395902caa80e5440b27a0593503e2d81f15c0f6b607b5a03daba2cd580b69e05b4e02da682e96c0f49607a4303d1d8128e40f46604a31054ad81655c0b29e0594d03ca581651c0b28a0793b01c9c8164bc1524603c5b01e2b826d6c0769603b4302d2d81695c0749e03a4b01d218168fc0b4660895a01c2d80e168070ae0985601c2380e1180708a0383f0241f00e0cc070640382702c1300e0940703a03c5b04e2d00f15c078ac03b5b01dab80ed3c0769c03b4d04d2d80e92c0749203a430252080e8ec074660995b02cab80e50c0d2820393f02c9e80e4dc0726a0393302c9782a48c130b407c5b03e2b82ed6c0f69607b4302d2d81695c0b49605a4702d218168fc0b4660585b02c2d01615c190ac0584f03c270161340b07e0483e02c198120c80b04e0582602c128160740f49804a4804d22012900096c010a6c01d3400e990094c00596c054b021916d0a8ae04a5b0252d01295c214ac04a4f03d2701292c0749404a4701d2301290c0948404a3d054ad81655c0b29e0a94b02ca382a50c0927a1085a0540903316c198ae04b5a02d2d81695c0b49e05a4b02d2381690c094620895a02c9101216c090b4048570642b01213c0f09c0484b01c2501211c0708c04843024210120f40904e0582602412812075368b6984574b1ada50d2d246860aa5b02d2b81693c1549605a47055218168fc154669115a0109101616d200b40a8574602b02a13d1409c0584b4482502a11d1008c058434382102a0fd0807c05833418190080740f0980ed650763283ed241d6820ca5d0652a8169340d49205a450352098c4c8192540785e0742e81e170070b4038561102a8261500f0a40784e0742681e1301309406849034240261190208a0984403c2101a1040d0801703e098190320740dad87b16001c3400e1908e08803834 16 65535 6 63 11 2047 21 2097151
def cc_70_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd22f40ba0ee41b806dc1a83e9c19e260db7f11fc07f01f037421d007401c826d159c6621564959016014f253c04b1100b3d0cc0d0c9000c 0x6c5ec035dbc355bf15e0695d069490393a0393604a501215c08850069300695006a3cbd45abc456bb35aba35606b4e06b4d0695ab7156b914e0694d0793e0693906932069310693007a5006c5e03b5d07b5903b5507b5104959069490693ab7136c345bc145706a5b06a5a06a57be25606a4f06a4b06a4a06a47b824606a430695b0695a06957b61560694f0794e0694b0394a069470394606943069420492f0492e0492d04a4008920a80640682cb346c0bc60b206c04a4c08928a505c038540382c048280a82403820af568ae05c04a40089200683c048280482004b60089600486804860a70540682c04a4c089280683c048280482004b5004a500ba40089500485804850a404ca20440682c04c5004b5806a68a82580596c0a960a715404930088580881004a40049400693008840a525807a5005a4c0aa4803a4406a40a41540a94805944049300881004b40049400a93004b4005a5c03a5803a540aa5003a480ba400595c0a950a214404930088400881004c6a04c52b436ab13660bb5eb035aad3560bb52ac26aab266aa25aa925604a4104a4004a3e04a3d0896a0895208922089200486aa6066a305e0485aa1056048520a83e0483d0683c0a82e0482a04829048280482204821048200cb5a0ca5a05a5605a4e07a420a95a0c95605946059450592e0a92d0c85a 14 16383 6 63 11 2047 20 1048575
def cc_70_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82ae00b802e00b412c43a62e7889621da07019a0864117085c016435709485510544051012094801104392c56415003090b0400b0000000 0x4c5e07b5907b4907b450595d069590595506951e0149df145db35c07b5004a50088500794c0493c0881807b4b07b4707b43dd14fdc14bda147d91430793f0793b079370793307b4b07b470694b069470693f0693b069370693307b4b07b470594b059470593f0593b059370593307c5b07c57e525be125707a4f07a4b07a4707a430485d0485b0485a04857de05604855d80540484f0784e0484d0483d0482f0682e0482dd702c0482b0482a048270582604825d602404823048220481d04b60089600486804860cf0540582404b500aa40089500485804850cc04cc70440582404b600896005864ce05404b5008950ae05c038580385404850ca04c0384404c5004a500885004a5008850d026c06a60cf25405964ce15406930cc25406a48cb2440795cca1540594c03948ae1440694004b4004a40069300884004b40c825c06a50c72440b95c0395803954069500b94c039440884004c6a04c520ab6ad43660ab5ad335604b4104b400aa6ad22660ba5e0aa5ad12560aa5204a3e04a3d0896a0895206932089300486acd066c905e0485ac6056048520483a04839048380a8360483204831048300a8260482505824bb25406a48c42440795c039540794c0694809944069400495804b6006a68bc264ba244c216c0396803964069600794c0394408860 14 16383 6 63 11 2047 20 1048575
def cc_70_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x888710061e0c3818682fe3dc6db19d6108c2018402fc35d0ab41958429c54f129e013a0a50938485c50a060f140dc2141c28004430880062c0a08005 0x721ae012940110a0069500349601a4c00f4a0ff45a7f22b01ed69fa6acfc34e03da6bec569f42ac0794e03ca681e4f80d272079320349881a4c00f8b607c5a03e2bc151580f6b607b5a03dabc10d580969e04b4e025a6c0856e002ae0794f03ca681e52c0f28ef914503ca181e4fc0b27a0793b0349c81e4dc0b26a079330349880f16c078ae04b5a01da102696c134ae03a4f01d2580e91c074860895a01ca100e16c070b40385704c2b00e11c0708c0384501c1e80e0bc0d05c0382b01c1500e09c0b04c0382301c1100e07409680089407683201e131ea4d80aa607a036012d00112800785c02424012100096c00896001c34012181d80a80784c025a40225200b0980484805c220121019005805824025a40225200f0b80484802420013140096a00aa40044a800e160090a00784c63816288090098a007c6876a2c00edb0176c0ec3540252c0128c0110b0088307b2b53cd599e48d4f14660262f013174096d404b42025a03c0974154b2ad25505528bbc935dc48a04a31044b50225081128008922024353ac198170bc0485d03c2e02e138070940484901c240121080908204840630170120a94204c0482201da580ed1c0949604a4a025238269180747e03a3e0251e82652c1328e0393f01c9d80e4dc072660492f0249581249c092460984a04e2d00f158136b409b5601da702ed34134b403949034a080e4d80726a0985a01da580ed1c134940994b04ca380e4fc072760393701c9981e12c110940884704c2300e0fc0707c0883d0440f81e06c1102e0781301e2d827168078ae03c5601dad826d68076ae03b5601da780ed380769a09a5a01d193a48c0132b60995701ca7816534072960394901ca380e514072860694101c9fba04f4072760393701c9a80e4cc130b403832738183801900d07805834034160120a019048048206d82a3901100b048e346c03e30012d80112c0e206c02434016190090c0df05403416016090092b804c506d9ae01ed40094a008850 15 32767 6 63 11 2047 21 2097151
def cc_70_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa06a80a90674c9c065c597025c096064c393023c48529b9768199045c2150854014434f092852690980260078815245400c242c1002c000 0x47cd023a68003c6c9123400f192428c12045403db400ed923c6a80696802cb2470552322611713401dae468d400d2b1161548a0a245c9000b6a0039508b09a013140094a1141340442800f1b00f8c005a6c03530464912302d8069688a8b201a582262a804c5eab1af80ed76a86b607b59a89ab80ed56946a607b51a11a2d0457c0b2bb3f15b034accf055c0b2ab35153034a8cb45165027f2313b8d89bc484cc096c00896002434012182160a803844025b0022580070c90a054025a802a900112a0048580242800e11198058a4024025a80225415c0b80485801c2a012141960580582402628012940110a004a50044284311b00f8c10b45401db2428d5017ad51056605e3543d198098bc04c5d025b5012d48096a00ba5d8712a82e934154930d245055208128c4112d407952044a8022488090d5090660242d012164090b00b85602429012144090a00b8460242280e1119205c0482a518130120880f8bd0735e03dae81ed260c2bafe15502c9e8164d40f8bc04b5903da48165740d2b205955034a881e4f5fa26afb254035240169100f2b90315403ca601a5201928806940025a401f1a1fc8c90136c02db4016d900f6c004a607d0a201a4e00b26808860 14 16383 6 63 11 2047 21 2097151
def cc_70_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a429869619609039008e18837697607417407407217207014f14e04c14a148130c3002e12c12a112c120066003000 0x2cae4ec5400dad8a846c9f1b64f4d800b2b9391508b89a4ecd42742b9371348b92001a5626e2a931144035344e4992604a80596c024aa4e05326c2880493c0440c4bc142622692f2500362f0131640d8a404c51026284d0d76406ab33252025284c85380d29330142034a0c9c4ea3826d2e0520442801ad20072b804c5003e3400f192588a92b36c02db44a8d900b6c1293540251c0165b00d2c008838034a400ed70078a003c6c03e3001a9a00b4c927254930b600e5a24a2c803960920aa0124f0110311f454025aa00ed123a2a91a14002c9a013140094a008850 12 4095 5 31 11 2047 21 2097151
def cc_70_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c595d2ede5683b19570e83b3c29d84dc86e03511798bc05c12b19580a824e31e48f007803a11c08e007003610a88294102004 0x15f244b01aa01a0b0090515e0240241059893ec849761247ae9218121540909e0784e0242580e1280908e03846024218121080907a0482f034170120ac090540482702c1301208c090440481d025ac022560090b10c04c01c22013580096c0089600243401218216098ec044025ac022560090b0d002c02c12013580096c008960024340121819e058a7024026b756d1b4178d2f346505e30d69154096b004b42ac93682a9a5624ca0aa61ac12a8128c4112b00894204491012164090b10904e024253ac11809084cd02e024152980980904407c6c0262c554da0076c949354a81a25551b00f8c003b64851aa00ed729e6a007d6c76a3600ed729c6a15316ca90b045c4d2a06b94f150a609a45c9000f6b14c354a41a201f1a29c8c94745401db6012d50094714d138a589a0220e29026944050a212801f178098b207c52026288131429269c07b49a39a101ed068c4a404a50a28aec805565827b1e135a18290221400d8d804c58a00b4016592642a93a144a013601a9800b2c8ce154 13 8191 5 31 11 2047 21 2097151
def cc_70_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd603541cf1af529d822d2861614185020c27929d837601b885d457015c016045801582530d0d01d9874015205400d203010c0008a0008000 0x2fc4897f3540252001a4b00d24004828be81203a938094840b94e044a101a4f80d2640492d024950124981124a129240242a8120f409074058360241a8320d00905586342c2127e0892f0048f7c243bd91882253c1729c0894b044a382250c112840893d044978364b8112560892704491822488110aa0884f024258221281108e09846024218220bc090560882a044138320980904607b4e025a102a8e4094620493d0249d0124d81126a1193406c97022488090aa0484d01c2500e1180908a0984401c0d0129000d2780692c034900261500709803b5cb70225dd1b00f8c004b60bb0b601e582da2a80d92cba8360121801308807b50b60aa5ac512e42956c1460241e8120d40905a048250240e812054094b57325603d27012908112b56a1560349f01a4c80925a0492a02493022496e22480484d024228120f40906a0ba440362801ed42dc0b80983403d2001a4c00d4a16c154b58a201f1780f6936f25a03d1901a5640d2a36d145b5090822174110aa088450441e80e0e80706c0883504c1a01f16c178af7935a03da15e096ee84ae07a4f05d2582e91c0f4877023103cad822568112af691560449e8224bc1b25c0792b0449381e48c112440485b0442b81e13c1109a0484b01c2502211c0708c08845738220220bc09056088270241181206c0703404b48044a401e170070a80584c0242459c1100908004a4c0449401a0f00b0680382c024145940900704003844b1ab4580902c40b80385801c2a0121400f09803844034160160900d0595f024 14 16383 6 63 11 2047 21 2097151
def cc_70_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4230c1c10b001c003000c003000c002e08b802dc1a255deb7215c417101bc2652994061118015040aa6184860012184800c182820124001 0x25b0684910112c19f06c02434454190090c11305403416674d500d0599a244cd1256648cb2829516146cc09f65c4cafc09596032ca12266cd680f6840aa4d0552502e9181548b9524403518e4c56a2a2ac0594e01ca500e5180b2840392e02495012498072457d05a03c2101a08b568d407c52055ae82ad68176ac0ab55d11aa01ad04154d59e26605d2f02a9740d48204a400551f02a8f6f82d4079520349901a488112415d06a8903301e178070b40385603c2901a0f80b074058360341901a0b81505a0682c054150120a4090500a826ce012e480900d044048210241001e9700f49804a40044a00320d00b0b805a5cc58a263cdb00d6c18e26c025306289501d49808960c68360121801906804c500352862c170190480a9440262f01ed640f6a38a34503524e2456ae6264069220242e8121540908a0482d024150160980904a0c824c822de3115c0d6b60ab57055a781ad2c1568e06b430252d812968094af882560252783a9380949604a470252181290af62b570142034990124a8090b6048570242781212c0908e048430241f8120f4090760483a0241b8160d80906a9e034024158120a81547204a3103ca701e5080927a0493a0249b0224d4252680d92e044910121540909a0384a01c23012114130880383a025a40225202528809854024246141100949808928094920320d0090518302401c2a01609302ad004b50bf92004a570112a00385801c2a00e1100b0497e024 14 16383 6 63 11 2047 21 2097151
def cc_70_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90a8099a1a4c79206288880a0867c19ec17b01ec07b01ec07b01b4e6c059472edca06270494225008c221087c21f0070304600430100001 0xe1500b049be56808dae012d43544800895001c2c00e1500708805824d49206e0540070b00385401c2201609015481b105c01c2a3ec130070880682c0641201e940176c1ba06c02c3247015360098038447d01e00e0d00708805824dc1a8698900070b00385401c22016090098b803b4c03da00165300d281a513001c2a48916b688adb335ad91ab00ed340969203b45025a0ec456b602ac0594d024a481651409283a4130d19206b81915c0b80784c01c2201a0b00b049c456ae12b37051ab7e8cc0ac5e0562eef4dab786a404b50075a16ec9ab724cc0ba5e05d2e82e938154920ba4205520e88900154638016adb8a9022540172840d922b083546c19b6c0bdb505dd782e00e168090b20385801c2b2b4154070a9ad052024288121400f09d0e04d7c82600e1280708cee04501c2201e1080d05cd302d5c0160160a80b04ca902502c1201a08b546a806a4802520022480090519b024cd01200e113320499803cd401a00e1132c0499813c034986901500d05997024d51ad6a4d08154b5a1256d392702a9340d4637f15ad30a101a48ac00b519056d282700e1280708da30420341702a0b40d0580a82a054136740972a04806822d002e45815228089a0134 14 16383 6 63 11 2047 21 2097151
def cc_70_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c85102620042c570d4e101b82b4c9668ccc0598033006600ba49158210642007f14ec49acb35026a00d401a802c2428c036686c00816091c1008008 0xed73be48803b5d03dac80ed540f6a3de232024acf384eb7426d750325903601a153b8098098440341602b5bbd28da0bc69e123282f187d06c404b60f21a102a9679a495b924605518f88588112c17414206c917841bbc00dbdd06c02c350121a4090d00586658832816193b60c404861024305601565a0a90004e04c25026119c20840682e6a016af80b00b05405826558128160900d045d906c01c324b01500b099d4044025b40225a0190d80486895032012182520a80784c04c22012d20236880894804c2a012123a40880584c05e2d75115ba66b52a356035a700ed280768c06b42e912d01e908172940b94601c9e8124e40726a04931c282d01e10817ad5d856605e3575d198158bc0ac5deb1b501ed481769404b4805d2d02a964174ac0aa5105d2372c914154638416a03ca902e528112900d922b30354a01980f0bc0b85d03c2e00e168070acef0557402a01e1480b09c0b84d02c2602e128090920484805c23754117a208805842024208121000d05c0582a02c1301a0880949811a44044940320d009051c9024e70360161924e0a80382ce4012012da0112d00986c02434494190090c12405403416032090096a00aa40044a82b8170070b0038540242801e130070880682c02c1200e0b3926b40aa5ae412b02a9341548a06a31e38ad4945580929c0394a01ca30125080d25c0492a0249301a48b060b406822e7a3503b148156d5cd36605daf02ad74156aa0ab52035a082a9ab984cdcb2560552a82a934094980aa3e0551ee085a8172a406932054950224a2c80d52306603c2f00e168070ac078520341f02a0f40d0780583a02c1b2a80d53e0680683201c1702a0b4070580a82a024148120a01504dca025e301200e0880904203820df1b4012d03022d008940b18343fc170070a92204c0242402611009080bd02c02c12012d80112c1c306c01c3400e190090c1200547f02600e1117805805824055206cc170070a80784c04c222ec0b00b04806950055307001b0070c91e054d902600e1117405805824 15 32767 6 63 11 2047 21 2097151
def cc_70_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x848b0805f66be817a8af309e40ba497480e41575526a04c828940c7317852f005428a608ae815021d3430285c10b8013101250201018a01080008000 0x3f62c00386801c32518150070880395c025b463c8c0112d06212002c360121a3fa0c804860a282a418130070880582808810510153f66c00386801c3250c1500708804d6c03e2e00e190096b20595d034ac8165540d2a3d913de009ae34484c2024f406c03c2a01e133ec0580c82405eb702f167fc6c404b60075a17f09b4154d3c226505530f609377e48b8c231fd0b1022580172845f122fc8377e01b7ee0d80386a0243480e1a0070ccf306501c327d4188090c204860ad02ad081500f09d1004d8282600e1280708cf104501c2201e1098205c0c82a0641303c0880969e0eb4e025a5812d1c0968604b42eb127f3c92f7a48fab2430251f8128ec1547204a37025198128c6f22840493a2f0910121540909e0484b0242501211c1308c04843024178120ac09054048270641301208c1d28804c5e03da481a9640d4a3e5245f90ad01e4c8ba2440485d0242a8121140907a0383a01c1b0120d41306807c5b0762b812d6c096b404b57f89ab7bc96fc84ae07a4f0752583a91c0f48604a3f0251d82a8e40946e04a3302518e185680f2840493a2d09101216c090ae0484f0242681212c070940484701c23012115d20880483b01c1d0120bc09056048270241181ad200d49004a4004490026150096a008950f702e00e160070a8048508182600e1100d0580c824034167bd148156ca0ab5add9ab01ad04154ca0ba5e0552d7b4958154a406a41025205e05480d2640692204490408178130b4098567282901a0f81507a0683c02c1d0160d95806a0c8340341901a0b81505a0682c054150120a4090500a826f60128320900d044048210241000ed30096b1e7340044ac5dc502680c80385c0242c7a8150070a003848718203000b00b049e316002434016192660a80582401c260131400f681df04c04c1a79d1b00f8c1e636c025b0794d501547008960ef036012180130892f054f19b00161a00b0c92e05402c120135b00d8b805864 15 32767 6 63 11 2047 21 2097151
def cc_70_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa401402250c48868e8b1d0236146818a8af971f203c877900ea21c05309e6004c0017822e43598cb301640ab4548b87474a708ce0198029285008028 0x8791b007c60012da00ba6c0129a005a640129800886001f16c0bc57012d6804b4201296c04a5a01295c0ba560128f61f15b87455c0794f02e52c0b94701e50c0493d0124bc0492d0124ac0692901249c0592501248c0492101f1800896001e1a0078608601500582400f1b007c600225800586485c15006c5001ed4007b508649b006a608609500596485c5500ab6a86cd9807b5e01ed480aa6a86899803a5602e9380aa4201e8f807a3d01e5680894201e1aa1606602e1380784201e0e80783901e0e00a83601a0c80783101a0c00a82601e0940582401e0761426c01a9801296c00e5a00396401a5800394401b17807b5901ed461215e01a5740694900e4d80d82201b17803b5d01ed6403b5501ed4404a590129440695901a5240d82201f16e13457036d6c0bb4b01ed0c06a5b01a96806a5784495806a4f01e93806a4701a90c06a4201a8fc06a3301a56c0695a01a55e1015601a51c0394601a4fc0493e01a4cc0493201a4bc0692e01a4b40d8328241900682c00f1b00fb6000e5820d06c01a0f00782801e08007c600225800586801e1820805401a0b007c5001a9a2092580165b00a9608205520e36a830d9803b5a02ed380bb4282c9aa0a26601e97807a5201e8f807a3d01e5680894201e1aa0706602e1380784202a0f80783d01a0f00a82e0160a8078290160a00782201e0840782001e07407c5b03315c0cb5b02ed2c07b4301696c0ca5a01695c05a5601692c03a4a0168fc04a3e0168cc04a3201656c0c95a01655c0595601653c0594e01652c0594301e5080593f0164cc0592f0164b80592d00f16c03c57026d6c03b4b00ed0c09a5b02695c03a4f00e92c03a4700e90c0ba3f02e8cc0395b00e55c0393f02e4f80393300e4c80392f00e4ac0392700e48c0785b01e168078570261580783f01e0cc0782f01e0ac0782701e08c07c5b96515e5635b02ed2c07b4395096e4725701e93e4524b91091c07a439088fe3d2338105296813201e16e3c05a8e415e2005602e0fe1c03e01e0ccd50328540be0f02e01e0ac8702a81809e0502601e08c1802281007404b400225000785c0261520204c01212005844012100c402c0160900784c02f5940bc6501ed4807b42012d000ba5d7049540ba4d02a9260124502a9059023101e548079420225006312201e1780b85d01e1700385a00e158f20550261500785201e1380b84d01e1300984a0121240484802611a00045026110078420121040484030c0b80c82a03209813022 15 32767 6 63 11 2047 22 4194303
def cc_70_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc43d3f63371238143655a46d01632b105788b82553aa81540a6253025a12829404a025012806f33609720b805632720f24172005 0xaa3d8fc56a2315600e5280592a02e1297103002ad340aa6a90099807a5e00e96803a5601e9480aa4d02e5697014002e1aa2106601a0f80583a0160d8068320120b80a82d0120b00a82a01e0a40782802a0980b8258f80900482201e0840482002e07407b4b01ed0c07a4f01e92c07a4701e90c0ba3f02e8cc0794a0224c80785501e13c0784e01e1340783f0120f8078330120c80782f01a0b80782b0160a8078270160980782301a0880781d01a1621902c01609007d6001f1800896001e1a0078608600b20802402607007d6e01f1640bb6902ed863b26d02a9a60c26502a9863a25501e5280893201e1640785802e0f8078328580b80782a81c0980782201e0740981c012d800ba545bc0c004b6801b1b007c588d45a0059648a8552301448d49b006a60016592171540165723115001b5b20946c026db2332600165722f150022182312508c057006a688bc992292540165b00795401e5322e13c02206007b5c01b17807c5901b14807c5101b1422c35e01ed662b35201ed4407b508a8538069498a4508069410264e8099368a01480983a5b408804c50012da00da6c0129a00da64012982262540165b006960012940038505b008004c5001ed40069405ac08004b600169b006a608905b00496888c590049608885516a03001f17807b498e096c04a598dc94c04a510268ec07a338d857c0595d8d056c069598c855c059558b454c0695189c5140793f0264ec0993701e4ce2512f88448c0983a5a40880494c0124f00693802e4d004930 13 8191 5 31 11 2047 22 4194303
def cc_70_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4976e6ea4e4ca0960d165a2c043c7783eef05991b1866300bd256e32d425a02ad1d5612a42520aa4014021d6b35164f6c5f00a46053e0a000248001 0x1b17803b5d016d6403b55016d4404a590129440395901a5240393a00e4d809c5b00f15c0db5b00ed2c0db4301a96c06a5701a93c03a4b00e92803a4700e91806a3f01a8cc0695b01a568069579785580694f0165380693f0124f8069330124c80392f00e4b80392d02716c03c57032d6c03b4b03ad0c05a5b03296805a5701695805a4301a90805a3f0128f805a330128c80595b01655c0394b00e5280394700e518059430164fc0593300e4bc0392e00e4b40c85a02716c03c579c0d6c03b4b03ad0e6f25b9b095c0ea4f00e92c03a4703a90e6a23f9a08ce6715a8105080385b998168098579881580e83f97c0f8038333dc0c80e82f9740b80382b2240a80e8279700980382309808a0401d0161b00686804a190058608500b00582400f5b803c5900eda40bb619689b403a6900e9940aa6101e93403a4500e5280b93200e1b80786d04a1b00b83e01e0ca1302e01e0a80c82601e0880381d0121325803c0160e00583401e0c00d82c01609009c5a01ed7803b5a00ed5807b5203e9340fa3d02a8e65723502a8c40995a5e45000b84d0121300483e02e0f40483c02e0e80783901e0e00f83602e0d4118340120c8078310120c00d82e02e0a80c82602e0880981d01a0b00ab65026d6809b5602a99407a5e00e96803a5601e9480fa4e02a9080995a5e050a1f04e3941080683e02a0f40683c0160e80583682c0d40c83401a0c80682e02a0b40682c02a0a80782901e0a00a8269540940c82401a0880782101a0800981d01f1b24f1600161a0058648b01500582400e5097713200e11a520458780f8e30320160a80582600e07403c6c938580058680161922b0540160900582400e0500581493d1b24e4600161a0058648a01500582401605007d6c01b1700396001619003b5501296404a5101a565760228341b0068549240f00682c02b5ba5346e00f1b65146c01f1a403c6594118807c6101f1800fb6903ed840aa5902692809a4693458808960026529741329301ba4b06d9281b00586a01e1a40586801619a0c0650161924806201e184078608e8156270548740f8e103201a0ba1b02d8440b00582a01609a0a0250160900682202607409a5a02695803a4e00e9080995a0265580493e0124c80592a00e1280b832026da809b6600ed7807b5d00ed5403b5200e9a809a6600e95803a5502e93803a4201e8f803a3d00e5680b94201e1a80986602e138078420160e80583601a0c80382601e0964602400e07409d6a00f59807c6a00f19803c5e00f17403b5902ed4403b4901ed0409a6a02699803a5e01e97403a4e00e92403a4201e90407a4000e5280b93201e1a80986600e1780785d02a1700b83e01e0c80682e0160a80682200e0740c86c01e1a00d86401e182260540120f00fc6a03edaa4336601ed7803b5a00ed5807b5202ad340aa4102e5680b86a8941980b84d0121300483e02e0f40483c02e0e80783901e0e00d83602e0d40d8340120c8078310120c00682e0160a80582601a0880b81d00f1b007c60022581731309041b00786888c1900786088815172030 15 32767 6 63 11 2047 22 4194303
def cc_70_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd88bac175806947d2819f1b14adc59b60b6c02ca3d39797bf2a1618f3b9e7586ea059113104533c9e20fef9762223240107e08e4611ac1f103038018 0x1693004a4804291004a400221200493c00e4e01093400e4c0088189f15a004b5004297003a5800e95004a509e85027a2540125300493c01a4e0109340124c004a4f01e93804a4b00e92804a4700e91804a4301290804a3d9f853e7d14b9ec51e791430124bc0492d0124ac0692901249c0592501248c04921036d2c0db4301a93c06a4b01a91c06a4301a8fc06a3301a53c0794e01a52c0394a01a51c0394601a50c0694201a4fc0493e01a4cc0493201a4bc0692e01a4b40d83201a0a804a4000e8f00ba380168d003a300128f2752380168d004a3002a4e0059340220e27634b9d0d0c05a4f01693805a4b00e92805a4700e91805a4301e90805a3f0128f805a330128c80594f01652c0594701650c0593f0164cc0592f0164b80592da34d2e8c343a2c93e8a24ba2091e86243a148fe8423399c5297a1322444a81284fa0c1380884b998128128479fc118088438f01081083f9e00f8088335700c81282f9dc0b80882b2400a8128279cc0980882315c0880893003a0f0038380160d00383000f16807b5e00ed6803b5601ed480fa4d03e8f40aa399c48d40aa31026548038410121000483e0260f40483c0260e80383900e0e00f8360260d40e8340120c80383100e0c00d82e0260a80c8260260880981d02ad9403b5a00ed580aa6501e97803a5a00e95807a5203e9380aa4202654a6104e0261080683e0160e80583601a0c80682e0260b40682c0260a80382900e0a00a8260260940c82401a0880382100e0800981d00f1b00586801619003d6c02b5b809c6e00f1b403c6c01f1a403c659b918807c6103b1800fb6903ed840aa5900e92803a4602650a6d06e0261b40e86c0161a80386900e1a005866026194058640261880386100e1826003e0260c80682e0160a80582601a0880981d0321b0038680361900386003f1a80fb6a9acd9807b5e00ed6803b5601ed480ab4d02a9041096a02e5481086a9941980483e03a0f40483c0360e80383900e0e00d83603a0d40d8340120c80383100e0c00682e0160a80582601a0880b81d00f1b007c600225a00e86c00e1a00e86400e1826405402ad340aa6a9a499807a5e00e96803a5601e9480aa4d0425a80b95202a4a8089280421aa6306601a0f80583a0160d8068320120b80a82d0120b00a82a00e0a40382802a0980e82503a0900482200e0840382002e07403b4b026d0c09a4f00e92c03a4702690c10a3f0428cc089550224fc1093e00e4cc089320224bc0392b0224a8089270324980392302213c0784e022134038470221140884301e1080883f0220cc0882f0220ac0882702208c0881b01e06803b4b00ed0c03a4f00e92c03a4700e90c10a3f0428cc0385500e11c0384600e1140383f0120f80383300e0c80382f01a0b80382b00e0a8038270160980382300e0880381d0269b004a6803699004a6000f1400996c0125a00e9640125826415402206003c5e00ed1409a5b01296409a5301294403a3b0268cc0995f0165740995b01a564099570165540995301a5440993f00e4ec039370264ce6512f98c48c0493c01a4e00c9340124c003c6c02f18004b600429b004a6801699004a6002716c03c5700ed2804a5b01296804a5704295803a3d98456e6015702e53c0394b00e51c0b9430124bc0492d0124ac0692901249c0592501248c049210421680b842 15 32767 6 63 11 2047 22 4194303
def cc_70_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x980396869680964195058e1c86dd840b80107c4f73e26ba16a456a40684862585a6052de4b1f41e538a535cb2be827d01e6616de0f1f08d90785078005c70017 0x795c01252004940012d8006a6000e5a004960a6c5500794c01314007c68a7116003b6c02ed829b354a855aa9f566a791aa9d46601317804c5d01697406a4901a90404a3d0125aa9a16602e5780495d01e5700b94e00e5280494900e52004942012504049400124f40a85902a1440483102a0640481100f16c09c5a00f15c03c5600ed6c09b5a00ed5c03b5600ed3c03b4e00ed340695b02655c0394f0165340393f00e4ec0393900e4cc0693102616c0384b00e124038430221040383b00e0cc0a81b01a04c04c5e01ed6407b4901ed140695901a524069450221640885102a1240482101ed2c07b4701ed0c0694b01a51c0694301a4fc0693b01a4dc0a84b02a10c0783b01e0cc0482101a06c0681301ed2c07b4701a52c0694701a4fc0693b01a4dc0884b02211c0783f01e0ec0783301a07c0681b01a04c07c5b01f15c06a5b01a95c06a4f01a92c06a470125740495b01256804957a5c55804955a585500494f01e5380494d0124f40492f01a4b80492d02a16c0784b01e10c0483101a0ac0682301206c0481a02206695018012058048130120440cc5b03315c04b5b012d5c04b4f012d2c04b47012d0c05a5b01695c05a4f01692c05a4701690c0495b012568049570325580494f01252c0494701250c0a85b02a12c0a8430120ec0a8390120cc048310160ac0582301206c048130225200784c0221200984401e10004b60a449b006a600225a00a86c00e1a0038640221829245ba4115c06a5b02a95c0aa4f01a92c0aa4701a90c0895a0225280692202216c0885a02215c0a85602213c0784e02212c0384a02211c0384602210c07842012076d945bb3115c06a5bb2895ec824f01a92ec724701a90e9323d01256ec615ab0c55eb0156aa453ea314e01252ea214aa6451e9814601250e94142a4c4f68405b9a012e3d04361c0c40a82b01a08c0a81ba3c0640481300c04409c52026d3409a3d02a8e40ca350268c40395a00e4c8089300424a80785e00e1680385601e1480383e0260f40383c0260e8088390220e0098360420d40b83400e0c80883100e0c00d82e0420aa7602603608809c5a026d340ca3d02a8e40ca3502a8c40995a6185000e93a0224e01092a01e1780385a00e158078520120f80e83d0120f00e83a0220e40883803a0d81083504a0d0048320220c4048300360b81082a9d00980d82202b1780ac5d03ed240cb410269680aa590269580aa5102691809a450265680c94a022521841320164a80785e00e1680385601e1480584e0321340584c032128088490221200c84604a11412844016108088410161027e03e5980c80682e0160a80582601a08809b5e02ad7409b55026d4809a560269540fa4e0269080aa3e0268f40395a6085080a93a0264a80892801e1780385a00e158078529f41396404201a0f80583a0160d80683200e0b80982d00e0b00982a0220a4088280260981282504a090038220220840382000e5680994a6044c80592a00e1680385600e12a7c03e58c0c80582a01609809d69a255a009c5e02717409b5903ed4409a5e03297409a4e02692409a4202a9068724000e5680895800e529801320164a80985e04a1741285c00e1680885900e1600385602615403854026148088510221400784e00e1280384601e10a7b03e5840c80682e0160a80582601a08809c590269380aa4d00e5297f13202a4a80984e00e1280384602610a7a03e5800c80682e02a0a80a82601a0880ab5d026d6809b5602ad56873540329780aa5d03e9380aa420268f809a3d0265697c14202a4e80a92a0224a00785e00e1680385601e14a7904e5741080683e0160e80583601a0c80682e02a0b40682c02a0a8088290220a00a82604a0941282401a0880882101a0800eb5e026d6809b56032d480ab4d02a9041095a0124c8089300164a80b85e04216a8205602e1480483e0320f40483c0320e8088390220e00c8360420d40d8340120c8088310120c00682e0160a80582601a0880ab4d03a97809a5a0269580aa5202a9341095a5ec5000a93a02a4a80892802e1781085aa001580b85201a0f80583a0160d8068320120b80a82d0120b00a82a0220a40882802a0981082504a090048220220840482001ed3c07b4e01ed3407a4b01e90c07a3b0128e407a330128c40794f01e52c0794701e50c0793f0164f40793b01a4e4079370164d40793301a4c40b92f02e48c0784a02e08804b5003697003a5800e95004a50a045700395800e5500495003a5300394402206003b4f00ed3803b4d00e92c03a4900e90c04a4100e8ec03a3300e53c0594d00e52c0394900e51c0394500e50c0694100e4fc0393b00e4dc03933a084be80123 16 65535 6 63 11 2047 22 4194303
def cc_70_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xc23e103081802c005c22e01700b805b86dc1493a11d0061f30267c2be01e84f21742ac71600a084652300fce43e06d8208100004 0x7d6ca711b003b5caecd4004a600325b2bf060af4d72bc05001f1a2bb464add15003b6c012d5004a3801a4e2ba03801b17007c5e01316407c5201314404c50ae0d3807b49adcd0807b41ad894ab515e01a566b415201a544069500324f40c9350324b58a0210225818913002a1500896801317ac235f00ed76c035b01ed66be35700ed56b935301ed46b334501a5240c93f01a4ec0c93701a4cc0c92dac816c08859ac414c088519a40ee400336200840a81b01a04c04b6001a98004968012582ac15400e51004b600169b006a6000e592ab1540131400695001a542ad46c01f182ac45400ed92ab35402f5aaaf56602f1aaae46601317804c5d01a96406a5101691404a3d0125aaaa166012568049590125600b956012548049510125400b946012514039440124f40a84902a1040483102a0640481101f17aa835e01ed7407b4901a5640695100e4d40e82101f17804b5901ed240395d01a5640395501a544088590221440e821a951b007c60046db005b6800ed9007b6000e4d007c5b01f16807c57a9d15807b5b01ed6807b57a98d5804b4f012d3804b4d01a56ea415701a52c0694901e51c0694301a5040793700e4d40e85b01e12c0784301e0ec0883901e0cc0783103a0840a81b01a04c03c5b00f15c06a5b01a95c03a4f00e91c03a4300e56c0395a00e55c0995600e51c0394600e5140393d00e4bc0692e00e4b40985b00e12c0384301a0ac0682300e06c0881900e04c03811a705900794c012d8005a6ca805b010860 13 8191 5 31 11 2047 22 4194303
def cc_70_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1895c1e88c49209183008df23bdc2788cf101d04b9c1708cdf09ba136056c00d411535a8c646ac822cced91e01636290c4240315038a06040420002 0x784c0221200984401e10005a6c02a9800896003e1b00386800e19008860b7916edd45703ed680aa5b01695c05a4f02a92c05a4702a90c0aa310164a80885b0221680885703e1580884f01e1380884b00e1280884700e1180884301e1080481dba916ee7457b98d6804a5bb949680ca57b909580da4fb8893804a4bb849280da47b8091804a43b7c90a9323d03256c0595701653c0d94b01651c0d943a4c4c68505b9a812e420430360aedc02901208c8302101606c0d81301e5300bd6502f1940ba5d03295405a4d01a92405a4501a9040ca3d01e5780b95d01e5700395a00e55a9e1550265500795201e5380b94d01e5300994a0125240494802651ada14502651007942012504049400324f41084902e10590031a4806413011b5c9b2d326000e5a003964ad85500394400e4d00393400e49006d6cb5c9800396800e592b514400e4d005a5201655ad515500e4e8039360164b58f021a440641101100e4d2d33600169b00396800e592b415400e51004d6c01f17004b6000e59004b5900e554088590221458e021a805b00795401e532ce01802f5b80bc59b60d8804b60b589b805a6db509b006a69016996d226201a98406a600329340ca450328f6d116eb405b6cf16c00e5a80496900e5a003966a7c59403964b3458804961012582c4155acc5500794eabc536a714c00e52803946a745140394401e5080c93d0421a4108616300c69001903c0440395c0125601195400e542a514c00e51005d6eb2d1b405c690171940bc6101696406a4a01691805a3d0165b80696d0465b2a414e01a5280994601a5080593d0161a40a86102a0c40a81901a0440bc5a0331580cb5a032d5803b4a016524059410164b4088390220c40a82102f5a80cd660171a80cc6601b17805c5d01a96805a5901695805a5101691805a450168f40696a0325980395a00e5580695201651806945b245100593d02a1240584102a0c40a81901a0440cd6a0175980cc6a03319805c5e01b17406a6a01699805a5e01697405a4e01692406a4201690406a400168f40696a0325980595e01a5740b95c01e5380394a01a5080593d0161640a85102a0c40582901a0840a81901a04406a4f01a92c06a4701a90c04a3d0125540494f01e5380494b00e5280494700e518049430125080493d0124bc0692e0124b40a84b02a10c0483101a0ac0682301206c0881901204c04811012562ad14c00e51004d60012d8006a600125a004960ab05329b1440324f004d6eb151b40bc69a7d1940bc61b1115406a590128f404959012562aa14e01252a9a1460125080493d0324f00a86902a1840483102a0640481101f1b004c58b04da003b64ae0d52bd344b051b007c6000ed92ab35400ed72bc350 15 32767 6 63 11 2047 22 4194303
def cc_70_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a8f941a934392c2928192808f4d8f018e438e408dc285e07b6a73606c5c61ea5cd454e04ddc43a93c1e3bc13b0332a22a2223d91e561b8b14db0ddc06dc001b 0x6c5e026d6409b4902e9640ba5101a524069480264f80693d02e4b80692202a1640a85102a0640681101b5b805c6901f1640bb6902ed8403a6901a96406a4d01a92807a4601a916fe24401a5640695801e5380694d0325300b93e01a4c80692e01a4b40992c02a1a40a86102a06406811012d800ba54be851004b68be45100b94401ad3809a4b02692409a39be852ef914300e4ac09923bdc12ef504300e0ac0982368404c0a844bdc9100896002a152f52440225a006c5e01ed6c05b5901ed26fc25b012966fb25301294409a3b01e8cc0695b00e5640694901e4fc0c93d01a4ec0993a0264dc099360324d6f81340324bc06923bd816c08859bd014c088510260ec0783367808c0a81b01a04c07c5b01f16803c5703315805b5b016d6805b57032d5805b4f01ad3805b4d02e96c03a4b01e90c05a3b0128e405a330128c40595b01655c0394b00e5280594900e51c0394601650c0594100e4dc0393600e4d40592f01648c0c85b00e12c078430160ec088390160cc0583102e08c0581b01604c05c5b01715c0bb5b016d2c05b4301696c05a5701691c05a46016916ee2440168fc05a3301a56c0695a01a55c0c95601651c0594601a4fc069330164bc0592e01a4b40a85b01612c0584302a0cc0582b01608c0681b01a04c07c5b02f15c04b5a012d0804a5b01296804a5702e95804a4301290804a3d01a56c0d95701e53c0694b02e51c0493101248c0392103e16c0b84b01e10c0482b0220a4048230120840a81b01a04c03c5b00f15c09b5b00ed2c03b4301a96c06a5a01695c09a5600e93c03a4e01693403a4700e91403a4300e90805a3f01a8cc0395b00e568039570265580394700e5180394500e4fc0493e00e4cc0393200e4bc0692e00e4b40985b00e12c0384302a0cc0582b01a08c0381b0220640381300e04403b4b00ed1c09a4b00e8ec03a3301a52c0694a01a51c0994600e4fc0393e01a4f40692f01a48c0984b00e0ec0383302a08c0681b01a04c03c5b00f15c09b5b00ed2c03b4300e96c03a5700e91c03a4600e916ee24400e8fc03a3301a56c0695a01a55c0995600e53c0394e01a5340693f01a4cc0392700e4980985b00e12c0384302a0cc0382b00e08c0681b01a04c07c5b03b15c10b5b02ed2c07b4301a96c0aa5701e93c06a4b02a91c0aa3f01a8cc0895a01e5080692202216c0885a02215c0a85601e10c058420220fc0483e0220cc0483201a08c0382201a07407c5bc6915f1835b02ed2c07b4301a96f1725701e93ef124d01a92eed24ac5491f13246c44917012440368fc06a3301a56eff15abf455ef315601e53ef214ebc45340b93fbc04f806933a504c80692fbbc4baed12da1816c0e84b01e10d9103302a0ac0682302a06eec01901a04c1801102f5940bc6501e97803a5a00e95807a5201e9380ba4d01e93009a4a01292404a480269180ca4502691007a4201290404a400328f40595d0165540594d01a5240594501a5040c9310421240b841b780a40c8210135b003a6800e9900596c02f5b80bc59ba49b80ca6d0369b003a6a0129a403a6800e9980ca6500e9900ca6201298404a6001e93803a4a00e91807a420328f40c96e0165b40596c01a5a405965ba0588069610365800594d0165140c9310421a410861b740a40c821012d5404b4f012d2c04b4a012d1c09b46012d0c04a4f01292c04a4701290c04a3b0128e80594f03252c0594703250c0492b0124a80692901249c0492601248c0492103e12c0f8430120ec0f8390120cc048310120ac0482301606c0c81301295404a4f01e93804a4b00e92804a4700e91804a4301290804a3d01653c0594b01651c0594301249c049260164940f84b03e10c0482b0220a4048230120840581b01604c04c5e032d7c03b5d032d6c07b59032d5c03b55032d4c07b510165140593f0324ec059370324cc0c85b0221640c8530221466b03b90c0cc0581b03204c07c5e012d6407b4901657403959016554039510164f4059350221640885101f16c07c5701ed6c07b5a01ed5ee3356012d3c04b4e012d340c95b01655c0594f0165340794b01651c0594501e4ec0393903a16c0784b01e10c0783b0220e40783301e0c40581b03604c03c5b00f15c04b5a00e96c03a5a00e95c09a5600e91c03a4600e91403a3d01656c0595700e53c0394b00e50c0392700e4980592502616c0384b00e10c0382b0220a40382300e0840581b01604c03c5b02716803c5700f15803b5b00ed5c03b4f00ed3803b4d0269680995b01655c0394301a5040393f0164f40393700e4d40393302616c0384b00e124038430221040383b00e0cc0581b03604c07c5b01f15c04a5b01296804a5703295804a4f01e93804a4d0128f40595b01655c0594b01651c0594301249c049260164940c85b01e12c078430120ac0882901208c0482101606c05813 16 65535 6 63 11 2047 22 4194303
def cc_70_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x885d86487f5c742d6d9a6c0662a65c1a512c46e9419537e7329528e728c024d024c0218d1d121d001d001d001d0018141800180013921380104d0b54080d0020 0x275a803d660271a803c6600f17803c5d00ed67203510269a805a6600e97805a5d00e93803a4900e90805a41c089000395a00e5600394a6dc4c80592a0261a80986600e12b1f03e6b40c80582a00e07408c5e00ed7404a590129440595d00e0e80882201606809c5b00f15c10b5b00ed2c0eb4302a96c05a5701693c03a4b02a90c05a3f02a8cc0394a0224c80592a02216c0885a02215f1d05600e12c0384a0220fc0483e0220cc048320160ac0582a00e07409c5bcd516803c57cc915809b5bcc4d6803b57cbcd5803b4fc84d3aef34dcac96c03a4bb8492729243c9c90403a3bc988cc0c95bc9456805957c8c5580594fc8853af214d0164ff2213e00e4ef21139c544cf13132c444c7011300164bec7123a2016c0384b2241271e043c701040383b9100cdac02301606c6401300f5b803c5900eda40bb610169b403a6900e99407a4d00e92803a4600e91403a4400e5b80796d0325b00394e01e5340c94c02e4f80793200e4b80392d00e1a40e86103a06407811c40d500892801a0b00882803e0900682002716807b5e00ed6803b5601ed480ba5d02696809a560329570f25403293405a3d01a8e405a3501a8c40b95e02e5740b94d0125300493e02e4f40493c02e4e80693901a4e01193602e4d4119340124c8069310124c00992e0264b5ab041c640e55d0310420640b8110175b803c6d0171a403c65016da40db6101696405a4d01a92805a4601691405a440165b80696d0265b00594e0165340d93e01a4c80592e01a4b40992c0161a40a86102a0640681102716809c5601ed6803b5600ed3803b4d016d2803b4900ed1803b45016d0803b4101292404a4100e8e407a3101a5680595600e5380394d00e5280394900e5180394500e5080394100e4f80593d00e4e80393900e4d80393500e4d0039320164c4069300164b8069220221240884100e0e407831016064068110275a803d6601f1a803c6600f17803c5d00ed640bb5100ed2407b4101a9a805a6600e97805a5d00e93805a4d01693003a4a00e92403a480168f806a3201a5a80996600e5780695dc585700394e0165340b93e01a4c80392e00e4b40385902a1440384901e1040582901a0840a81901a04409b4b026d1c03a4b00e91c03a3f00e8ec06a3a00e8dc03a3600e8cc0994b02e4ec0b93300e4ac0392302612c0e83b03a0cc0382b00e08c0b81300f16c03c5700ed6c07b5a00ed5c03b5600ed3c03b4e00ed3409a5b00e92c03a4300e8ec03a3900e8cc07a3101a56c0795a01e55c0995600e53c0394e01e5371414c00e4fc0393e0164f40792f01a48c0985b00e12c0384300e0ec0383900e0cc0783102e08c0781b01a04c0cb4b032d1c0ca4b0368ec0da3301652c059470164fc0593b01a4e80393700e4d8039330164bc0592302a12c0a83b02a0cc0a82301606c0581301716c03c57032d6c03b4b016d0c05a5b01a96805a5701695805a4f01693805a4d0168fc05a3e0168cc06a3201a56c0695a01a55c0c95601653c0594e01a5371214c01a4fc0693300e4bc0392e00e4b40a85b00e12c0584302a0cc0582b0160a40582301a0840681b01a04c09c5900ed2809a4e00e92803a460269080994e02e5340b93d02e4b40692902e494069216a80c71002958008403b4a02696809a5600e8f40995a0265580394e02e5340b93d02e4b5a9031c380a5a302102716803c56026d6809b5600e9240ba4102e8e40ba3101a5680995602e4b80692200e1240a84102a0e40a83102a0640681100ed2c03b4702692c09a4a02691c09a4600e8fc03a3e01a8f40994b00e4ec03933c2c4af0a12302612c0383b00e0cf0902bc2008da7013c18d2f0534702e92c0ba3b02e8cc0694b01a51c0393700e4d80393501a4bc0692302a12c0a83b02a0cc0a82301a06c0681302696809a5600e9380aa4d00e529a613202a4a80985a02615b0303e68c0c80a82a00e07409b4b00ed1f0f24b00e8ef0d23301a52f0014abf851ef8146c304ff0713ec104f40b92f01a48e8704b00e0ef0203368808c0a81b01a04c03a3b0268cc0694501a4fc0993e01a4f40692f01a48c0383b0260cc0a82301a06c0681301ed2c07b4301a93c06a4d01a92c06a4a01a91c07a4601a9170024401a8fc06a3301a5540694f01e5380694d01a4fc0493e01a4cc0493201a4bc0692e01a4b40784b01e10c0a83301a0ac0682301a06c0881901a04c06811 16 65535 6 63 11 2047 22 4194303
def cc_70_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb221aadda39d986d911d8e0c83e97c9d722a6add670f634f5b21541c510c4a1c474b474045873ba83b0233dd31c82adc22e01bdc18cc11dc09a1016100830002 0x5c5b01715c0cb5b016d2c05b4301696c05a5700e91c03a4600e91405a3f0168cc0395b01a568069570325580594701651806945c485100693f00e4cc0592f0164b80692d02a16c0584b01610c0a8330160ac0582301a06c0381300ed2c03b4300e93c06a4d00e91c03a4500e90c06a3f01a8cc0395500e51c0394600e5140393f0124f80393300e4c80392f01a4b80392d00e12c0384302a0cc0682b01a08c0381b0220640381300e04403c5e00ed5c03b5500ed1409a5b01296409a5301294403a3b0268cc0695b01a564069490264fc0c93d00e4dc0993501a4cc0c92f01a48c0985b022164098530221440383b0260cdcc02302a06c0681300f16c09c5a00f15c03c5600ed6c09b5a00ed5c03b5600ed3c03b4e00ed3409a5b00e92c03a4900e90c04a4100e8ec03a3301656c0995a01655c0595600e53c0394e0165340393f00e4f80393b00e4e40393300e4c805931bb84c00592f01648c0985b00e12c0384900e10c0884100e0ec0383372c08c0581b01604c09c5b00f15c04b5a00ed2804a5b01296804a5703695803a4b00e92803a3d01a56c0d95702e53c0394701a50c0493101248c0492103e16c0384b02e10c048310120ac0882901208c0482102a06c0681301b17805b5901ed2404a59012944069490164f4039360164d4099340221640885101f16c03c5702ed6c03b4b01ed0c06a5b01695c05a4f01693403a4b00e92803a4700e91805a45bb891005a3f01a8cc0695b01a56806957ce45580594f0165380594d01a4fc0493e01a4cc0493200e4bc0392e00e4b40a85b00e12c0784302a0cc0582b01a08c0681b0220640681301a04409c5b00f15c10b5b00ed2c0eb4301a96c0aa5702a93c03a4701a90c0aa3f01a8cc0895a00e5280893201a4880885b0221680885702a1580384b00e1280883f0120f8088330120c80682301a0880381d02716c03c57d30d6c03b4bd28d0c06a5bd2496b47257d0495b4024fcfc93b3e24d00e91f2124501a90eed2420368fc06a3300e56f3d15a02655f3c15600e51f3b146c845140d93fce84f803933a884c80692fce04baed12da2816c0384b91410dc503302a0ac0682302a06f3701900e04c2601100f15403b5500ed2c03b4acb896403a4b02690c09a3b0128e409a330128c40595501653c0394b02650c0593f0164f40592f03248e8905900e12c098430260ec088390260cc0883171008c0581b03204c03a3b00e8dc03a3300e4fc0393b00e4cc0492f01249c0492300e0ec038330120ac0482301606c0581300e8ec03a3300e4fc0393b00e4cc0592f01648c0383b00e0dc038330220bc0882301606c0581701604c03c5e00ed7c03b5e00ed7403a5e00e96c03a5900e94c03a520129473425000e8ec03a3300e57c0395e0165740393f00e4ec039330164bc0592300e1780385b00e1640385300e14808851ccc1400383b00e0cdc202301606c0581300ed5409b4f026d3809b4d00e92c09a430268ec07a3301653c0794e01e5340593f01e4f80993b01a4e40793301e4c806931c004c00592f03248c0384b02610c0983b01e0cdc102301606c0c81300e8ec03a3300e4fc0393e01a4f40692f01a48c0383b00e0cc0a82301a06c0681300f17803b5b00ed6403b4900e96c03a5300e8ec03a3300e57c0395e00e56c0395900e54c0395201a5473015000e4fc0393e0324f40592f03248c0385b00e14c0383b00e0cdbf02301606c0c81300ed6809b4a00e96803a5600e9280593d0164b4059256f80c72d02958c0872d568c409000895003e1700385800e150088500275a72e56802717809c5d00ed6804b5800ed2809a5e04697411a5c00e96804a5900e96003a5602695403a5402694804a5101294007a4e00e92803a4601e9080995e02e5740994e026524099420325070f1400164f40592d01a4a40592501a48409859042145bd031cb00a561021c38900089500275a803d660271a803c6600f17803c5d00ed6803b5800ed2809a6a02699803a4a00e8f40996a0165980395e0165740394e00e524039420165070d1400164f40592d00e167200516f00c72a0296b408404c5e00ed7403a3a0165740492d0221640885101208409c5b00f15c03b4a01296c04a5a01295f2825600e92c03a4a00e8f40c95b01655c0594f00e52c0b9430124f40492f0124b40f85b00e12c0b8430120c40482b0220a4048230120840581b03604c09d6a00f59807c6a00f19803c5e00f17403b4a01e9a809a6600e97807a5d03697003a3d0265a80996600e5780795d00e5380394900e5080794101e5000592d01a4a40692100e1640e85100e1240784103a0c40e82901e08403b4f01ad3806b4d00e92c09a4300e8ec09a330165540994f0265380c94d0264fc0793e00e4ec0693901a4cc0793201a4c7001300324bc0692300e12c0984300e0ec098336ec08c0a81b01a04c05a3f0168f807a3d00e4ec0593301e4ac0792300e0ec0583301e0ac0782302e04c05c5e016d6c05b59016d2403a5f01697805a5b01696405a5301694807a51c9094003a3f0168f809a3d01656c0595300e4ec0593300e4ac0992301616c0585300e0ec0583300e0ac098236e404c03c5b00f15c03b5b01ed6803b5700ed5803b4f00ed3803b4d01696c05a5a01695c09a5600e93c03a3f00e8f805a3dbb88f00995b00e52c0394300e4ec039330164ac0592302616c0384b00e10c0383b00e0cc0582b01608c0b81300f16c03c57026d6c03b4b00ed0c05a5b01a96805a5701695803a4f00e93805a4d0168fc05a3300e56c0395a00e55c0995600e53c0393f00e4cc0392f0164b80392dbb84b00985b00e12c0384302a0cc0582b01608c0381b00e04db81400224e00484c012d4303140 16 65535 6 63 11 2047 22 4194303
def cc_70_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d21865b82ce7b1f7986798079417940790172d96b9d645d630559e5529d4b5d40ea3f853665338b2cdb261b228e1adf1a811a801906190018c1129908690021 0x36745ee58d7f9535d016d6f54359016d5f32355e48d4f9135101696ee5259e2c94f8a251e188ef68233d9c5240593fd1c4ef4113a0164df23136c5c4cc0592fb2848c0585b24016760053d7c1466c03b91c0cdda02301606c6701301f15407b5501ed2c06b4a01e92c05a4301e8ec07a3301651c079460265140793b01e4e8069390164dc0793601e4cc069310164bc0b92301e12c0584301e0ec0783302e08c0581b03204c03b5901292404a4100e8e407a3100e5240393a00e4d80393500e4d0088490221040383901e0c403d6e00f16407c5800edb807b6dd70db003b4e01ed3403a6902e98403a4901e9040ba3901e8c40396900e5940696100e5280394900e5180394500e5100794100e4d80393500e1a40e86100e1240784103a0e40783100f17803a59d649440395500e16757051d651b35746c01f1780cb5fd68d780cb5d00e96f5825302e8ec05a3300e56c0695900e55c0c95301a5440393700e4d8039350164bc0c92300e16f560530320ec0583376008c0581b03204c05b55016d3c07b4e016d3407a4b01e90c05a3b0128e405a330128c40594b01e52805947016518059430164dc059360164d40592f01648c0784b01e10c0583b0220e4058330160c40b82301606c0581301717807b5b01ad6407b4903296c04a5903294c04a510268ec07a3301655c039550165140993b0264e8059370264d8079330164bc0c92303216c0885903214c088510260ec0783375c08c0581b03204c04b480161300884803e1100584002f1780bc5d026d680bb4a012d2007a5e00e96803a5601e94805a4e02e93405a4c02e92804a490129200ba4604691411a4401690804a410129000995a0325640995602e544099460265140593d0164b406929016494069210421240b8417580c75202959808407c5b02f15c04b5a012d0804a5b01296804a5702e95804a4301290804a3d03256c0595702e52c0594701e50c0493d0124bc0392d03e16c0b84b01e10c048310120ac0882901208c0482101606c0d81301f16c0ec57042d6c0bb4b01ed0c0aa5b01695c0aa4b01691c07a430168fc0aa33022568079420224c80592a02216c0885a02215c0e85601e10c068420220fc0483e0220cc048320160ac0382a01607407c5bd7516b5b457d5515805b5bd50d680cb57d4cd5807b4fce0d3af134dd4496c0ba4b01e90c0ba3bd408e405a33b7c8c40c95b01655f4014bcfc52b3e14901651f2214601e50ef11410164df22136cec4d40592fb2048e8b05b03a12c0784303a0ef4f0390160cc8703174008c0581b19404c04a4c00e0b00882803e0900382000f16807b5e00ed6803b5601ed4809a5e03297409a550269480ca4d0168f406a390168d406a31026558099550265340494c0124f80993d0124f00993a00e4e4039380464d8099350464d00493200e4c40393002e4b80992d73c1074d0395900c41081902604403b4a02696809a560265680995600e538039420124b40e8310220a40882100f16807b6a026d9803b4d0269a809a6600e97807a5d00e95403a520168f405a3501a8c40396a0265980395600e5540793600e4d74b13401e4b80392d03a1040e83901e0c40e81900e04403b4b026d0c06a5500e91c09a4601a91406a3f00e8cc0695501a53c0794e01a5340394701a5140694301a5080693f01a4cc0692b01a4a80384b02610c0a83301a0ac0382301a06c06813016d2404a49012904059590164f4039360164d4059340164b80692202212408841016064068110175b805c6900f19407c61016da40db6101696406a5801693805a4d00e91805a4501691006a420168f806a320165b80696dd205b0059460165140d93e01a4c80592e01a4b40586902a1840582901a0840a81901a0474516c01717803a550165674515101616743051d0c9b006c5e016d6c07b5900ed5c09b5301ed4405a5bd1894c03a3b0268cc0995fd105780995d00e4dc059360164d40992f00e48c0585bd0814c0383b0260cdcd02302606c0381301f5a803d660171a809c6600f17805c5d00ed6407b5102ed2405b4101a9a805a6600e95803a5500e95003a5201694406a5000e91803a450168f806a3200e5a80996600e5580395501651803945c585100b93e00e4c80592e00e4b40385901e1440a8490161040582901a0840a81900e04403c5b00f15c05b5b01ed6807b57026d5803b4f00ed3806b4d02696c03a4b00e90c07a3b0168cc0395b00e55c0394700e5180394500e4dc0793600e4d71413400e4bc0392302616c0384b00e10c0783b0160cc0b82300e06c03813 16 65535 6 63 11 2047 22 4194303
def cc_70_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd50b4c2ce17284ca03280c612f88bd06f40bd02f40bd02a93a80a886a20268899064c693022c860ad05f3c14d86330ccc02f10b811858018 0x4c6c01b16003b5001695003b4501252408849022105e602100f1b003b60de89b010860de89b006a5401a4a37902801358007c50012d4004a5801294009a3cdc04a36c12401ed3004c5e01b16404c5201b14404c50dd8d3807b49dd4d0807b4101ed03742420268eb7315e01a5677215201a5440993a0264d9e502101314007b4001f18004b600129a004a60dc09500592401b17807b5901ed476e15e01a5740694900e4d80a82101314007c60012d80049680125836c15401a4b36a46c01f18004b600225a00e86c0161a0058640221800dd6ee151b803c6de0d1b007c6900f1978246201f18407c60dfcd8804b60026d2b7e26edf49b77c26c0169a804a690129a005a66dec99405a64de098804a6101298377255dc495009a3d0365640994a0265180592ddbc4a806929db44a36b1260164940592401a48410869042185e4031da40a4e102101717c05c5b01715c05c53016d6c05b53036d2c0db4301693c05a4b01a92805a4701691805a430168fc05a3301a53c0694b01a51c0694301a4fc0693301616c0585302a12c0a84302a0cc0582b01608c0681b01a04c0895893c50007858d8c130038440169524e1500225200785c0261500384878c500089380121336346c01f18003b640164d004b600175bb6646d0171a405c65d9518405b69d90d8405a59d0892805a460165a805968934509e21320164ab6204e0261280984692010b6103e76c0c80581d042d2c10b4301693c0aa4b01691c0aa430168fc0aa33022508089320164a80884f01e1380884b00e1280884700e1180884301e1080883f0120f8088330120c80581d 14 16383 6 63 11 2047 22 4194303
def cc_70_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0c7837ad0dd4969e2d1b862c2c445793ed37da2133c256c48a8d0a29fc63f807b10f4099162630490c90090470fc419183200409050c08080e08007 0x2716809b4d03699409a5a02695805a3d0368e806a3901a8e3a12360168d40ca3401a8c40d96501e5780395a00e558079520124f80c93d0124f00d93a01a4e406938e804d80c9350324d00493201a4c4049307bc1079f0393940c41081903604406b4f01ad3806b4d01e92c07a4301e8ec04a3901e8cc04a3101a52c0794a01a5240794701e5180694301a5040793701e4d80393502e4bc0692301e12c0784301e0ec0883901e0cc0783102e08c0a81b01a04c03b4f00ed3803b4d00e92c03a4900e90c04a4100e8ec03a3300e53c0594d00e4fc0393b00e4e40393301a4c40c92f01a48c0384b00e124038430221040383b00e0cded02302a06c0681301293c07a4e01292c03a4a01291c03a4601290c04a420128f40c94f01a52c0c94701a50c0493103e12c0f8430120ac0882901208c0482102a06c06813042d2c10b4302a93c06a4b02a91c06a4302a8fc06a3301a4880884f01e1380884b00e1280884700e1180884301e1080883f0120f8088330120c80681de88d2f9e343d9c9540ca4f01a92f4924a03291f2524601a90c0ca3f01a8cf6715503253f9d14e01a52f3d14a03251f9c14601a50eff1420324ff9b13e01a4cec61329bc12e540437ac0cc0a82b01a08c0a81be680640681315c04404b600129800da5401a4a0059240225800786002a1500682c01609005d6e0171b809c6d01f1b005b6a016da405b68016d9803b6500ed9009b61016d1805b450169a790261e6092409a410268e785231016564059490164f4039360164d4059340161a766061e5c124098410260e65303100ed1c03b4600ed1403a4b01292403a4300e90403a3b00e8e403a33e0c8c40394b01a5240393f0164f40393700e4d4039330164becb12300e12c0884900e10c0384100e0ec0383900e0ce510317a408c0581b1a004c04b6000e9800896000e18005d6e0271b405c6a0171a405c6801719805c6501719005b6e026db403b6c016d3805b4d0169a78f261e2492782241e508e7782310165640594d02652805946016514059440264e8059390264e005869d941866e049940107930399200c405b4f016d3805b4d01e92c0ba4901e90c07a4101e8ec04a3901e8cc04a3101653c0594d01e52c0794a01651c079460165172414401e4ec0793a00e4e40592f02e48c0784b03a1240784301e1040783b0220e40783301e0c40b82301606c0e813012d63813400129638e24c00e91380350012d2007a5c02695003a480165538e46c01f18003b640164d0089600175bb9046d0171a405c65e3d18405b6a012da37f342e3493809a4a02691b782420168f405959d18528059460164f405869d90185e8031e300a5db021012d0804a4f01e93804a4b00e92804a4700e91804a4301290804a3d01653c0d94b01651c0d9430124f40f84b03e10c048310120ac0882901208c0482101606c0d81300f1b005a6801699003c6c00f1b00bc600225800f86c0161a0058640221800dd6e0271b803c6d00f1b007c6900f1978946201f1840bc60026d0b8826e0269b40ba6c0169a803a6900e9a005a6602699405a6402698803a6100e98009a3d0365640394a00e5180592d01a4a40592501a484108690421878702902608407c6ce04d8005a680169937625401649003b4200e91b8424500e8f40592d016495e7031da80a4e302100f1b3803600169a005a64dd49500592400e8d0059240168d38146ce0118004a68016993742540168d005924 15 32767 6 63 11 2047 22 4194303
def cc_70_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa405411e82050409f853f026e44d0399831a65f30be407a0af305dc2b49c6900cb1d82528de5084a101382a01c31ba4b6057009c404bc060c0a08005 0x16573bb15001b5b3a946c026db004a60016573ba150ef8183bc15ceec14006a68ee8993722540165b00495401e5300493cee4060089607c84c00e8540225a004c5e01ed2409a3af0457c0595defc56c06959ef455c05955ee054c06951dc45140793f0264ec0993701e4cfb705b022167b60530221440983b01e0cdf102124c06c6c01300f16c03c5700ed6c03b5701296c04a5a01295c09a5602656c0995700e53c0394b00e51c0394300e4fc0393b00e4dc039330124bc0492b01249c0492302616c0384b00e10c0383b02e0e40383300e0c40482b01208c0e81b03a04fb326c01a98370254016593b115401ed0003c6c01f18004b60016993b125401316804b6aec8d9804b4d0369ab6f26601e97807a520128f804a3d0128f00da350128c804a310128c00d96aec0598039560124d80d9350164d00492e0124b40484103a0e40483103a0640d811eb89b006a600465b00396800e5900696000e51006c5e00ed7407b5900ed5407b51012564069490221640885102a08407c5beb515c06a5b01a96806a57db495806a4f01e93806a4701a90c06a4201a56c0695a01a55fac15601a51c039460124bc0492e0124b40a85b02a12c0784302a0c40682b01a08c0681b0220640681301a047a936401a8e006a68ea49600596c0365836c15401316baa36adecd9803b5a0129aba82660129340da3e0128f406a3ce845ab6b16601e578079520124f80493d0124b80492d0124b00d929012488049210124800484103a0e40e83103a0a40482101f16c0cc5701696c0ca5a01695c05a5601692c03a4a01656c0c95a01655c0595601653c0594e01652c0594301e5080492f0124b80492d03216c0e84b01e10c0582b0160a4058230220840581b01604c07c5b03b15f9f25bda495c07a4f03a92c0ea4701e90c0895a01e5080892a02216c0885a02215c0e8560220bc0682e0220ac0582a02209c0582602208c0682201207407c5bf1515fb434a01296fc425af0895fb5256ed08f79e15bda055c0794fd2852f2614701e50c0492fb7c4b7af12beac4a7a7127e9849404923a504868c05b03a12c078437c00c40e82be940a4048233540849201b1a404c0682c0220a00c82401a08009c52026d340da6500e96803a560168f406a390168d406a310365940795e00e5680395601e5480393e0264f40393c0264e80693901a4e0099360324d40b93400e4c80693100e4c3a30390260c41081903604406a3c0124b00492001a8f00892801a0b00882803209006820 15 32767 6 63 11 2047 22 4194303
def cc_70_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x86a385c38485830682c182c081c47c5676586e2167d962175bd9561750d5491f40a23a5934d6320b2b5b245c1e58166014c60f56089b07c30295014501010004 0x3b4b036d0c06a4f01a93403a4b00e92803a4700e91806a45cc091006a3f0368f806a3301a8c80694f0165380694d01a4fc0493e01a4cc0493200e4bc0392e00e4b40384b02a10c0a83301a0ac0a82901a08c0682101a06c0881901a04c068117ec50008938012130089681ec48006868f640b00582400ed507a1300224a00683c0320d005828012d83d926c01a9800396400e51003d6e00f16403b69f74d87dc26d00e9a403a65f6c9875624d00e9140396a00e5a00394a7e84c879122f680f9f5032f600b80c82a0320987402200e07403b4b03ad0c0ea4f00e92c03a4703a90c10a3f0428cc0394a0224c8089220220fc0483e0220cc048320220bc0682e0220ac0582a02209c0582602208c0682200e077ed45efb4d2403a5bf34967ea253fa494403a3bf148cfe415ff8c5740395bcf456403957cc8557df153f785475b13fd544f40393b00e4df2f135c684cee712fb3048c0385b998167d7053f581440383b9640cdf402326006c73013012d3c04b4e012d3407a4a01e53c0794b01e51c0794301e4fc0593d01e4ec0693901e4dc0593501e4cc0693101e12c0784301e0ec0883901e0cc0783103a0840e81b03a04c03b4f00ed3803b4d00e53c0594d00e52c0394900e51c0394500e50c0694100e4fc0393b00e4dc0393300e12c0384900e10c0884100e0ec0383325c06c7101301a93c06a4b01a91c06a4301a8f40694f01e5380694b00e5280694700e5180694301a5080492f0124b80492d02a12c0a84302a0c40682b01a08c0681b0220640681301a04405a4f01693805a4b00e92805a4700e91805a4301e9080594f01652c0594701650c0492f0124b80492d9c412e570430160ac0582901608c0882101606c05813d4893f4d24bcb091f1924302213c0784e02212c0384a02211c0384602210c078420220bc0682e0220ac0582a02209c0582602208c06822012077ce34a04693fd424e01292fcd24a04691fd324601290fc4242d4453f4c14bcac51f18143b984f40492fb944b41192bf484a411927f4449404923b184867004b95810df303103e0afd002901208d5c02125806c70013012d5404a4f01e93804a4d00e91c04a4501290c04a420128ec04a3a02653c0394b00e51c0994300e4fc0493d0124ec049370324d4039330124bc0492b01249c0492300e12c098430120ec0f83900e0cc048310120ac0482303e06c0f81300e95403a4700e91803a4500e8f40394f00e52c0394700e50c0392f00e4b40392b01a4a4039270164940392300e4840384b00e10c0382b0220a40382300e0840f81b03e04c03c5e00ed140995f0165740995b01a564099570165540995301a5440993f00e4ec039370264cc0985b022164098530221440383b0260cc9501b1bc04c06c5e00ed7405b5900ed5405b5100e5640694900e4e8039360221640885102716c03c5701a96c06a5701a93c03a4b00e92803a4700e9180695b01a56806957f2c5580694f0165380392f00e4b80392d02a16c0384b02a10c0682b01a08c0681b0220640681301a04409c5b00f15c0cb5a01696c0ca5a01695c05a5601690c06a4201656c0595700e52c0394a00e51c0394601650c0392f00e4b80392d03216c0384b02e10c0582b0160a4058230220840581b01604c09c5b00f15c0fb5a02ed0ba325be1c95c0ba4f00e92c03a4702e90c0394a02216c0885a02215c0f8560220bc0682e0220ac0582a02209c0582602208c0682200e07409c5b00f15fce35aed0d0803a5bf3496809a57f3095bb423de8856f8615702e53c0394b00e51c0b94300e4bee112d02e4afca12902e49fc912500e48ea2121a3416c0384b02e10c0b82bf200a4038233dc0849401b1b804c05a6c0129a011a64012983ae12801649003d6e00f16403b4a00e9b807a6d0469b003a3df185b40396900e5940d96101e5340394501e4b7ad1290324940792100e1a40e86103a0c40e82901e08404b4a01295404a4f01e93804a4d0128f40794f01e52c0794701e50c0492f0124b40492b01a4a404927016494049230124840784b01e10c048310120ac0882901208c0482103a06c0e8130129a3b312801649004d6e01f16404b4a01296404a580128f409a3cf0c5b40d969dec5940d961ddc5540492dec84a7a81250124840e86903a1840483103a0a40482101b5b004c5cf005a005964dcc513bc154f009b006a60016593b1154 16 65535 6 63 11 2047 22 4194303
def cc_70_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9dad1d7a04dbb1665c2ac7d50229c148ac7960f201d05378a6a1496f8b1f130c24084410022 0x4b420128f40794f02652c0994701e50c0492f0124b40492b01a4a404927016494049230124840984b01e10c0482b0220a4048230120840f81b03e04c09b4b01ed0c06a4f01e93806a4d01a91c06a4501a90c06a4201a8fc06a3301a51c0394601a5140693f0124f8069330124c80692f01a4b80692d02612c0784302a0cc0682b01a08c0681b0220640681301a04405b4b00ed2809a4b01e90c05a3b0128e405a330128c40594f0165380594b01650c079420164fc0593e0164f40592f01648c0984b01e10c0583b0160e4058330220c60102301606c05813026d2c07b4301e93c09a4b02691c07a430428fc10a3301e5080883f0120f8088330120c80882f01a0b80882b0160a8088270160980882301a0880781dfb5157ed35502692c07a430268eff223901e8cfc423101e53f5d14d02652c09947cc45140794301e4ff5413d0264eff11390264dff013501e4ceff131ba84bed912302612c078430260efef03901e0ce3c0317fc08c9b01b20004c03a5b00e94c03a4b00e90c07a3b01e8cc0395f00e56c0395700e54c0394f01e5340394b00e51c0394500e50c0793f01e4ec0793701e4cc0b92f02e48c0385b00e14c0384b00e10c0783b01e0cc0b82303a06c0e813fa09b006a6000e5900394402258003d6e00f16403b6a00eda003b4a00e8f7e716d00e5a403965f885875814d00e516d81310324b7ec129032496cd12100e1a7dd0617f80c7eb0297d408403b4a00e8f40b94f00e52c0394702e50c049310124bc0492d0124ac0692901249c0592501248c0492100e12c0b8430120c40482b0220a4048230120840f81b03e04c04b680129a2d7130fa04a005924012d8004a6002e95007a4c00e9100896001a1800e85401e1300384400f5b80cd6d01b5b003c6e00ed6403b4900e9a7e7261f989640ca5100e5a80396900e5a00396600e594039640325840395600e5540393a00e4d80393500e4d00c92eb5848803869f70187e50590321440c8191fc04405b5b01ad6405a5b01296405a5301294403a3bf188cc0395700e5580395500e4ec0393a00e4dc039360164cc0592f0164b805923b504880585b022164058530161440383b9680cdfc02301606c0581901604c7d01100e952d324001a8e00ca340125300493c012d8004a600225800586000f5b803c5900eda7e23610329b403a6a00e9a403a6800e99803a6500e9900ca4d00e92803a4600e91403a44ba08fad223200e5b80c96d0165b00394e0325340c94cf844facd13200e4b80392d00e1a7db0612680a47c021f8006474011 15 32767 6 63 11 2047 22 4194303
def cur_70 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_70_31 (Nat.sub p 992)) (cc_70_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_70_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_70_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_70_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_70_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_70_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_70_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_70_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_70_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_70_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_70_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_70_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_70_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_70_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_70_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_70_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_70_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_70_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_70_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_70_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_70_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_70_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_70_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_70_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_70_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_70_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_70_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_70_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_70_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_70_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_70_0 p) (Nat.blt p 32)
def f_70 : Nat → Nat × Nat := unpackForestF 0x7de8e7ef273f7935fbc1c802d2fd6693f5929fac14fac94fd64a3f4128f9530fca967e50b3eb15ff58aefc0d87e027df0019f58a9fac547d86c3ec26df6130fb00fbd94d9ec02ef5829fac1440168fe824ef41237a04a7d024be802900525f90d6bc84b5e4256f2cab7904a7c824be40290051df8c5b7a58afd2a5af0cb6f4a95fb62bfe026ced8adf7c183b62afdd95ceec28772993b9031db153ed82df6c14fa54add2a3decd36760d9bb14a9d8166e9495f5c9b3ac8afd6156e9494f50daba94b1d4266e9493f4a497a505200a33e8c1cf34d2f9f46dcf936e7c1cf34d0f9a29dcd146e689f73406401297cba49e5c24ebed7f5f6bbc9a39e4c1cebed4f5f6a3c646de3230f1d1b38c49dc6029d7d29ebe947878c5c3a6ee1c14ebe8ef698ddc2245da6366d318b808d9c0460da5b16d29bb694dbb4a6cda532ef29b379051b4a62da52aee4d3b72685b9242dc8af6e454b694a9b8254da4956dc57b69251b6154da4936d51b369053afa33d7ca4ec31b7618c3b0b61d8e366c213b6107daf853d7c2880251f4f8b5ae36cd3e2beacd7b598d9ab253d5e366ac14f4f8ada7b5ad3dab6a40a74f4b7a7a39d3c1c8024ff4d0739bb5bd2c9a66ed0f374b5a416ccdd2be8494f452a3a115ed0d3668414f374ad9ba4fcdd2766e937372b59b956cdca366e4fb392ad9b92ecdc0c8024ef1c8b599a50ccc2863915b1c6b598150c71ab6595a32dad196029c712de540a71c48794256c7120e388cf1c2b592250c70ab6384fb1c2738fb51c7c1f63810f1d0ad8e0410049bdd915f190737635bbb12be2c572ec48f8a14cbb123624532ec48b88029c0925e1c0a7024678113fc2095e1048f0805784023c089f60ad2f0568f8113dc0c1f6040ceec48980244bb0ad5fc912ec2af7a25bbd129df252ef92877a134bdd225e816ef54897a053bb0ab5d853aec29b7613ebb0975dc912ec25b7601900499db916ee84dd74162b722bdb8d6adc4b56e256b8dab5b893adc4956e246b71215bb16edd8af6e02900497db45168f8b766b62b5d3059a9bad52ab66a6cb4db059a98acd2dd6696db34b659c062cd2c547c57b2e36d1e95ec928947a4fa3d23d1e56ac48db62455a3cabd62d7ec18d958b5bafc30562d5ebc6b95e050aea325740e2b16a75a34ead1a156894ab42bd5a152ac5a2d6216eb10a747956aaab355519aab8d955c54aadaa55459a8f29f5435ea922b548d5aa58d952157a3ca751e52a9aad55016ca6ab35351aa9a8cd4dc58a6daa53459a8f28f47946a54ab52a5529503147942a3c9ed2116e914d948457a3c0c80248e7369739b439cd27ce692e89ad139a47a1daa4e690e7347f39a339cc275004be812b9401239cc234f253e792973e5689e4a3cf4952792873983e9cc174e8d2e754713a3439cc1300212e7146b2e35b9712dcdb18a6d0dd2e2579adb34b88fe694cd2e233970ad4b816a6325f3215498c91cb815a602b7301579701f4bc55a5c05d2e0260041dcb49b6048af2c03c95d1ac08d6e5504b0225b922374a4116488d92446293a3649d182482c52406e92036c901b249079240628112bc8c092044970224790db34088fe410d91f2668fcad47c092044670205a8e936c74956040af10a5b88529c4257e354d91095b8cd3044255e304a11815c8b93245c4f2212a71435e8a1a945053a2828514052884a2c4c9522125f1116c888b24445522124702056874adc3d1b21d2af0203e859b342c99a174d90ba5485caa42c19a0405f0a26c8422bc2457a104ad081568101740edaa0d0d903b6681d3540e99a084b10415481c3340809e0404d0201d00419c041320048b000452762dbead89fd0c8faa6d7edb03ea589f50dcfa86d7d4363ec0b1f50c44ec57275ad3e4569f16ac4eb427b2293dc171ec4acf60252752dbd4151db8daedb62796363cadb1e56a8edb4278db03b6589db0dced86d77d223bc8c9db0d8ee04c76c3113a95dd90d8e8d66746333a2da9d108ae9456749ad3a4969d10884ea4f71a3539c1b1c66cce32667192b38c095c76b4e3a5671cad38c0909d496d6d6a70c3635b599ad8d4e006c6b63337d5a1ad6d4d6b526b5353741b1ad4ccdc3506b4a935a179ad0bad84566c1ad360d59b02b4d81566b42e35c191ad0a44ea4764a35346d69a3684d403468d27346509a309cd205468c21324d519f488d013467c363249999d6a8c902564dad32c92996464cb13e6589932c0c993488ca24464cad3240909d486c445b635b631a9b18d0d8c445762c2e312d15892b4c425627518af6d0985088bda4f60c122f692d81ad0bda475f5aa2fc9117d048bda435ed1893a569696b4b4a5b5d6362ea5b1750d8b4a575c52b2e452971248b4a315a92d2dc1716a28ab59545aca22d4485692ac4e94259c222ba93d65048aea4b58ab42c41715d48eaf35457d222bc0915d4864e85a56236ab1155584daac2552742ba24d7d558d88935b548b62a4581126aea7b5c53ca82971914b270a635452c9a224d4d4369ca413450da1286949432baa225050c29224d15122bea026c448ada7adb13d6c0891574e9a8274571364c89b14c4dcaa26c511122a69735d4b92925c53931268971424bd2825c1491228a94c544a5b6252d91296a88913f4912a2485b1242c8921544489da391a11c8c08e45447da0238d511d6808e1544489ba34d41134888996c45d2022c4d1132c88a13444caa2244cc9d0ac84d66426332129550948a8546c42a2a214d51090cc4e84f419af20c574f98ac7cb5640caa1f256d016d87c9573ea2d1f5158fa6ac7d34e3e8ad1f4558f928a4e84e274251d75a8f44d87a06c3aeb31d71a8eb8cc75a5d3ad269d6914ec8b0763543ac3313a11ce74607393d39c1813a118d64b67204438a361c41b0d64ae6f94937ca29ac158d929e6c94b36dae1b251cd92866b054358161ac0909d08463366319ab18c998c64ac6726c3392a19c550c60cc6525432922194550c60bc63a5c31d2218c1589d05e622442da2d9845b0b68ae5fb5d2fcaf16c958b98b45cc562e5ad172d58b929c5b2462dc9b16c5589d05c50b6a2ca361641b0a16cc50b5a2bab415c170a16ac50a6a28533142968a14ac53a5829caa142198a44b0521542842f144510a10ac4e827278a513c4c09d04c0082320e2d932988990dc41c5725dab106d6c956cc41b4b24db3106d0c832b44185a2351d91c9508d4664185622dab106138830944184620c2110b16c858ae4183e20c1900206c8108a0145b1d1370fc154744d83a2621e9360f4980742c43a06e1d0368e81b0750783a06200a2b8e4170716ac0135b1bdb3004d2c6d0d8353661ad2d0d40d0026863446d0092b8cc1100249e012471662d8c09b0602d83006c1662b8b2d685b6ac2e24a16c1a0b2d0859248011320082d0ab1b4558aa010570d5af8a51b0356b6282600d5ab89ad704d4a025c6412d1c06ad4c4569c22b42114af08a548450a41ab450d52d86a94c414a81aa3b0f53607a9903d4a81aa330ec2e06cd14364b41ba540dd2206c8c835044010560bab305d1982f8d817c540bdaa05c1980209e1635e0a22b050d58298d814157008270041281ead41206c07ab303d1a81e8cc0fc5807daa03c1980208e010460642b03215019078010420562d82c5b0158ae0103e0122d824150104d80806c0122b81ad240d68a0205601da780ed2c092b803b4701da1808150040980204400819004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_70 : dagCheckRootsV4 m_70 g_70 ep_70 1011 bds_70 (dagTraceF m_70 s_70 9 f_70) (cur_70 0) s_70 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_0 : treeBlockF 0 32 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_1 : treeBlockF 32 64 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_2 : treeBlockF 64 96 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_3 : treeBlockF 96 128 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_4 : treeBlockF 128 160 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_5 : treeBlockF 160 192 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_6 : treeBlockF 192 224 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_7 : treeBlockF 224 256 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_8 : treeBlockF 256 288 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_9 : treeBlockF 288 320 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_10 : treeBlockF 320 352 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_11 : treeBlockF 352 384 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_12 : treeBlockF 384 416 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_13 : treeBlockF 416 448 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_14 : treeBlockF 448 480 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_15 : treeBlockF 480 512 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_16 : treeBlockF 512 544 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_17 : treeBlockF 544 576 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_18 : treeBlockF 576 608 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_19 : treeBlockF 608 640 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_20 : treeBlockF 640 672 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_21 : treeBlockF 672 704 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_22 : treeBlockF 704 736 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_23 : treeBlockF 736 768 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_24 : treeBlockF 768 800 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_25 : treeBlockF 800 832 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_26 : treeBlockF 832 864 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_27 : treeBlockF 864 896 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_28 : treeBlockF 896 928 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_29 : treeBlockF 928 960 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_30 : treeBlockF 960 992 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) = true := by decide +kernel
theorem nj_70_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_70_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_70_1 h1 h2)
theorem nj_70_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_1 (fun _ h1 h2 => treeBlockF_at nb_70_2 h1 h2)
theorem nj_70_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_2 (fun _ h1 h2 => treeBlockF_at nb_70_3 h1 h2)
theorem nj_70_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_3 (fun _ h1 h2 => treeBlockF_at nb_70_4 h1 h2)
theorem nj_70_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_4 (fun _ h1 h2 => treeBlockF_at nb_70_5 h1 h2)
theorem nj_70_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_5 (fun _ h1 h2 => treeBlockF_at nb_70_6 h1 h2)
theorem nj_70_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_6 (fun _ h1 h2 => treeBlockF_at nb_70_7 h1 h2)
theorem nj_70_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_7 (fun _ h1 h2 => treeBlockF_at nb_70_8 h1 h2)
theorem nj_70_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_8 (fun _ h1 h2 => treeBlockF_at nb_70_9 h1 h2)
theorem nj_70_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_9 (fun _ h1 h2 => treeBlockF_at nb_70_10 h1 h2)
theorem nj_70_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_10 (fun _ h1 h2 => treeBlockF_at nb_70_11 h1 h2)
theorem nj_70_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_11 (fun _ h1 h2 => treeBlockF_at nb_70_12 h1 h2)
theorem nj_70_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_12 (fun _ h1 h2 => treeBlockF_at nb_70_13 h1 h2)
theorem nj_70_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_13 (fun _ h1 h2 => treeBlockF_at nb_70_14 h1 h2)
theorem nj_70_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_14 (fun _ h1 h2 => treeBlockF_at nb_70_15 h1 h2)
theorem nj_70_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_15 (fun _ h1 h2 => treeBlockF_at nb_70_16 h1 h2)
theorem nj_70_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_16 (fun _ h1 h2 => treeBlockF_at nb_70_17 h1 h2)
theorem nj_70_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_17 (fun _ h1 h2 => treeBlockF_at nb_70_18 h1 h2)
theorem nj_70_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_18 (fun _ h1 h2 => treeBlockF_at nb_70_19 h1 h2)
theorem nj_70_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_19 (fun _ h1 h2 => treeBlockF_at nb_70_20 h1 h2)
theorem nj_70_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_20 (fun _ h1 h2 => treeBlockF_at nb_70_21 h1 h2)
theorem nj_70_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_21 (fun _ h1 h2 => treeBlockF_at nb_70_22 h1 h2)
theorem nj_70_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_22 (fun _ h1 h2 => treeBlockF_at nb_70_23 h1 h2)
theorem nj_70_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_23 (fun _ h1 h2 => treeBlockF_at nb_70_24 h1 h2)
theorem nj_70_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_24 (fun _ h1 h2 => treeBlockF_at nb_70_25 h1 h2)
theorem nj_70_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_25 (fun _ h1 h2 => treeBlockF_at nb_70_26 h1 h2)
theorem nj_70_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_26 (fun _ h1 h2 => treeBlockF_at nb_70_27 h1 h2)
theorem nj_70_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_27 (fun _ h1 h2 => treeBlockF_at nb_70_28 h1 h2)
theorem nj_70_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_28 (fun _ h1 h2 => treeBlockF_at nb_70_29 h1 h2)
theorem nj_70_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_29 (fun _ h1 h2 => treeBlockF_at nb_70_30 h1 h2)
theorem nj_70_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := block_join nj_70_30 (fun _ h1 h2 => treeBlockF_at nb_70_31 h1 h2)
theorem nc_70 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 1011 (dagTraceF m_70 s_70 9 f_70) cur_70) i = true := nj_70_31
theorem lb_70 : LowerBin m_70 s_70 g_70 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_70 kn_70 sub_70 gl_70 rc_70 nc_70

def m_71 : Nat := 0xff00ff00ff00ff
def s_71 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_71 : Nat := 0x1100370017007f
def ep_71 : Nat := 0x6004800000026000000680000000000000000000000040006000800110032001200200011000400140040
theorem epk_71 : ep_71 = edgePack 0xff00ff00ff00ff g_71 := by decide +kernel
def bds_71 : List (Nat × List Nat × Nat × Nat) := [(m_40, s_40, 7, g_40), (m_42, s_42, 7, g_42), (m_61, s_61, 7, g_61), (m_38, s_38, 5, g_38), (m_52, s_52, 5, g_52), (m_43, s_43, 5, g_43), (m_53, s_53, 5, g_53), (m_37, s_37, 5, g_37), (m_63, s_63, 5, g_63), (m_1, s_1, 4, g_1), (m_29, s_29, 4, g_29), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_15, s_15, 4, g_15), (m_19, s_19, 4, g_19), (m_21, s_21, 4, g_21), (m_3, s_3, 4, g_3), (m_17, s_17, 4, g_17)]
theorem kn_71 : KnownBin bds_71 := by
  intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_40
  · exact lb_42
  · exact lb_61
  · exact lb_38
  · exact lb_52
  · exact lb_43
  · exact lb_53
  · exact lb_37
  · exact lb_63
  · exact lb_1
  · exact lb_29
  · exact lb_2
  · exact lb_6
  · exact lb_8
  · exact lb_15
  · exact lb_19
  · exact lb_21
  · exact lb_3
  · exact lb_17
theorem sub_71 : ∀ b ∈ bds_71, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_71 : ∀ b ∈ bds_71, canon b.1 g_71 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_71_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x880910021c142c38502fa41c2cb7056e00d42178c2d475a80b20d64029cb4f9097212c0a445439487010e021c04188800cea595601a4214800298001 0xed400695007c1700c81400e9000693000f1401d2440708d00da3400f17803c52078d5806b4e06c9481a24a01a4e406921022134088450220d40881d012068048160220540c8140e117c03c5e0d916c07c5a0cd15c07c560b914c03c520a0d5806b4e09896c2225308492c05a4908090c05a4103257c0695b03255c0695301a4e40c92f01a48c1902203206805b5800e97005a5802695003a50016da00da6c0169a007a640169801616c01a5800886005d17c15457016d6805b4a01697c03a5e01696c05a5a01695c07a5601694c03a5201692c05a4a01691c0da460168f40d95f01a56c0d95701a54c0694b03651c0593100e1b00786400e17005858026150038500301101205401e11007034016d801126c01a980089600401b00586801e1900586000e1700785402c11003b4f00ed1c0394f00e52c0394700e50c0693b01a4dc07b4f01ed1c0694f01a52c0694701a50c0693b01a4dc05b4800ed4005a5001c5700695002214003c5e01f16807c5600f1480c35e02cd5805b4e01a5240693901a4d405a5001c5700695002214005a3801a4e008838024d3c0834b018d1c0534301a53c0694b01a51c0694301a4ec0693701a4cc1345f03d15c06a5f01a96c06a5701a94c06a4b01a91c0585f00e1780585d0381700585b0161680585701e158058550341500585300e1480584d01612c0584a01611c0a046016114040440160f40582f01a0b80582d0160740cc5f03315c0db5b036d4c0cb4b01297c04a5b01295c04a5301292c04a470128fc04a3301257c0495b01255c0495301252c049470124fc0a93e0124cc0493201a17c0685b01a15c0685301a12c0684a01a11c0c84601a0fc0683320117c734571c4d6c6c3531a4d2c6725f01a96c6625701a94c06a4b19091c0da3f01a8cc581320084a85505f13c1780685b1381684a057124158068531141480684b1101283a0470601180d83f0500f80683300c0c80201dfb8d3fd5347f3c92fad243e908ef9514fe1c52f72147d1450f3513bbac4dedb12fa3848e7904b88810e0303b27008c8201b00404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_71_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xde2d45d21c859f59c19449218858808427677607607227206286206206016006003b33812882802231a4089023001000 0x3b500d2a0fd1a01e3007c547c6c8e4d5035a803c6c0f8b03b141a9b63c3541dadd0d5aa0ab30ed62808cc1b1786dac8db510d492224c834953d06e0d0d4ec1983431068490d090360f834190681d190381a541ba3403c600f8a8e4d5191aa3756c0fac8b51901dae06b480f8b0c51401e3607c58608a0d4db1a1300c96c110c0c8d71892803d6c60ac8b11903dae06b445e4701a4e0441c06c5c076bc1ad641da906b51076a00ed3969a483b4258682ac57834acaa1520d2a21a54064a68c945520a478088640d05b400fad00f5802dac0ba5c0b4b02e9502d28272440b48012100e81003b50076801a500e01007d6807ac016d41292e03a58484a80e94119221b0300b6a036910d01805b58 12 4095 5 31 11 2047 19 524287
def cc_71_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0798032045fd1b6a559526734b46940b0c7218041087d14fa01e63b55e5d36b8096a1abc649b87674d6596d0261e2a881ed8303060008100040000 0x1a900e8221c034ba474748d82c26858450b05a160942c0e858150b69578d18351c85a310b2ba165542c9685925070bc0e14844251b0460b07a160e82c1b08835b80683ad782da906a390b462165142c968492a0924c1649464920b85e110a4160f42c1d058361106a460d0240e8cb4f1968e328e824a78494b0928e1250c249d849371109e1a12c4423868430d076220e8441b8c8360903e12078440ee345fbe8af6cd4ad1a50da5f0d4b63695c352986a4b1b48e1a8c444af8595b112ae1654c2ca5889470d25e224b42c958492a1124e124984492d9124110be2e178342d888570d0a62214834258884a1108e64118441e8581f0903a1a98044b0068680d0c01e151f02204a6c0d4c0225803c32390440dadc1b5b47636d74651d8bb591546dac8db510d4d21a984252a889320d2541a1a83434868681d0cc0e1883430838601d0ac1a1543c2a0684a7a08c360f834190681da88bc0f1741daf03b4e0d2b21a54424a28b822078b20ed781da705a590b4a21257434ac849550d2a22e08a8a3403c60078b84b160262a03c50092a80f17c1e2f03c5d076be0ed741dabd33550769e0ed341da3d2345074b60e94c1d2585a49074860e9045d1d8395b0d2b20e55c1ca9839510728e12514349dd01371725e1a48c5c1107c5f0f8ae1ed6c3da989b4b0d4be1a95c352986a4b0d48e1a8fc3519868570f0ac1a15434258684a0d08e26118341f8583e0d066160c834178682e0d05a1a0741c2e35044070d81a160342806a60112c01a1a034300385c780881b5b836b6cd46d828cb311765a2a8db691b6c2129b4352c86a51112641a4a874370686d070d83a178342d068590d0b01a1483428868500d094ec1186c1f068320d03a1b17c362f06c5d0f6be26d743dab87b550f69e26d343da387b450f4b6169643d2985a510f4961e90c4d1d8795f072ba1e53c34a5869490d2861a504349d899371b25e1a48c1e2f03b5e076ac0ed382d2485a41174721a524349c86935110440ed3c1da383b43074960e90c5d1d8ba330729e0e52c1ca38693b0d26e1a4cc349786923110440ed3c1da383a4f074960e90c2d1d85a370729e0e52c1ca38693b0d26e164bc2c9585923078be0f15c1dad83b53176960e97c1d2d83a570d4961a91c351f86a33112640e17c1c2f0385d0709a0e12c1c25038479008c0e11638220383f0b07c0e0f6301e03835070660e0c81c178682e0705a0e0746dad8db530d4be1a96c352b86a530d47e1a8cc44990692a0d0be0e178342d8685a0d0ae1e1583429838520d08a1a0fc2c1f068330b0641a0bc34170682d0d03afc1b03c32038481f6c0129b024b04206c0d8c01a98044b0068680d0c0f8171e02a0c81c 15 32767 6 63 11 2047 19 524287
def cc_71_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f0135265e34b429603251e46148428e0b1c023023b6b738cc87d9002fc95f02b71d34ea680498e747cd25939b1740281824b034506020a08140000a 0x24a962122090adf81543c25078462c05c44088240e84a6cf42c01a1a03c3207854540881e110240a07814f64d9e89803c34078640f0a8a41103c0a06d6c076b8125803c3203c590b4b21694424aae0022840d80e1701c227503c1d8dc3b1787db48fb61fe4dc129b7e93606a69094cbf0988353086a60194ba32957c8b108960be264324abc0377706dec0d81e1a83434868680f0cd041943c32740620d0c21a1801c2f5705da60b81e1683c2b4b0550f0a80e14a0022a80442a07c3c0c8640e8985c0d0b02e1503428270440b0783b1887e2d0fb5ae46ac3ad34251e86a390946a1a8c46c950386e0f0d41e1981c310d85a4c0ac361342c260583e1b07a160f05c1d068390d0702e0d86c1a8b8340b0641a0c42c180d81d094b81a94044a85e130e00b81a161202a0685046089740c075ad06a5adc494909181c96dc0301b0343b1a875ad6f3561d69a128f4351c84a350d4636c5006c950386e0f0d41e1981c310d85a440ac0e0f86c1e8383c1b0741a0e4341c0e8361b06bb40d01c190683107060360775836068680f0c81a1805c2e078540b0783f1a875b70fb6ad46cc3ad88652684a3d0d472128d43518da140192542e1b84c3509866170c4361342c260583e1b07a160f06c1d068390d0703e0d86c1a918340b0641a0c42c180c81d0d8b432d7465aa8cb4d1968a169242d2084959092a236088240d06d6e09ada331b4663284c5d198aa36d6425a886a6a094d212998253084a56094aa364c824950686a0f0cc0e188242b06855d00a81a12864230d83e0d0641207426b706d6d198da13194662e8cc55096d236d84253704a6d094bc12964352904a510d4a01a928252304a3e0d464364c824950486e0d0da3a1b01c2f0685a070a41a12864230d83e0d064120768836078640f0980e12094220684009add955a826b30ed62098bc12d646da886a6a094cc129246c990492aa00dc1a1a84c3306862090bc1a174942e0d83e0d064120742da80c924070d80e1701c280495c092b87c0d02db06226c0d4c1845b02cb00c924c00d81a1805c2e1e044 15 32767 6 63 11 2047 19 524287
def cc_71_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x94948c6183e27c5e7b837b4172e271c46a5e6848609f5f4557de4f624c8b45db3edc37dc311b2ad929c429812806229621841fc719d8129d0aa00a4101a30006 0x1969e0cb470252781292c0948e04a430251d8128dc0b29e0594b02ca381650c0b2760593a02c9b8324d80925e0492e02c968320e8198be0cc57065a501297c074bc04a5b03d2d01295c094ac04a5301d2901292c1949404a470252301257c092b69f15a024ab812558092a60494b064a501251c0928c049314f0980124bc0925c0492d06425012048b2021ff45ffa22bfc4d4be0695e625fef12df3095f624a7aa24bc8923e1c8c6ea2a56814a2c09158c17ea60bc0585ba902d52c15e8e0ac058539b02901612e540951d0476a8233140bd6a05c0582b4181528009d3a04c058230181103b1981d8ac0fb59075a88129b4094ca04a5d0352c8129540d4a20c92201c3701e1a80f0cc0386201c2f02a174070b80985a0242c812160130ac0a85504c2a00e148090a2038504301f0320c81903a04a6c03c3401e19009ad80ec6e0762f03eda41f6c20ca6e025368129b00d4d204a654d13101a984154c004a5d0252a832489320dc0a86d0543601e1a8090d20486803c3302a1940f0c80c86202430812180070bc0785a03c2b00e1490a07c0c8320640e826170090b00a8540242803b1881f8b40fb5a4b9ab03ad340947a06a390251a81a8c4212b40d92201c3701e1a80f0cc038620842d2281580b07c0a83d02c1e02e0e8090720483805c1b02a0d41506805832024188120c01b03a04a5c03528022560150b8048580542a012141120880ec6a075ad254d581d69a04a3d0351c8128d40d4621095a0749d0224e01b2440386e03c3501e198070c41085a4402b00e0f81507a0383c0741d0120e4090700e8360541a82a0d0070640483101c18036074112c00a86c0243401e190090c00fc6a075b703eda9266cc0eb62025268128f40d47204a3503518832488170dc0986a04c3302e188090820584002c1f02a0f40b0780c83a0241c8120e01f06c0a8350541a0160c809062048300640e842d6c216a604a5f0552d81295c154a604a3f0551982257c092b60895a044ab826558092a6089450449f8424f809266089320442f82216c110ae088530441f8220cc1105e0682e0441681209c1104a088230341102206c0d03403c5901daf00ed380b4b205a51024ae81a564092aa0695101ca6812514078be03c5e01e2e80ed7c076ae03b4f01da680ed1d2068a03a5b01d2980e92c0b49203a4301d2082e8ec072be0395d01cad80e55c092aa0394b034a482a4ec0926e0492f0549181f17c0f8ae07b5b03da9826d2c094be04a5b0252981292c0948e04a3f02519822528090ae078560242a81212c090940484704c230120fc0b07c048330241901209c0904c048250240e81317c098bc04c5d03daf826d740f6ae07b5503da781ed1c0f4b605a5903d298169440f49607a4304d1d81e54c072a20494f024a681251c0928a0794304c9d8124dc0925e0a92304c1d00f17c078ae03b5b01da982ed2c074b603a5701d2981292c0948e04a3f0251980e17c070bc0385d01c2580e1280708e0c84601c1f8160f8070660383201c138120980704a0381d085ad842d4c094be04a5b0252b81294c0947e04a330242f80e178090b60485a0242b81e158090a603852024228120fc0b07c048330241901209c0904c048250240e82e9700b4b00aa5402d2800ed00194b803a580552a00e94112488088280562f80f178158b607c5a0562b81f158158a603c52025a722896d104a60aa4b02d2482a90c0b4820495f054ad81255c152a6049350249782a48c074b805a5804d2a00e9400b6c010a6c02d3401e9900b4c00496c054b021917d0a8ae05a5f01d2f01696c0b4b405a5703d2b01694c074a405a4b02d2501691c2148c04a3d024af82a56c092ae0a953054a581251c0927a1084a0540903317c198ae05b4a0252f81296c094ae04a530252581291c094620894a0249101217c070bc0485b0242d01215c0f0ac0485301c2901212c0909404847064230120f40904e0482602412812075368be984574b1ada50d4d2469604a5f0552d81295c154a60aa4b025238128fc154669114a0109102a17d1e0bc0485b4702d02a15d1a0ac048534602901212d160940a8474382302a0fd0807c0483341819008074070b80ec660762b03ed641d6a20ca6d065328129740d4b204a550352898c4c8192540386e0743680e1b00f0d40786626032826190070c40385e0742e80e170130b4068590342c026159020aa0985401c2901a144070a01703e098190320740dad87b16003c3401e1900f0882b034 16 65535 6 63 11 2047 21 2097151
def cc_71_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc307081b33ecc0b00ec00a8229c19e260db7b21ec07b01e427511d407501c836d159095f1564659015444a2d1c33a34e803904c090c9000c 0x695003b4c06c5e06c5dc035dba355bf34dbe345bd15e0695d0394e069490394206941039400693ab713605a501215c08850bb45aba45606b4e0695a07956b914e0694d0693903b4003c5e07c5a07c5603c5206b4e0695ab71560594906939c345fc145706a5f06a5b06a5a06a57bc25606a5306a4b06a4a06a47b82460695f0395e0695b0695a069570795606953039520694b0694a06947b61460592f0592e0592d05a4c08928a806c078640682c038280a82405820b346cb206c05a4008920a30540682caf5680bd60ae05c05a4c089280683c058280582005b6005a600ba50089600486805860a705ca50540682c05a40089200683c058280582005b50089500485805850a20440682c05a50039500394008850a826803a6003a5c0aa5804a5403a50a71640a95804954059300881005c50059500a94005b5003a6c06a6804a640aa6007a580ba500496c0a960a515405930088500881005b4005b4806a58a32480495c0a950a214405930088480881005c6205c5a0bb6eb436ab13660bb62b035aad356ac26aab266aa25aa925605a4105a4005a3e05a3d089620895a0892208920a606e0586aa4066058620585aa10560a83e0583d0683c0a82e0482a05829048280582205821058200cb4a03a5e03a520ca4a04a4604956049550a94a0c9460492e0a92d0c84a 14 16383 6 63 11 2047 20 1048575
def cc_71_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa202880a106840a102801a0027c18e45dd76f21a4661217445c057005c014c953013c4442d100410cfc23a145a416003490c0404b0100001 0x1ba4a0da1546c120385169c08ac06b4e02da481ad080b68205b406f921016901bc2b4dc1566d89f01a4e5b2264069316b821022102368be03c5e8ca2d81f16a2a8ae07c568722980f14a0c6ac05b4e808afbf456df02aef0153778a7812535da29606949750a3812515c4286069416b09a816d80154a00896002c34016181a00b8cb05402412016d40112a00585802c283201100904805b60044b02c81b00b0d00486401c303381700f0a805b50044a80121518e088039406813201a9619e4a80396c670b200e5700d2b0b215401ca80171400b4a00394004428016d41984d806a606592a02e5b00d2d00496401cb002e5700f2a80885002da00169001108005a40044203249700d4a0c8244024aa31c5100b8c405c5a055b5350d98156b4d335602da0816d00174dc0aa6a6913302a988154b4d125602d1f0168f4112c40895a034990224c19a0dc0586a650330161880b0b4c605602c1d0160e40b0700a83602c190160c40b0600a82602c128120917e4c806a586212a00e5b00f2c80395c034ac026550072a00595802db001a9a1744c8be254610b601a5a00f2c80696001cae01e550110c003940 14 16383 6 63 11 2047 21 2097151
def cc_71_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc34b2904c69812c5fe3e172ae41c0b536a0c513d225422750e81b22ac504a0113220440808d309210009801 0x16d000fad003d600352c012951bc4890015c034ac3fc5500d2a0fe14402c9e022061f48a806b5402da23dc541ba288039347d1a03f11b0098d004c647da3000f1700f8a8e03647c9aa3d85400d290049446e09a3944d0098b0f745001ca43d0511e4268e534001e283d05500d28003b4002d203c85501108007d6801eb03d8990094b806a507a8ae00e561e62a803950788a201ad700b690ee158024aa36c511d0268ee25c035280125518e2880495c748a83b15a1d6ac006c5c519ae012531ce280e513474a28390551d0298e5340034a4390511b426806a587392a364911cc2d8e3164024ae0165100b2780881802da8016940110a0d8040 11 2047 4 15 11 2047 21 2097151
def cc_71_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xca995b9028848617c57c07c07826c66c06a16436406215c34a94a04a04814614604604412312011e11e01c104c021001 0x78d807c5805e28460db23e6a805a5002d1c022140110700bd6e94ab549959817ac52546602e2f016d880b6912425d0552cab4954154a32324502d188225881129008922900370161aa3c0cc0586202c248161218c05c0582a508130160880b4a0088508d23400f1800f8a91c3548a1aa4695b00fac90d46401dae016d200f8b11345001e3601f162248a11836c8b8b6458581ca2691435c898a84404d1ca48003c5c8822a430d5007ad91256485a3201ed700b68805a388889c43c4d0110710c13484028420940076bc05b5901da9016d44076a003b4e869a480ed0a166830a25202d28424575c02ab0314d7c8a2c1c148110a003b5c024ae00ed40078d807c6401e2e415162088a803c50819b2408d500b4b00494c034a00221600727004c58 12 4095 5 31 11 2047 21 2097151
def cc_71_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa002800a002704990e38b8621f885e8178056215804e213414d010ca41090404004ec5245c7c51f007c01c0c547101424709001830114001 0x9e22c00f1400b4800884001cae0164f01103003b4f01da380ed0c0729e0394b01ca380e50e7c27f3d13b9d89bce84cc0769e03b4701ca780e52c0728e039430349d81a4dc0769e03b4701ca780e52c0728e039430249d8124dc078be03c5701d2f80e96c074ae03a53a3125d0891c070be0385e01c2e80e134070960384a01c23cfc1180708b3904401c1e80e0bc0d05c0382d9c01600e0ac07054038270241300e0966e0480382301c1100e0740b6b00895801c3601e190070b8058589a82a00e1400b498089280341e0120d00d0580582899812016080090893146c971284c01b0090d00486402c3000e1700f0a80682c0241200e0b25a0492d254971b200e0b00b0512c02401c104d097e644b72f2579592981617c070bc0585b02c2d01615c0f0ac0585301c290161140b07a0582f034170160ac09054058270241301608c0b0440581d02da4022522440d80786401c244a09b0154c12706c02e30016d80112c00586802c304841723e0a805b48044a4016121920580482402e28016d40112a00585802c283200b14404803b5002d28022142448d003c6003e2a484d92386a805b50 14 16383 6 63 11 2047 21 2097151
def cc_71_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x92832502480c54f8a031402164c20383830605f65b81b61babf11742ad065610a7153c49ea433285a308ca09610f0e1e0036186c008160f04142800a 0x725806950af22f00f176ba6bb5735501da6d70d14072bc0395d01ca701a524072840394101ca05684eaaa26c03940ad13201a960094a80396cac8b200e5700d2b00c95401ca85151700b4a00885001dae00ed00078d95746401e2e559160098a803c5002d205545900d2b0049540442000f17c078bc03c5d01daf80ed74076af6035501da780ed340768f5f34501caf80e574072b603957ad8aa80e54c0729e0394d01ca581a5240728e0494501ca180e506b02775413703e2f81f15c0b6a405b4a03d2f81e96c0f4ae07a5304d2582691c0f2a40894a02c2b81e1580b0aa0584b02c2501611c1308c0583d02c1781a0b80b0560482a02c138120980b0460582202c0e816d40112a00385c8c022016d40112a00386c02c2c0161400b6c00896002c34016180070b91f04402dac022560070b80585805c2a012141980580482402dac022560070d80585802c280175800b6c00aa50044b00161a00b0c00385c658162940900badc05d6da8a36c99196a08bb4f45502da9016d400b6954e26d05534ac4994154c34d25da612a8168c4112a408950044a5022488170dc0586d01c3602e1780b0b40585902c2c0161480b0a20585002c254781199405c0582a520130160880f69e07b4702d2781e9380b49a03a3b02d1d0168dc1346c0794f03ca581e51c0f2860993b04c9b80e4bc0b2560592701c918260e80f8bc0bc5d04dae81ed541369a09b4504d1d01a5640d2a20794603ca28260e80f69e07b4704d1d01e53c0f2960794703ca18264ec1326e0784f03c27022134070760883a0441b8260d81103e0381b0440b80e04c0b8be05c5e02e2e81ed7c136ba07b5703daa81ed3c1369a07b4703da281e90a9448009a3a03caf8125740f2b60695903cab8125540f2a60695103ca7d245340f2960794703ca281e50c132760993703c2152010013075410540341e0120d00d058038280641200e082780a945044024125115a007ac005b50044a850c170070b00485401c285001100d0580482401ca64f1160078a003b4002d20022100078bc03b5e01dab00ed380929a06949024a281a5068227340135 15 32767 6 63 11 2047 21 2097151
def cc_71_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8190f245e20bc407688ed01d613a036c20b29940928004d0c9a0128324824492880510021c1408c6f489f0124622883d206a40464088011001240009 0x5fc4eaf226c0584d02c228160b40b04a0581d02c0a80e978074a405a4ac012302252aee28c0693e034990164b40b2540592604492df84900b0ba0585502c1e8160d41746803c5001da0026152f609803b400349001a902f22897813401daf00ed38074a57c24a034a481a506f426b771210442e81e1680f0ac0885504c2a0221341108a0883501e2f82f15c076a58634a01d2f82e96c174ae03a53c2925e0491efa4620394b044a502251eec28c0893d044978364b8072560892701c91822488070be0885d02c2d81e168110ae078560442ad201500b09608847044178160ac1104e0582302c0d81e0681547205a3101caf00e5480b27a0593a02c9b0224d4252680d92e044910161740b0b40785602c2a8261500b08a0583a02dac022560252a80986402c2c5cc1500b49808928094920320d00b0517102403c2a012092de8d805b60b692804a5b0112c0048680243201e150090496c024b612a5b4d900b4800392c01c900160a2d60480ea5e02d2902e578112a40693e034990164b40b254059260449284a4900b08a0583d0241d0120d80b06a0c834024155d0d4ae44bf7025bb712bda894ed24620895f05caf02256c112ae08953044a90224f41125e0d92e0449582249c11246089220442f81616c110b40885704c2b01614c1108a0882f02c158220a81104e0c82602c11816d80112c00586802c3001e1524208805b60044b001e1923808805b60055280225800b0d00586003c2a3400b14e04805b60044b02c81b0090d00486402c3033c0b00904805d6e02eb682f1b6ce8ca0bc5db322a80ed880b6c005b4a05d36d94994174ba0aa59b212a82a9440b46203962044b0022528112440586a02c348161a0170cc0386202c3080e180170ac0585503c2a01612a4008ccd02e02c152980980b0456245e01e2e80ed780769d6115dab8aa80e5340928a03c5901daf00ed38092ba06959024aa81a5440729b5c145 15 32767 6 63 11 2047 21 2097151
def cc_71_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc002e08b706c85b00abc1af02b42ad02b01a3268c09e15d2a6f15b816e01b0262298805e117414d409e615484050f043c00d080ca000c000 0x5e286781b0090c95505c03c2a65413009088dc0346c022670d40090b0048546b8220120900b8b806b4c0242a01f1633046803b4001e2f01f1680f8ac03c52cb92965856b2a2ac05949c102964c1b0130c8ae05c0342201a0b017adda856ad32b302f588158bda2362d09a9016d433e4d59d2660552482a8c7022c59b152044a803648aa80dc0986a04c3350818b340bd9905dca02e0121680b0b2048580242b2b4154090a99205202c288161424608ad60440341734c0b5700580482a024132a4094090480682201d3600e970074a0089500641a012170094b98b134c79b601ad831c4d805a600752e628910112c18d06c02c300320d0076a006a50c582e0320901526803c5e01e29628d580b69c06a39c00a96245280d2440584d02c228160d40b05a0482a02413016094190499045fc622b82ad7c0d6b60ab57035a981ad2c1568e05a5f0752f01696c0b4ae05a5302d2901692c0b49405a47c41235f454ad22940693202c9501617c0b0b60585702c2981612c0b08e0583f02c1e8160ec09074058370241b0160d53c0680582b0241500ed78076a40aa3902d188164f40b274059360449a8464d01b25c0892202c2e8161680f0ac0585504c2a0161140b03405a400349e01a4b0072400986403c2601f162f60698456801eb0016d43062b803950bd0a20364b0130c98205c02c2800f142f228978134 14 16383 6 63 11 2047 21 2097151
def cc_71_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe22f41bb0ae81ba02e80ba02e80ba02c88b202c419c55c6b6c15b00651d9405b2968132a0c412434900192c60118005040a281450500005 0xb6a1c1264044a86fc1700b0b0f305402c283c411007059bd36401c166e495374485b923adc0a76dc50b68274f4136db0215b00eb684a803b52dd9a502a974154b40ba560552aed49500d4620395e02cad016558072a5b314a798a301a4b809254049260349100e14ad60940682201e3172d168156da0ab6a05db302ad97846c806b4105d3702a9b4154b5be25601d208169001547c0aa3d01cb15a85680d264039220449000e1b80f0d40786601c314ac169e00ac0683e0241d0120d80d0640382e0541680e0b0150540582902c1402a09b7804bb202401c110160840704006b480352400e9001124009864055286bc1b0090c95a05c03c2a01a0b01904805b60044b06b41b00b0d00786402c305641700f0a80682c0641201a0b3608c40ab6ad71b302ad540d6820ba6e055356b0998154c40aa55035208169030a2c40693203491022482b00dc0986a04c335181880d07c0a83d0341e0120e80906caa0350641a01a0c80d05c0a82d0341602a0a80b05205828054136ac094190480682202c10816080096b1a536002da46105801129007868a20303841500f09805848d4822016101760580482402db00225834e0d80486802432016182ae0b807854700222e80b0090480784c01da800ed00130a99803cd2ab400f583486b803b50d19a202a8e0112a009864cb82e016143382a0048580242a37c110090499605c0242a3781100d059a0024 14 16383 6 63 11 2047 21 2097151
def cc_71_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8c2acda41e8c19b22546930a289880a0867c19ec17b01ec07b01b4e6c059472edca06260894125008c221087c21f0070304600430100001 0x7631795168176dc0ab6d055b282ad88156b59f356035a0f90998154ca0aa5af192b02a9340b4980aa3e0551e82e58ae02b406932054950224a0070dc0786a03c3300e18a640b4fd0560341f02a0f40d0780483a0241b2b00d53e068068320341702a0b40d0580a82a02c148160a01504de2025ef81201a0880b0420582002da8760d20112a16f148ae83601e191f80b80585804c2a01614262090c002c0241202a943a20d80486401c2e0261517e05804824034a802a983b60d807864e802e012151f2088be02c02412728943ac2c0048680243201e1500904807854024127611b0236d805b60e4928022580090d00486403c2a0120900f0a804824eb1b0718940090d00486403c2a0120900bad806c5c01e2800e5700d2a1c51400243201b174078b206c5501e28bf0d77a46abd134de81a280e5740b2b20395502ca8ebc4eb3c26dc4140e19282c81b0070b806854e702201a0b0070480ad6e056b6f751b74c8cbdc45ded22af64d880b6c00eb52eb9a502e9b8174da0ba5e0552c82e948154a3c2250d712567491815463d5162044b002e54adc2940d922ea03774c1b79e0d80486a02c348121a0090ccb1065024327341880b0c20586001c2f594176b60b80785a03c2b5301540f0a803852978253e01180d05cd402d5e0160120a80904cab0250241201a08b926c803a4801d200224800b051bb0240242a6e809372049b804ce40220121536c049b814c01ca071011007059b7024e51a9724d2b8e4bc0aa5d0552570491807463c6152b68a500e48b8a0bc0485a0242b70c14a5c094f604601c1702a0b4070580a82a054136f40976a04803822e00263d0111e4069c0154 14 16383 6 63 11 2047 21 2097151
def cc_71_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x950b2906386c6c18b0b140a260c28985010515b7536816520a49909021003f8a7624e031bc137806f00de0175216e0271838584c9090212002400012 0x7ec5800b0d00786403c2a428110092b805b68c79180225a0c42400486c02c347f4190090c16105c03c2a4241100905011020840227ecd800f0d00786403c2a41c1100bad803b5c03c3200f164092ba06959024aa81a547de29bdb145c689098404a4e0d80385c01c227d80b0190480bc6e05e2f7f8d880b6c00eb52fe13682a9a74c4ca0aa61f712ef6895718463fa162044b002e548be245f906efc036fdc1b00f0d40586902c3401e19a4c0ca07864fa8310161840b0c00385eb382ed801700f0b407856a782a81e150070a525045830223040b8190540c8260781103a4d0076bc03b4e0352481a9074646a03952f98a51784880b0ba0585a03c2b016154130a80584d02c228160d4078be0ec5701da5816d280b68ff234601d2f83a96c1d4ae03a53d8125e8891c0747e05a3b0551c8168dc0746605a3101ca95d05280b2745b12201c2f8161740b0b60585a02c2b81e1580b0ab4a05402c2581611c0b0760583a02c178160ac0b04e0582302daf83ad780b6b605b5702da9816d4bd84bfe525beb92bf2c94c0b47e05a3b0551c8168dc0b46605a31c30a90164e8b42440585f02c2d8161680b0ae0985602c298161140b05e0582b02c1501609c1904c05823f783601e190070b9ea05481822016da0112d00c86c02c344101900b0c00385c04c2a4081100b6b011b54044ac0261900b0b1e805401c2e00f1780b8b405c5601e2902ed77d46abe934d821a280e94bd04740b95a05cab0125340b2920494502ca080e14ae60740ad6e056b682f1b7dc8ca0bc5df6a2a80ed88176b405b58f61a502e9a8154d20ba660553082e95bc84aa0aa3101cb102e568112b17214a06c9100e1b8170da0386c03c3501e19a9a0cb4906401c3100e178170ba0385c05c2d0161640b0b00b856f582af9c150070a40585101c284d012a0208c0682e024150120980d04405a4c08d220224a01906805828f0812016d80154a008960590360121a0090c80586001c2e01e1500d0580482402dac022560130b8058587f82a016141fc0880682c0641201a0b3c26940aa5d0552a82a92b4048c06a3101caf012568092ac03952f00a53fc5180725c0492a0249300e48ae209406822 15 32767 6 63 11 2047 21 2097151
def cc_71_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf94be72f7f46bd0c4cd6b7a98fcaa288b2f865e62bcc0760ed55d74dad45580ab001523aa40518c8e54eac9c053800691ca4b8cdf198029285008028 0x9b6e02adb409b65026d8809a660269940fa4e0269080aa3e0268f40796a5c05080a93a0264a80892800e1b80786a01e198038628381393204201a0f80483a0120d80683201a0b80982d01a0b00982a0220a4088280260981282504a090068220220840682001e5680994a5bc4c80492a01e1680785601212a0d03e4c40c80482a01209809d6e0275b409c6e8751b009b6903ed8409a6e0329b409a5e02696409a5202a9461b2500125a80896801e5696e1320124a80986e04a1b41286c0121a8088690121a00486602619404864026188088610221800385e01e1680785600e14a0c03e4bc0c80682e0120a80482601a08809c5e0269780aa5d0125696d13202a4a80985e0121680485602614a0b03e4b80c80382e02a0a80a82600e0880ab6d026da809b6602ad961b3640329b80aa6d03e9380aa420268f809a3d0265a96a14202a4e80a92a0224a00386e01e1a80786600e18a0a04e4ac1080683e0120e80483601a0c80382e02a0b40382c02a0a8088290220a00a82604a0941282400e0880882100e0800eb6e026da809b66032d880ab4d02a9041096a0124c8089300124a80b86e0421aa1406602e1880483e0320f40483c0320e8088390220e00c8360420d40d8340120c8088310120c00682e0120a80482601a0880ab4d03a9b809a6a0269980aa6202a9341096a5a45000a93a02a4a80892802e1b81086a8481980b86201a0f80483a0120d8068320160b80a82d0160b00a82a0220a40882802a0981082504a090058220220840582001ed6c09b5302697c07a5b01e95c09a530428fc10a3302257c0395e022574079570225540895300e5480893f0224cc0892f0224ac0892702248c088450220fc1083e01e0cc088320220bc0782b0220a8088270320980782302207c0381d00f17c03c5e00f17403a5b00e94c03a4b01692403a4300e9040395f00e56c0395700e54c0394f00e5340394b01a524039470125140394300e5040b92f02e48c0385a02e08807b5b01ed4c07a5f01e96c07a5701e94c10a3f0428cc0785701e1580785501e1140783f0160f8078330160c80782f01a0b80782b0120a8078270120980782301a0880781d016d800da6c0129a007a640129821316c0165a0079640165800e95c01e5500881801f17c07c5e01f17407a5b01696407a5301694407a4b01e90c0795f0125740795b01a564079570125540795301a5440794f01e52c0794701e50e1412f84848c03b5b00ed4c03a5f00e96c03a5700e94c0ba3f02e8cc0395a0224c80385f00e1780385d00e1140383f0160f80383300e0c80382f01a0b80382b00e0a8038270120980382300e0880381d00e97005a5804295003a500221600593c01a4e0109340164c0088188351b005b600429b004a6801299005a6082c5420b2640165300593c00e4e01093400e4c005a5f00e97805a5b01696805a5701e95805a5300e94805a3d83c57e0e15b83055e0a1530164bc0492d0164ac0692901649c0492501648c05921036d6c0db5301a97c06a5b01a95c06a5301a8fc06a3301a57c0395e01a56c0695a01a55c0795601a54c0395201a4fc0593e01a4cc0593201a4bc0692e01a4b40d83201a0a805a400128f00ba380128d005a3000e8f2062380128d003a3002a4e0049340220e20735b814d4c04a5f00e97804a5b01e96804a5701295804a5300e94804a3f0128f804a330168c80495f01256c0495701254c0493f0124cc0492f0124b80492d884d6e2035387c97e1e25b87095e1a2538648fe1823385c569681322444a81285f8581780885b85416812857844158088538401481083f8240f8088334a80c81282f8200b80882b22c0a8128278100980882311008805b500225400386c0261920205c01216004854016140c402c0120900385c02f1980bc5600ed8803b52016d400ba6d7709940ba5d02a9660125502a9459023100e588039520225406312200e1b80b86d00e1b00786a01e199500650261900386200e1780b85d00e1700985a0161640585802615a00055026150038520161440385030c0b80c82a03209813022 15 32767 6 63 11 2047 22 4194303
def cc_71_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb8b7702de455d8a88d4c169805282a483441650e4a00908f210232443ca78bcef09de03ac47406e219c4038416e0ac07146ea0a1314044784af8025 0x165300593c01a4e00b9340164c23d56800f58005b5802e97004a5801295005a5002214003c5f02f15c03b52016d2805a4b01692805a4702e91803a3d00e57c0b95b02e55c039538f852e3c1470164f40592f0124b40592b01a4a4059270124940592301648403d600225400385800e1423704401209007d6800f580089500121523604400f14003b4000f1423825c01a942372440125523614400edb803b6202ad6a3a35600e9980aa5a8e49580ba4e02a90803a3e00e8f40396a0225080385a8d41580b84e00e1080383a00e0e40383802a0d80383200e0c40383002a098038250120900381d8cc9b006a6004a5b0069680125900696001255003c5e00f14806b4e01255a3114e01a5340693903608803c5e01316804c5600f14806b4e01692405a4100e5240693903608803c5f8c915c0bb5b00ed4c0db4b00e97c03a5e01a95c03a5300e94806a4b01a92806a478c091806a3f01a8cc069570125580694b01a528069478bc5180693f0164f8069330164c80392f00e4b80392d0360ca2805401a0b007d6803ed40079508b01700683c00e0a00382000f5800895000e1600385089c1100682c00ed0006a588a09200495c02a5422714400edaa2d35a8acd580bb4e02ed0803a6e00e98a2a25a8a495803a3e00e8f40396a0225080385a8981580b84e00e1080a83e00e0f40683c02a0b80382a00e0a40382800e0880382100e0800381d00f17c0cc5702ed6c03b53032d2c04a5b01a96804a4b03292804a4701291804a3f0128f804a330168c80395f00e5780495b00e54c0395201252c0c94a01251c049460124fc0493300e4bc0392e00e4b403c5f00f15c03b5b00ed4c09b4b00e97c03a5b00e95c03a5302692c09a4702e8fc0ba3301e52c0794701e4fc0b93e01e4cc0793201e4bc0792b01e49c0792300e12c0384a00e11c0984600e0fc0383300e0bc0382b00e09c0382300f17e7745702ed6c03b539d0d2c03a5f9c896e7125700e94e6f24b98891e6023f96c8ce2315a5d44c80384b84012a580478fc1180b83f8ec0f8038334d80ca3402f8b80b80382b2300aa250278900980382311408a2301d02718809b4d0268f40aa390328d409a3101e5a8059320224c01092a00e1b80786a01e198038620160f80983d0160f00983a0220e4088380260d81083502e0d0058320220c4058300360b81082a81c0980d8220271a809b4d0328f40aa390328d40aa310265a97414003a4e8089380424a80386e01e1a80786600e1880383e03a0f40383c03a0e8088390220e00e8360420d41283400e0c80883100e0c00d82e0420aa050260360880ad6e02b5b40fb59032d4409a6a02a9a409a6602a98409a560269540996a032568089585c84c80492a00e1b80786a01e1980386200e1780c85d00e1700c85a022164088580321581285504a150038520221440385083c0f93403201a0b80482a01209806822 15 32767 6 63 11 2047 22 4194303
def cc_71_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xac4d58690f0fd841be219eac83630af15742b24571281d400a004e127011908a145022811408a03299884a505202619110652019 0x7d6800f580089506004c25f05c00e1624205400e142410445fc0c00aa3d01656a5d14a9085180392a02e1697e03002ad3403a6e01e9a807a6600e9880aa5a9789580aa4d02e5a97d14002e16a4005601a0f80483a0120d8068320160b80a82d0160b00a82a00e0a40382802a0980b8259700900582200e0840382002e074038488e00b00482400f58003c500225400385800e1423702c89c0900981c00f1b803c5e02ed640bb519689740aa598ac9540aa519649140396a0224c80384900e1200b83e00e0ca3502e00e0aa2602600e0880381d02607005b5002e9117c030016d6006b5c00ed22541580125524914493c4d25425c01a940049548d85100494c94050009d6801b1722835c9489400494c938500088509409024f14c01a9624e2549209100396c012570039449344f00881800ed7003c5e92d16403c5292914403c5001ad3803b4901ad0803b4100ed000995a02655a4913e01a4e64813201a4c40985a91c1097a02200ed0005b5803697004a5803695004a509149100495c01a54004a4001e1017902000f14003b4001a4c178020016d4004a5c01a9424315c01656242154016542411445dc0c003b5e00ed3809a5b00e94e5724b016926562430169040395f02656c0995700e54e5514f0125365314b01a526511470125164c14301a506461359104be4012302616976022 13 8191 5 31 11 2047 22 4194303
def cc_71_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd10f8a62fe5d91ba439288244343168601051dccfb6cb6036a0813e09f233b0c7600da499c632846404ba396c22c845414a80140412d61f1800f8000 0x7d6802f58005b5004297004a5801295005a5002717c07c57016d6805a4b01692805a4704291805a3d02e57c0795b01e55c0b9539fc52e7e1470164bc0492d0164ac0692901649c0492501648c0592102e1481084a00f17807c5a01f15803c5201ad3805a490169040695a01e5580694901a4e409c5f01f15c07b5b036d4c0db4b01a97c06a5b01a96806a5701e95806a4b01a91c06a3f01a8cc0695f00e5780694b01a528069479f05180693f0164f8069330164c80692f01a4b80692d02717c07c5701ed6c0eb53032d2c04a5300e94804a4b03292804a4701291804a3f0128f804a330168c80495b01e568049570125580495301252c049470124fc049330124bc0492e0124b40c84a02717c07c5701ed6c0eb53a30d2c0ea5f01e96c07a5703a94e8b24ba2091e8623fa108ce2315285c5280784b85412809847a001180e83f9f40f8078335480c80e82f9ec0b80782b2380a80e8279e80980782313808a2301d0121b00386804a190038608cc0b00482400f1b803c5e01eda40bb619e09b407a6901e9940aa6100e97407a5500e5680b93201e1b80386d04a1b00b83e00e0ca3202e00e0a80c82600e0880381d0161327603c00e0e00483400e0c00d82c01209009c6a00edb807b6a01ed9803b6203e9340fa3d02a8e67523502a8c40996a6185000b84d0161300583e02e0f40583c02e0e80383900e0e00f83602e0d4118340160c80383100e0c00d82e02e0a80c82602e0880981d00e97803a5202692809a46026528099460164f80593200e4a80385a02e0c803b6e00edb407b6500ed8809b5a026d5803a6601e99407a5a0269580ba4e01e90803a3e00e8f40396a02e5080385a0261580b84e00e1080383a0120d80383201e098038259cc0900381d01f5b803d6d0271b407c6500f17407c5501eda40bb6101ed6403b5100e9b803a6d00e97807a5900e94803a5100e94009a4a0269180395a02e4c80786e00e1b40a86c00e1280984602e0f80383201a0b80382a00e0880381d01a0b009b6a026d980ab5500e9b807a6a01e99803a6202a9540fa4e02a9080996a61450a3e04e5181080683e02a0f40683c0120e8048368a80d40c83401a0c80682e02a0b40682c02a0a80382900e0a00a8269c00940c82401a0880382100e0800981d00f1b26a1600121a00486492c1500482401e5098413201e11a6d0458f40f9440320120a80482601e07407c6c9a4580038680121924a05401209004924012050048149a95a2695600125600495491c5100492401205003c5c01ad300795001215004c5601692405a4100e525830228b0170068449900f00682c00f5b807d6a9b95a66c56801f59803d629ad58403d6002b1780fb5903ed4409a6a0269980aa490265aa681520225418113299c17a6605d9941700485a00e1640385801215a2b0550121526305200e14403850964116460448f00f94203201a0ba3a02d8c00b00482a01209a29025012090068220260740c85c00e1600d85400e142450440160f00fc5a00edb807b6a01ed9803b6203ed6a6135602ad340aa4102e5a80b85a9101580b84d0161300483e02e0f40483c02e0e80383900e0e00d83602e0d40d8340120c80383100e0c00682e0120a80482601a0880b81d 15 32767 6 63 11 2047 22 4194303
def cc_71_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xba016c22d805b00b6016b06d605613aa87540676cc6a18a8b15021a43d586ac0d01564f251e48869004dd11a84263c44204af884410021a1808b0004 0xf5b29f564a6d19007b5c016d1005a3801a4e29e03801b17003b5e016d6403b52016d4403b5000ed3a9c34900ed0a9b341a6894a9915e01a5669815201a544069500325340c9450324b58a0210225418913002a11008958a9d17c03c5ea9516c07c5aa8915c07c56a7514c03c52a5cd5805b4e03257c0695b03255c0695301a4e40c92da1416e5e053a5812c08849a5410c088416200840a81b01a04c0cc5f03315c04b5f012d6c04b57012d4c04b4b012d1c04a5f01296c04a5701294c04a4b01291c0595f01656c0595701654c0594b016528059470325180a85b02a14c0a84b0120ec0a8390120cc048310120ac0482301606c058130225600385c0221600985400e14005b60a449b006a600225a00a86c01e1a0078640221829245fa4115c0aa5f01a96c0aa5701a94c06a4b02a91c0895a0225280692202217c0385e02216c0785a02215c0785602214c0385202212c0884a02211c0a846016076d945fb3115eca25f01a96ec925701a94c06a4bb1c91e9323db1057ebe15e01656ebd15aae455eb815601654eb415201652eb314aaa451e94146a4c4f68405b96c14e1804b61c0c40a82b01a08c0a81ba3c0640581300c0440893003a0f0048380120d00783001f1a803b6e01eda807b6600ed880fa4d03e8f40aa39a348d40aa31026588078410161000583e0260f40583c0260e80783901e0e00f8360260d40e8340160c8078310160c00d82e0260a80c8260260880981d01eda807b6602ad5403a6e01e9a807a6600e9880aa5503e9380aa4202658a7f04e0261080683e0120e80483601a0c80682e0260b40682c0260a80782901e0a00a8260260940c82401a0880782101a0800981d01f1b00486801219007c5c00f5b807d6a0275a407d6801f59803d62a295840ed6002b1780fb5903ed4407a6a01e9980aa4902658a8905e0261740e85c0121680785901216004856026154048540261480785101e1427e03e0260c80682e0120a80482601a0880981d032170078580361500785003f16803b6e01eda807b6600ed880fb5aa1cd580ab4d02a9040b9620425681085aa0c1580483e03a0f40483c0360e80783901e0e00d83603a0d40d8340120c8078310120c00682e0120a80482601a0880b81d01f5a003d600225600e85c01e1600e85401e1428204402ad3403a6e01e9a807a6600e9880aa5aa149580aa4d02e5881095a02a4a80892804216a8105601a0f80483a0120d8068320160b80a82d0160b00a82a01e0a40782802a0980e82503a0900582201e0840582002e07409a5c0129600da5401294005b400265700595803a55005950a085100881801ed5807b4e01e96c09a5302692c05a4902690c05a4102657c0795b01e55c0995302653c0494d02652c0694902651c0494502650c06941a0c4be811230164f0069380324d005930 15 32767 6 63 11 2047 22 4194303
def cc_71_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x86bcf26de013b43738ccb715cea8cb49a0843cc5111db220644008020e081c0036086228c01158a16542a0844408020b141600242010e02000400002 0x3c5f00f17803c5d00ed7c03b5d00ed5ec235500ed3c03b4d00ed1ec134500e56c0695900e55c0395300e544039470125140693bafc4dc0385b00e14c0384b0221240384300e1040e83b03a0840a81b01a04c07c5f01f15c06a5f01a95c06a5301a92c06a4701655c079560165540594b016528059470265180593d0164bc0692e0164b40785b01e14c0984b01a0ac0682301606c0881901604c0581100e572a414400e5b00595801654005b6001a980059680165800395caac51005d6e0175b6bc46dac1196bb45dae915404a6d01a96406a510168f40b96e0165b40396c02e5780595a01656405958016548059510165400594aaa85180593d02a1a40a8610160c40a81901604405c5f01717805c5d01ed7c09b5d01ed5c07b5501ed3c09b4d01ed1c07b4501e57c0395d01e53c0694b01a5240694301a5040693b0264dc0785b01e164078530221440784b01e10c0983b02a06c0681300f17803b5e00ed5803b4e01a5240693901a4d4088490221040a83901608403b4f00ed1c03b4300e53c0394b00e51c0693b01a4dc0693300e12c0384302a0ec0a8330160840681b01a04c03b4f00ed1c0394f00e52c0394701a4ec0693700e13c0384b00e10c0883b0220dc0681f01a06c0681300f17c03c5700e97c03a5b00e95c06a4b01a91c0395f00e5780395d00e5340394b00e52803947adc51803945ad85100393d00e4bc0692e00e4b40385b00e14c0a84b0160c40682b01a08c0381b00e06808819ad40600381600e04c0381101a97c06a5b01a95c06a530168f40595f00e5780595b0165680595701e5580595300e548059450164f40592f01a4b80592d02a16c0a8530160c40682b01a08c0581b02206405813016046ae16c01e59003948012d8004a6cac45b01086001718005b6001a98005968016582ad15caac5500c93c00ed4006950ab91a003c6001f152ad364aa0d5005b5000f1b007c5802f142a436caacd500bd6eac95aab056602f58aaf46601717806a490168f6ac16e0165aaaa166016588059490165200593d0324f00a85902a1440583102a0640581101a542a646800f18007c54aa0d52a1354a995b007d64a7119003b5c016d2007c58a8114003c6c01f1629f450a90db005a600325b2a3060a84d72a0050 15 32767 6 63 11 2047 22 4194303
def cc_71_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xae09551e7ac47608e02f98de43bc02750cea01c24b8016d0cd809ac134456880cd11455a5cb3e365c80ac310161d0c351432e0640089007280e00007 0xe17008858026150038500129b00aa600225800f86c01e1a007864022182de45fb7515c0fb4a01297c0aa5b01295c0aa5302a92c04a4702a8c40492a02217c0385e02216c0785a02215c0785602214c0385202212c0884a02211c0f846012076ea45fb9d15ee634a03697ee425e01296ee325a03695ee225601294ee125201292ee024a03291edf246a4c8f40495f03656c0495703654c0c94b01251e93131a1816e6005386412c0d82bb700a40482320c0840481b03604c0395c02f1980bc5602e9b40ca6501297406a5901295406a510328f40396e02e5b40396c01e5a807966aec5940996400e5880395e02e5740395c0265680595901656009956b685540995400e5480595100e5400c93d0421640b8516400c69201904c046d726cb4c9800596801e59007954a685100793401e5100492401b5b2d726001e5a00796401e5129913401294804956b545540794a01e5180492d63c0869101904404407934b4cd8004a6c01a5a00796401e552981440175b003b5c012d800796400f1640495502216408851638086b116c00e57003944b380600bc6e02f17ad8362016d82d626e0129b6d426c01a9a404a65b4898806a6101a9800ca5d0329540ca3db445bad016db3c5b00796a0165a40596801e59ab016501e592cd1620165840596000e57ac615db085700795a01e55aba15501e55003952abc516971440324f4108690421858c031a400640f0110171680bb5d032d540cb4d032d14049590125440492d0221240884102a08406d6e0135b40bc6d03319404c5d03315406a6a0129a404a6601298404a5601295404a3d01a5a80796600e5880495601a556cb15401a5280c9460124f40a8590121440a83102a064068110135b806d6d0331b404c650331740cc550129b804a6d01297804a5901a94804a5101a94006a4a01291804a3d0125b80696d02e5b00395e01a5680395201a5280c9460124f40486902a1840a8310120a40682102a06406811b005b00796401e53003948046510059400135bac856a0135980bd6201317806a6a01299804a490128f6bf16e01a5a80996601a5880495e01a5741195c0124f40485902a1440a83102a06406811016d8006a600165a00596001e552ad144016d8004a6c01a98007964aa051005d6e0175b40bc6db191940bc5db1515406a6901a98404a550168f40596a0165a40596802e598039620165840396002e5580595501e5500594aab05180593d02a1640a8510160c40a819016046c345e00f17403b5e00ed380695901a5440494503a08403c5900ed7803b4e01257406959012554069510221640885103a086c046800f18003c5c04716004c5400f14004954 15 32767 6 63 11 2047 22 4194303
def cc_71_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xf93ff107e207ac6e933c63354e641ab8bf6c16cc358c3b1816206c405784ae83475a5ec43a1783cef05d81b2a254449d2d04d999c25382f6c2cc8016 0x3d6e01359803d6201317804b59036d4404a6e0129b404a6601299404a6401a98804a4901a92004a3e01a8c8049660125940495e01a576ff15c0364f8069320124b80692d0121640a8510120a40682102a06406811bf057004c5601293804949bf050404849bc810404c5f00f17804c5702714c03c5201ad3807a5b02694c04a4bbf490c049570125580495502653efb14e0265340992f01a48c0785b02614c0484bbc410d9f02302606c0681300e93c04a4e00e9340494b01250c0392b00e48c0484b01210c0382b00e08c0b81301317c04c5e02717404b5f00ed7804b4f00ed3804b4b012d2404b4300ed0804b41be4d0004a5e0128f80495b01254c0794b02650c0493b0124cc0485b01214c0784b02610c0483b0120cd9d01300f5b807d6a01359804c5e012d640db510129b406a6a01299804a6501299004a490125b80496d0125780695d0265700d93e01a4c80492e01a4b40992c0121640a85102a0640681101317c04c5b01315c04c53036d6c0db53012d2c04b4301297c04a5b01a96804a5701295804a530128fc04a3301a57c0695b01a55c0695301a4fc0693302a16c0a85301212c0484302a0cc0482b01208c0681b01a04e6a160022522f006c01e19003848012992691600225200386c0261900784867050008938016132f225cbc11a003c6001315004954016d4004d6ebd55a804d66bd158804c5e012d66f3351bc49a804a66012926681620125680495866c4c80492abbc1b80986a02619a63062bb80f99203201207410b5b042d4c04a5f02a96c04a5702a94c04a3f02a8cc089520224c80492a02217c0385e02216c0785a02215c0785602214c038520220fc0583e0220cc0583201207404c5fcd117b3145bcc116804c57cb515b2a453ca514af634ec9496f0e25301292ee0249c0490f0024101257efe15bbe856804957be055af7153bd84e40492fb1c48e8805b98814c0484b22c126ed043bb01059102301206c6401302f1980bc5600e9b807a6a01e99803a6200e9780ba5d00e97009a5a01296404a580269580ca5502695003a5201294403a500328f40496d0125940495d01a5640495501a5440c9310421640b851b780a40c8210135b007a6801e9900496c02f1b80bc5eba49b80ca6d0369b007a6a0129a404a6801e9980ca6501e9900ca6201298404a6000e97807a5a01e95803a520328f40c96e0125b40496c01a5a404965ba0588069610365800495d0125540c9310421a410861b740a40c821016d7c04b5b016d6805b57026d5804b53016d1405a5f01696c05a5701694c05a3b0168e80495f03256c0495703254c0592b0164a80692901249c0592601648c0592103e16c0f8530160ec0f8390120cc058310160ac0582301206c0c81300f16403b5e00ed380495d01a5640495501a5440394d0125140885902214403c5f00f17803c5d00ed7c03b5700ed3c03b4d00ed1ee534500e57c0395d00e56c039570125540394b01a5240c93b0124dc0385b00e14c0384b0221240384300e1040e83b01206c0d81301f17c07c57016d2804a5701e95804a5501292c04a4a01291c09a460128f40495f01256c0495301252c0494701249c049260124940785b01e14c0984b0120ac0882901208c0482101206c0481301317c04c5e01317407b5f026d7407b5701ed5407b4f01ed1c09a3a01e54c0395101253c0494d01251c0494501e50c0993b0124dc0785b01e164078530221440784b01e10c0983b01206c0d81300f17c03c5700e97c03a5e00e97403a4b00e92803a4703291803a3d00e56c0395700e54c0494b01251c0392700e4980492500e16c0385303212c0382b0220a40382300e0840481b01204c04a5f00e97804a5b01296804a5701e95804a5300e94804a450128f40495f01256c0495701254c049270124980492503e16c0f8530120ac0882901208c0482101206c0481303317c03c5e03316c07c5a03315c07c5603314c03c52012d380495f03256c0495703254c04935a1c16e6105303212c0884903210c0884101206c0c813 15 32767 6 63 11 2047 22 4194303
def cc_71_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc417004b822dc1b702dc0b702913a20a7069c0250893063468d021485aad5454f193424c05300451d14041110404100f443c049960e6000e 0x4b5600e4e4088390220c5a402101f5a005b50c149701085000f18003c50016d0003a4800e90009a3cc584a31212400ed3003b5ec6cd6403b52c68d4403b5000ed3806b4900ed0806b4100ed0009a5ac248c80995a02655b1914e01a5271814201a505a302100ed4003b4000f58005b5000e96003a50c589100492400f17803c5201ad3804956c505380694d01a4e40a82100ed0003d60016d400395800e5431214401a4b31056800f58005b500225600e85c0121600485402214003d6e01f5ab24569c895a007d6600f58b2156100f5800dc5e026dab08352016d432025ec7c9771e25c01296803a5900e96004a56c7495404a54c0c94803a5100e9431c245c5c91009a3d0265a8099660365240492dc544a806929c4c4a3111260124940492401a48410859042145a2031c3c0a542021c2cd8005b48c1c9b007a6400e9230a360016d2003a6c02699005a4801259004a340124d004a34c2d5a30a560012d6004b54c24d1004a340124d30746800f18004c540125530525c01a91006928c100a0089500135bb0d56a01359b0c56201317b08362012d6804b58c189b809a6a02699b032620128f6fd16a012598049490124f404859bcc145a1031c080a592021016d4805a5f00e97805a5b01696805a5701e95805a5300e94804a3d01257c0d95b01255c0d9530124f40f85b03e14c058310160ac0882901608c0582101206c0d81300f17805a490169040495d01255804955012550049390124b8069220221240884101206406811 14 16383 6 63 11 2047 22 4194303
def cc_71_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x87db80dc795e721d6b5b680d60205a9655164ce1459d444543053b5f339f2fcf2c0f23e1234222c21a6211a310c310810ec7066204c604c00289010600820002 0x1ed6c09b5301a97c03a5e01a97406a5701a95406a5300e94806a4501a8fc06a3301a55c0995601a5540694501a4fc0693301a4bc0392d01e16c0985302a0cc0682b01a08c0681b01a04c06c5f01b17806c5d01296c09a5301e92c09a4302657c0995e0325740994f00e5380694b01a5240694300e50806941ce4500049350324bc0692301216c0985301e12c098436b808c0a81b01a04c03c5f00f17803c5d00e96c03a5300e92c05a4900e90c03a4100e56c0395a01a5640395700e5580395300e5440394700e5180494502e4bc0692300e16c0385300e12c0884900e10c0384102e08c0a81b01a04c07b5b01ed4c06a5f01a97406a5701a95406a5301a8fc06a3301a55c0795601a5540694501a4fc0593e01a4cc0593201a4bc0692e01a4b40785b01e14c0a83301a0ac0682301a06c0881901a04c0681101b17c06c5e01b17407a5b01696407a5301694407a4b01e90c0795f00e5740794f01a52c0694901a50c069410324bc0692301e16c0785901e14c0885101e12c078436b008c0a81b01a04c04a4b02690c0394f0265380394d00e4d40392f00e48c0484b02610c0a82300e06c0381300ed6c03b5300e97c03a5d00e96c03a5a00e95c03a5601a9573925401a8fc06a3300e57c0395e00e5740394500e4fc0593e00e4cc0393200e4bc0692e00e4b40385b00e14c0a83301a0ac0682300e06c0881900e04c0381101697c03a5e01696c05a5a01695c07a5601694c03a520168f40c95f01a56c0c95701a54c0593103e16c0f8530160ac0882901608c0582102a06c06813042d6c10b5302a97c06a5b02a95c06a5302a8fc06a3301a4880885f00e1780885b01e1680885701e1580885300e1480883f0160f8088330160c80681dd0cd6f3f35303297c06a5bcf89680ca57cf495806a53bd89140ca3f01a8cc0c95fcf05780695bcec5680c957ce855806953ce054af61450324ff3713e01a4ceb3132a2c16e6f0536a80cc0a82b01a08c0a81bcd80640681311004403c5f00f17803c5d00ed1803a5b00e94c03a4b01692403a4300e9040395b00e5680395700e5580395300e51c039460125140492f01248c0385b00e14c0384b0221240384300e1040b82301206c04813016d4003a50036910069280124900895000e1400a84401a0b0048240135b804d6d0135b004d6601359404d6402758804c5e012d9804b65012d7809b5d00ed7009a69c9098404a59c34947332390268c40496d01259804965012590049490124e4098699b818404859bd4147320390260c404b57012d5804b5501e96c07a5901e94f2225101e8ec05a3901e8cc05a3101257c0495d01255c0495501e54c0793b00e4e40492fb2048c0785b01e164078539b01440783b0220e40783301e0c5a802301206c6501301692c05a4701690c0494f01252c049430124bc0492701248c0784b01e10c0582b01608c0481b01204c07a4b01e90c0494f01252c049430124bc0492301e12c0784701e10c0882f02208c0481b01205c0481301317c04c5e01f17404b5e01297804a5b01296404a5301294805a51cbc94007a4b01e90c0495f0125780495d01253c0494b01250c0492f01248c0485e01216c0485901214c048520221472e05001e12c0784369808c0481b01204c05b500169400895001e14003d6e0135b403d6c0275a804d6601359404d6401317804b6e012db404b5e026d7407b5cca09a7212610129670c251cb08e7032310125b40996a01259804965012590049490264e8049390264e28a0699ac18404859bd01472b03998c0c403b5f00ed7803b5d00e96c0ba5900e94c03a5100e8ec05a3900e8cc03a3100e57c0395d00e56c0395a00e55c03956012556f915400e4ec0393a01a4e40492f02e48c0385b03a1640385300e1440383b0220e40383300e0c40b82301206c0e81301f1b004a6801299005b5c01f5a00bd600225400f85c0121600485402214003d6e01f5a809d6901f5a007d6600f58b2856102f5800dc5e026d8b2725e0269740ba5c01296805a5901296004a5602695404a5402694805a5101694009a3d01e5a8079660365240492d01a4a40492501a484108590421472602902608403c6cc2cd8004a680129931b25401249007b4201e91b2324501e8f40492d012495a5031c400a54402101f1b30a36000e9a004a64c689500492400ed7006b48016d0004a44 16 65535 6 63 11 2047 22 4194303
def cc_71_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf601ec03b497680e69bb9531f55be0b01f466a861d042a0034002666cc8197872f025a1436078b8c7a966a24e03bb84ea49420b1e148628044628023 0xd78d3f5d34702e92c0ba4302e8ec039470125180394500e4ec0393700e4bc0392302a12c0a84302a0ec0a82300e06c038130129780aa5d02692809a46012569c613202a4a80984a02611b5b03e70c0c80a82a01207409b4f012d1c04a4bd9c90f6523bd9053f5f14ed705340393bce44eb56137d404d80b92f00e48c0484bd6810e1b03b70808c0a81b00e04c03c5f00f17803c5d00ed7c03b5d00ed5c0cb5500ed3c03b4d00ed1c0cb4500e96c03a5300e92c05a4900e90c03a4102e8ec0395b00e5680495900e55c0395600e54c0395100e51c039460125140493b0124dc0492f01248c0385b00e14c0384b0221240384300e1040c83b02e08c0481b01204c03c5f00f15c03b5b00ed4c0bb4b00e95c03a560129574825401292c04a470128fc04a3300e55c0395600e52c0394a00e51c0c94600e4fc0393300e4bc0492e00e4b40385b00e14c0a84b02a0cc0482b01208c0381b00e04c09c5e026d7803b4e02e9240ba410265780395d00e4e40393802e4b80392202a1240a84102a0640381100f5b803c6e00f1780bb5902ed4403a6d00e9a803a6601a9975626401a96406a4900e5b80396d0325b00394900e5200b93e00e4c80692e00e4b40992c02a1640a85102a06403811016d400ba44d4859005b58d445900b934026d3c09b4e02693803a3e01252c09943d484ef5113301212c09843d3c0ef4d03370404c0a834d3c9900895002a1134d26402256003c5f00f17803b5e00ed3809a5b00e94f5424b016927532430169040395f0325740695b026568099570265580c955d405500694b01a524069390324bc0692302616c03853d3812c08849d3010c088416f808c0a81b01a04c03c5f02f15c03b52016d2803a5300e94805a4b01692805a4702e91803a3d00e57c0695b02e55c0694b03651c0593101648c0592102e16c0385303e12c0582b0220a4058230160840a81b01a04c03c5f01f15c07b5b00ed4c09b4b00e97c03a5e01297404a5701295403a5300e94806a4b01a92804a4702691804a3f01a8cc049570125580495501a52c0694a01a51c0994601a4fc0593e01a4cc0593200e4bc0392e00e4b40785b00e14c0984b02a0cc0482b01a08c0681b0220640681301a04404b4f012d1c04a4b01290c09a3b00e53c0494e00e5340393b00e4e8039370264d80392f00e48c0484b01210c0983b02a08c0381b00e04c03c5f00f15c03b5b00ed4c09b4b00e95c03a5601a9574825401a92c06a4701a8fc06a3300e57c0395e00e5740394b00e528039470265180393f00e4cc0392701a4980385b00e14c0984b02a0cc0682b01a08c0381b00e04c03c5f03b15c0bb5b00ed4c10b4b00e97c06a5b02a95c06a4b02a91c0aa3f01a8cc039520225280692200e14c0385202212c0884a02211c0a8460220fc0583e0220cc0583201a08c0682200e07403c5fdc515c0bb5b00ed4f6f34b00e97f5725d01a96f4725adb495f6b256da49575925401a92ef72470368fc06a3300e57f5815ed5c5740394bce052b55147d2c5180b93fd284f803933ad04c80692fd244bb4712d03a16c0385386812db103302a0ac0682302a06f4601900e04c4501101a0b0088280320900682002718809b4d01e9a807a6603695404a3d01a8e404a3501a8c40396e01e5a80796600e5880d9550164f80993d0164f00993a01a4e4069380264d80c93502e4d00593201a4c405930d100e4098310420640d81101a8f00392c00e48006a3c0224a00682c0220a00c82401a08009c6a026d3409a6a0269980da550128f40da3a01a8e406a38d088d804a350328d006a3100e5b80796a01e598039620365540393e0324f40393c0364e80693901a4e3411360324d40c93400e4c80693100e4c1b0041d000e5460310420640d811 15 32767 6 63 11 2047 22 4194303
def cc_71_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x91608e8b8e808cc782e87aa172617183710269dd67c860dc55ad4f1a4d864426392c2ee929951fe71a9510e710c00d8d0d800990051205000500050005000014 0x7d6e00f5b409c6d01f19403c5d01f15403b5a01e9b803a6d0369b003a4a02691803a3d00e5b80396d00e5780795900e5480395100e5400994a0265180392d01a4a40392101e1a40e86101e1640385103a0c40e82900e08407b5a026d2807a5a01e95804a4a0124f40492d012495d8031df00a531021df11b3662500225800f86c0121a00486402218009d6e0275b409c6edf51b004b6a016da007b5a0269b811a6d0469b004a6a0169a404a6801299809a6501299009a6201698405a6000e97807a5a01e95803a520265b80b96d026578099590265480c951d945400493d0124b406929012494069210261a41086175c0c77b0294bc08403c5f01317803c5d00ed7c03b4f00ed3803b4dd20d3004a5f01295c03a4f00e93403a4701e91403a3f00e8f403a370268d40495b01254c0394b00e50c0393b00e4cc0992b01216c0485300e12c0384300e0ec038330260ac0b81301317c04c57012d6c04b53026d2c04a5f01297804a5d01292c06a4a01291c04a460128fc04a3301257c0694b01a528069470265180693f01a4cc0492f0124b80692dd204b00485b01214c0984b02a0cc0482b01208c0681b01a04dd61400224e00584c016d835b1500135b807d6d0271b404c6502717407c55012da7773610129b804a6d01297804a5901e94804a51d6894009a4a0129180496a0125a00795a7544c80492a01a1680984a02611b7603e7340c80382a01207407c5a022d3805a490169040494d01e1680882201206809c5f01f15c07b5b03ad4c10b4b01297c07a5b02a94c0aa4b01291c04a3f02a8cc0795a0224c80492a01e16c0685a02212c0884a02211f740460220fc0583e0220cc058320120ac0382a01207407c5fde117b4945d026d7f8635d012d5f2d355026d3f8534d01ed1f8334501296ee3259e0494f7f25101e92f7e243de88ec0495fde457b5815d01253f7914e01e52f78149db450f6b142da4507591400324ef3d13a0124def81360124bec912301216c8e059dd414f7305101e12e710438700edcc02301206c6601300f1b803c5e01eda40bb610129b406a6901299403a5d00e96803a5601e95407a5401e5b80396d0325b00395e00e5740c95c02e4f80393201e4b80392d01e1a40e86103a06403811d98d900892800e0b00882803e090038200271a803b6e01eda807b6600ed880ba6d0269a809a660329976526403293404a3d01a8e404a3501a8c40b96e02e5b40b94d0165300593e02e4f40593c02e4e80393900e4e01193602e4d4119340164c80393100e4c00992e0264b5cb041dc00e52b0310420640b81101317803c5d00f16803c5901315803c5500f14803c51026d7409b5500ed3407b4501696405a5101e92403a4100e5780395d00e5680395900e5580395500e5480395100e5380394d00e5280494900e518049450125100394200e5040394001a4e8049360124b8069220221640885101e12403841012064068110135b803d6d0271b404c6500f17407c55012da40bb6101ed6403b5100e9b803a6d00e97803a5d00e97003a5a01296406a5801a92804a460128f806a320125b80396ddb85b00395e00e5740394a0265180b93e00e4c80492e00e4b40486902a1840785900e1440482901a0840a81900e04403b4f00ed2c03b4a00ed1c04b4600ed0c09a4f02691c03a3f00e8dc0b94b02e50c0393b00e4cc0992b03a12c0e84300e0ec038330260ac0b81300f17c06c5e00f17407b5f012d5c03b4f00ed3403b4701ed1404a5b01e94c03a4b01e92403a4300e90409a3b00e57c0795e00e5776c15c00e53c0394e00e5340393b00e4e8039370264d80392f00e48c0485b01e14c0384b01e1240384300e1040983b02e08c0381b00e04c0cb4f032d1c0da4b03690c0ca3b00e53c0394b00e52804947012518049430124ec049370124bc0492302a12c0a84302a0ec0a82301206c0481301317c04c57012d6c04b53032d2c03a5f00e97803a5d01292c06a4a01291c04a460128fc04a3e0128cc06a3201257c0495e01a5776a15c00e52c0694a01a51c0c94601a4fc039330124bc0492e01a4b40485b01214c0a84b02a0cc0482b0120a40482301a0840681b00e04c04b5a02692809a460128f40495e02e5740994a0265180b93d02e4b5ca031da00a5c302102717804b5a02697804a5a01295809a520265780b95d02e4f40b92d00e4a40b92500e485c9031d980a52e021026d7404b55026d3409b450129640ba5102e9240ba4100e4e80993602e4b8039220121640a85102a1240a84102a0640381100ed3c03b4e00ed3404a4f01291c09a3f0268f409a370268d40494b01250f6313bd884cc0992b01212c04843d840ef600330260adc7013 16 65535 6 63 11 2047 22 4194303
def cc_71_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1c1c1c0c181bb59b41dacddab85a2659b1d90aa8dcb871b85c57ca572696a2161e156ad4f5d481d450c3ae9339d292a21dd1adc17cc10dc1042091d0708001c 0xe7d5b39d56c03317fa045e03317403b5e01e96f9e25302e92c03a4301e56c0695901255c0c95301a5440494701e518079450124bc0c92301e16f9c05303212c038437b808c0481b03204c03c5b00f16403b5e00ed380ca5b0169640ca5301694409a4b00e90c049570125540994b02652804947026518039430124d40492f03248c0c85b0221640c8530221440984b00e10ded02301206c0c81300f17c0bc5700ed4805b4a00e94c03a5201692c05a4a01691c0ba4600e8f40b95b01255c0395303252c049470124f40492f0124b40b85b00e14c0f84b0160c40582b0220a4058230160840481b03604c05b5800e1700885803e1500385002f5b80bd6d026da80bb5a016d6003a6e01e9a807a6600e98803a5e02e97403a5c02e96805a590169600ba5604695411a5400e94805a5100e9400996a0325a40996602e584099560265540493d0124b406929012494069210421640b8517b00c7980294d008403c5f03b15c0bb5b00ed4c10b4b02a96c04a5700e94c0aa4b01291c04a3f02a8cc03952022528089320124a80385300e1480884b0221280884703a1180883f0160f8088330160c80482b0120a80381d00f17f8945ed5d17403b5fe8cd77a1357e6cd5403b4fcd0d340cb47e68d140ba5b00e94c0ba4be6492403a43b849079723be4056f8f15ae3856404957de455803953d5c54404947de451b8d1450324ec049370124beca12303a16c0385303a12f9604900e10c8c04187c0ede602301206c6701300ed6809a4a0269180395e00e5480994a0265180392d03a0c40882902208403c6a00ed6809b5600ed3403a6e00e9b407a6500e98809a5a02695803a3d0128d403a3100e5980796501e5680995600e4d807935e504d00392e00e4b40e84103a0e40383103a064078110169300682c0220a00f82401a08007c6a00edb807b6a01ed9803b620269b80ca6d02699409a6203293404a3d01a8e404a3501a8c4099660265940994d0165300593e0264f40593c0264e80693901a4e0119360264d4119340164c8069310164c00b92e0264b5e5041e480e5320310420640981100f5b803d6d00f1b407c6500f17409c5501eda403b6102ed6403b5100e99804a6501299003a6200e98403a6000e95804a5501a92804a460128f806a3200e5980496500e55806955db85500694a0265180b93e01a4c80392e00e4b40786900e1840a85900e1440482901a0840a81901a04403c5f00f17803c5d00ed7c03b5700ed3c03b4d00ed1c09b4500e96c03a5300e92c03a430268ec0395700e5580495500e51c0394601e5176c14401a4ec0793701e4bc0692300e16c0385300e12c038430260ec0b82301e06c0681300f17c04c57012d6c03b53032d2c04a5701295804a5501292c04a470128fc04a3301255c0495601a5576a15401a52c0694a01a51c0c94601a4fc0693300e4bc0392e00e4b40485b00e14c0a84b02a0cc0482b01208c0681b01a04c04c5f01317806c5d012d7c09b5d012d5c04b5500ed3c09b4d01ed1c07b4501296c04a5901294c05a5101e92c03a430268ec0395f00e5780395d00e53c0394e01252c0494900e50c03942012507481400124ec0993a0124dc049360124bc0492301216c0485901214c0885101e12c038430260ede402301206c0481301f15c04c5601ed5806b4e01e96c09a5302692c05a4902690c05a4102657c0c95d01e55c0995501a54c0694b00e524069390324bc0692301e16c0985302612c0884902610c0884178c08c0a81b01a04c09c5f01f15c05b5a016d2805a5b01296805a4b01692805a4703691805a3d02e57c0795701a54c0694b03651c0593101648c0392101e16c0b85303e12c058310160ac0882901608c0582102a06c0681300f17803b5e00ed3805a490169040395d00e55804955026550069390221240884100f17c03c5700ed6c03b5302ed2c03a5f00e97403a5b00e96803a5700e95804a55d2095006a4b01291c04a3f01a8cc0395f00e5780395d00e52c0394a00e51f8a14600e4fc0593e00e4cc0393200e4bc0692e00e4b40385b00e14c0a84b02a0cc0482b01a08c0381b0220640381300e04409c5f01f15c07b5b03ad4c10b4b02a97c07a5701a94c06a4b02a91c0aa3f01a8cc0795a0225280893201a4880785b0121680884b0221280884702a1180883f0160f8088330160c80682300e0880681d02717c07c5701ed6f93353e44d2f9025fe3c97b8e25d01e95f7825501a94f4725201a92f3e24abf891efa2460368fc06a3301e55f8d156de05540694bcec52809947e305180d93fe2c4f806933af44c80692fe244bb4712d01e16e7205387812dde03302a0ac0682302a06f8801901a04c4e01101f16c06c5a01ed5804b4601e96c09a5302692c05a4902690c05a41df48e40495f01e56c0995301253c0394d0124d40492f03248c0785b02614c0984b022124098430221061d03977408c0481b03204c09c5f02717809c5d01ed1804a5b02694c09a4b00e90c0395f00e5780395d00e53c0394e02652c0694900e50c0394201a507391400124bc0c92301216c0985302612c0384377008c0481b03204c04a4b01e90c0694f01e5380694d01a4bc0692301212c0784302a08c0681b01a04c07c5b01b16407b5e01ed3807a5b01e94c04a4b01e90c0495f01e5780795b01a5640795301e54806951e105400494f01e5380c94d0124bc0c92301e16c0785301212c0784376808c0481b03204f6825002258004d6e01f5b409c6d01319409c5d01f15404b6a012da007b5a01a96809a4a02691804a3d0125b80496d0125780495901e54804951d9c5400994a0125180493d00e4b404869ddc185d9031e080a5cd02101f16805b4e0169680494d0124b4088490221040582102717c07c57016d6805a5b01696805a4b01692805a47e0091804a3d01257c0795b02e54c0c94b01251c0493d0124bc0392d01e16c0b85303e12c058310160ac0882901608c0582101206c0d813 16 65535 6 63 11 2047 22 4194303
def cc_71_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x89d981a18180804580017ec577dc77c07607738a6c1e6b826b806a45635c5c1d56184e2045a23f59391933572c9b265920971b55139f0cdb094e019f00060000 0xed7803b4e0269680395f02656c0995700e54fca14f012537c814b01a527c6147012517c114301a5071713502616c03853f0012c08849efc10c088417c80849501b1bc04c03c5f00f15c05b4b016d1c03a4b00e92803a470269180395f00e56c0395700e54c0994b02651c0593f0164ec059370164cc0392f00e4ac0392700e48c0385b00e14c0984b0160ec0b8390160cc0583100e0ac0382303a06c0e813ef097006a50c5891004954ee851003b5001f5a003d60016d4004a54ee891003c6a00ed6bbb35600ed3403a6e00e9880da5ac5495803a3e00e8f403a3c0368d403a3200e8c403a3000e5980d95aee4558039360364d40493400e4b80392d0161040e83900e0c40e819036047b726c01a9801196c01a5a00496401a5800495400f17804c5a01315803c5201ad380394901a4e4088490221040a82100f17fb645700e97c03a5e01a95c03a5300e94806a4b01a92806a47c4c918069570125580694b01a52806947ed45180392f00e4b80392d02a16c0385302a12c0a83101a0ac0682301a06c0881901a04c06811ec8d5006a3801a963b22480125700d950c4851003c6a00edabb335ac74d5803a5aec495803a4d0368f803a3d01a8f00396e00e58b4215ac445580393e00e4f40392e00e4b40392c0364a40392200e484039200161040e83903a0c40e82900e08403c5f03315c04a5b01a96804a4b03292804a470129180395f00e5780495b00e54c0395201252c0c94a01251c0494600e4bc0392e00e4b40e85b00e14c0c84b0120ac0482901208c0882101206c0481300f17c0ec5700e97c0ea5b03a95c03a53d0092f0f24700e5480894a0224a80884b0221280884703a1180882f01a0b80882b0120a8088270120980882301a0880381d00f17fcd457ef4d6803a4bea092bcb247ef891bbd23d00e57f9315bdf855c03953cfc52f0e14700e4bee112dee04afb4129ec049faf12500e48eb412103a16c0385388012df103103a0afae02900e08d3602125006c6c013016d7c03b5e016d7405b57016d5405b5300ed4805a450168fc03a3d02657c0795b01e55c099530164fc0593b0164dc059330164bc0592d0164ac059270324940592301e16c098530160ec058330160ac0f82901608c0582103e06c0f81300f17c03c5e00f17403a5a00e57c0395b00e55c0395300e53c0394d00e52c0694900e51c0494500e50c0394100e16c0385300e12c0884900e10c0384103a0840e81b03a04c05a5701e95805a5501691405a3d01e57c0795b01e55c079530164bc0492d0164ac0692901649c0492501648c0592101e16c078530160ac0882901608c0582103e06c0f81301717c05c5e0171740795f0125740795b01a564079570125540795301a5440794f01e52c0794701e50c0785b01e164078530221440784b01e10c9301b1a804c03b5a00e97c03a5e00e97403a4500e8f40395f00e56c0395700e54c0392f00e4b40392b01a4a4039270124940392300e4840385b00e14c0583100e0ac0882900e08c0382103a06c0e81301a97c06a5b01a95c06a5301a8f40695f00e5780695b01a5680695701e5580695300e5480592f0164b80592d02a16c0a85302a0c40682b01a08c0681b0220640681301a04404a5f00e97804a5b01e96804a5701295804a5300e9480495f01256c0495701254c0492f0124b80492da3416e750530120ac0482901208c0882101206c04813e6097f9225bdec95f7025302217c0385e02216c0785a02215c0785602214c038520220bc0682e0220ac0482a02209c0482602208c06822016077ac35a04697fab25e01696faa25a04695fa925601694fa8252e5c57f9115bde855f6f153b984f40592fb804b41192be9c4a411927e9849405923acc4868c05b9d014df003103e0afa502901608d2a02124806c6901300f16c03c5a00ed5803b4600e96c03a5300e92c03a4300e55c039560265540394b00e5280694900e51c0394600e50c039410124bc0b92300e16c0385300e12c0384302e08c0481b03204c03c5e01e96403a510168e405a3100e568039560125540795401a4e40785900e144088390220c407c6e00f1b7a246c00f17803c5d00edb803b5e00ed7007a6902e98407a5900e9440ba4900e904069690125940696100e5680795900e5580495501e5500395100e5180794501e1a40e86101e1640385103a1240384100f17807a59e7c9440495501e1679d051 16 65535 6 63 11 2047 22 4194303
def cc_71_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3c7440e7e2ce469c03380268247968330e5859eb310b54b68d70eac1560278c39586c188550e0a1b042e20542070e0e001c00302060004200218001 0x1ed6c0db5301a97c06a5d01a96c06a5a01a95c07a5601a9578425401a8fc0da3e01a8cc06a3201a57c0395e01a5740693f0164f8069330164c80692f01a4b80692d01e16c0a85302a0cc0682b02a0a40682301a0840681b0220640681301a045fb1400224e00584c0225a07b12001a1a3d902c01209007b641e84c00892801a0f00c8340120a005b60f649b006a600125900795401f1b807c5e01eda7dd361f709b407a6901e997db261e7097407a5501e5a80796801e569fa1321e448bda03e7d40cbd802e0320a80c8261d00880781d01ed6c0eb5303a97c07a5b01e95c0ea530428fc10a3301e568089320224880883f0160f8088330160c80882f01a0b80882b0120a8088270120980882301a0880781dfb4d7bed34e01e96faa259fa894fe925101e92fcd243f9057fe315d01e56f3b15901e55f2d155f7c54fde151e8453f9b14d01e52c07947e0c51771143b9c4becc12301e16e15059f5c14fd605101e12e770437d008c9801b1cc04c07b56016d380995f01e56c0795702654c0994f0125340994b01a524099470125140994301a5040785b02614c0984b022124098430221049701b1c804c03c5e01f16807c5600f14806b4e01a56807956016524069390221240884102717c07c5701a97c06a5b01a96806a5701e95806a4b01a91c0695f00e5780694b01a52806947f4c5180592f0164b80592d01e16c0a85302a12c0682b01a08c0681b0220640681301a04409c5f01f15c0cb4a01294c03a5201292c0ca4a01291c04a4601256c0795a01255c0495601254c0494b01251c0492f0124b80492d01e16c0b85303212c0482b0120a4048230220840481b01204c09c5f01f15c0bb5203ed280ba5f01e96c07a5702e94f4424bc9891c0795a02212c0884a02211c0f8460220bc0682e0220ac0482a02209c0482602208c0682201607409c5f01f15fbd352eb0d2805a4bea892809a47f5091bbd23d02e57c0795b01e55c0b953d0c52f251470164bee312d02e4afd212902e49fd112501648ebd12101e16c0b85388412c0b82bf400a4058235480849601b1c404c04a6c00e9a011a6400e983b712801249003c6e00f17803b5a01e9b803a6d0469b003a3df385b40796901e5940d96100e5740795500e4b7b61290324940392101e1a40e86103a0c40e82900e08403a58ef04a00492400f1b803c5e00eda803a4900e92003a3d0268f3cc15d0365671d1550365471c14500e4b7bb129ec44940392103a1640e8510160c40e82900e08406c5c00ed33c915801255319134f14513c925c01a94004954ee85100494cf1050009d6801b173b235c0169400494cf0c503c7050f14533c404001a963c3254c609100396c012570039440164f3c2018022541f313003a11008958 15 32767 6 63 11 2047 22 4194303
def cc_71_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9dad1d7a04dbb1665c2ac7d50229c148ac7960f201d05378a6a1496f8b1f130c24084410022 0x3b5200e8f40395f02656c0995700e54c0592f0124b40592b01a4a405927012494059230164840985b00e14c0582b0220a4058230160840f81b03e04c09b5b00ed4c03a5f00e97806a5d01a95c06a5500e94c03a5201a8fc06a3301a55c0495601a5540693f0164f8069330164c80392f00e4b80392d02616c0385302a0cc0682b01a08c0681b0220640681301a04404c5b01b16809a5b00e94c04a4b01292404a430169040395f00e5780495b00e54c0395200e53c0394e00e5340492f01248c0985b00e14c0484b012124048430221060102301206c04813026d6c03b5300e97c09a5b02695c03a530428fc10a3300e5480883f0160f8088330160c80882f01a0b80882b0120a8088270120980882301a0880381dfb4d5bed34602696c03a5302692ff224900e90fa824100e57fa315d02656c09957e145540395300e53f3414d02652ff114902651ff014500e50f38141ba84bed912302616c0385302612fef04900e10e100417fc08c9b01b20004c07a5b01e94c03a4b00e90c03a3b00e8cc0795f01e56c0795701e54c0394f00e5340394b00e51c0794500e50c0393f00e4ec0393700e4cc0b92f02e48c0785b01e14c0384b00e10c0383b00e0cc0b82303a06c0e813fa09b006a600125900795402258007c6e01f17807b6a016da007b5a01e8f7e716d01e5a407965f885879e15d01e556d81310324b7ec129032496cd12101e1a7dd0617f80c7eb0297d408405b5a0168f40b95f01e56c0795702e54c059310164bc0492d0164ac0692901649c0492501648c0592101e16c0b8530160c40582b0220a4058230160840f81b03e04c05b680169a2d7130fa04a004924016d8005a6000e97007a5402e9100896001a1800385c01e1500e84401f5b80cd6d01b5b003c5901edb807b4e01e9a7e7261f989640ca5101e5a80796901e5a007966012594049640325840795601e5540794a01e5180494501e5100c92eb5848807869f70187e50590321440c8191fc04404c5b00f16404a5b01696404a5301294407a4bf3890c049570125580495501252c0794a01251c0494601250c0492f0124b804923b504880485b022164048530121440784b9e010dfc02301206c0481901204c7d01101e992d324001a8e00ca340165300493c016d8004a600225800486001f1b807c5e01eda7e23610329b407a6a01a9a406a6801e99807a6501e9900ca5d01e96807a5601e95407a54ba08fad223201e5b80c96d0125b00395e0325740c95cf844facd13201e4b80792d01e1a7db0612680a47c021f8006474011 15 32767 6 63 11 2047 22 4194303
def cur_71 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_71_31 (Nat.sub p 992)) (cc_71_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_71_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_71_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_71_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_71_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_71_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_71_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_71_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_71_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_71_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_71_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_71_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_71_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_71_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_71_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_71_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_71_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_71_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_71_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_71_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_71_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_71_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_71_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_71_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_71_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_71_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_71_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_71_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_71_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_71_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_71_0 p) (Nat.blt p 32)
def f_71 : Nat → Nat × Nat := unpackForestF 0x7de927ef293f7945fbc24802d3fd669df5929fac14fac94fd64a3f4128f9530fca967e50b3eb15ff58aefc0d87e027df0019f58a9fac547d86c3ec26df6130fb00fbd94d9ec02ef5829fac1440168fe8246f4ca37a04a7d024be802900525f9c5b7ae8afe615deb923f7e53fc94b9df94bf1c2877e51fc4299e2040f092a784063bf287df84befc21f5c91bae47bde25cee5ab774913b92add712bedd3676b15fb528dd7129ec5ad764923b14add7127eb892f5c0a401487d2b5ae952f74a96ba54add2a52e9494f4a497a505200a3be59aef451b3966afce45ee7eb673894f9dad9ce053e59aaf2cd1796493cc029e591df2c1240129fca134e21a9f240e788697c425fe212f710977882adc4146e209f71451b8825dc4019004a5ee6d777369bc2150dcda2f040a7734a7c0246dcd28ee690f7b8d9be46cdec14ee68ef7329db9949dd9b0eec0fb730a7ba046dcc2880251f468afb8039d19a5edc5b3464afb615cd192b6d4573464abb4029d6921ecc0a75a477ad14fd809dec04cf60077b0033d68a76bad3f5d68fad14dd6c1f6b410f464a9a315ed18aeeac9934628fa624bd3121ea24ef51267a6154d3d3269812f4d4c9a6043d18a368c4fb4625da4254d1896e8c06401287a2039cd9ade808db4026da0039cd9a9e6c96b364ad9b15ecd8ad66c55b394a99b152cd89f66c064012777645ecc91ce640e6ec8b77645acb92865c142ec8ad95a39cac1cdd914eec8a593561c992f64c0a6ec4b787d69c8d22e1f5a30fac387a5ec3d2ee1e9730f4ab87a45c61ace30d471829d8c142c3d2262c9130f2558a14ec3c946245130f24d88568c3c14dd894f02ad581562c26b46135830968981362c1e346049bb044b982028c09316040a6ec48776241bfcae5d856efb4877e141beca75d856af968176156bb0a9dd84e6eead577562bb9a8de4972ee4d578468bb8375dc0faec087760410049bdb917ee84dd74162b722bdb8d2ae568b6e25eb712d5b895adc4a56e24ab71235bb17edd8af6e02900497db45568f8bf66b62b5d3059a9bad52ab66a6cb4db059a98acd2dd6696db34b659c062cd2c547c57b2caa51e97e8f4af6456aa3d23d8b196c58ab4795fb0e2f57ed56bf68b60468afc9bd1e57a8f2b55d46daea2ed751568f2af47956ad4a356a512b503147952a3ca55555aab12d955566aaa3355b1a2ad6c95516eaadaa55459a8f28f54354a562fd4d5b2958b751b6ca8c3052b15ea06b950050a7ab253c0e2958a74c349a61a0d3094a982bd4c152a55ab52a12e9508747946a3c9ed2117e914d948457a3c0c80248e8d46b3d34b9e925d13586890bd3d247a1dab4f48fe854ad3d233a0497d04512812473d0469f8a5cfc51e7a07d3e1469e8174f4098010973c26d88e2bcec0f27546b11b4b9cc1244696e234af3802588d25cc75a66d08b31d6898eb0cd35a269ac13195298c2f4c6176630b93203c98c2944691e616ad11a3f97c2e4b895a5d2952e02488d19cb29765948b1184790125c8090e4029f2a25c900a5ca49424028f27a4093ca649a9524d2792014391e2cc8f1464727d2393291c214804d6454892012f904ae482552412892012388c2347852e3dad11e14788c1f46ad5a354ad1b25c8d92246c512350ad1182f8cd3645f15e3129d17a468bca34460ba266b51605c899ab44c96a264ad13a4889ca244c15a2304f1182688c0e80210e046b7023538112fc0896e1d8d90225786db240894e0447f02233810ad40817a040b50912f84cb642448e040ad02052828afc1456e0d8d90515782d3241454e0407d0202e815adc0c8e2056a7020260041dc04172004ab000552762fbead89fd0c8faa6d7edb03ea589f50dcfa86d7d4363ec0b1f50c44ec577cca53e4d189d6a44eb4a7bc363cf195e78aaf3b4a79c2abd0d55e869af423a79c2a13a97ddf8b4efa6677d2b3be095e0694f014a77c1213a96dcd8dae6c5d76c3639b155cd6c4ec46c735a53acd81cd2c4e686e73436ba0d55d069ae83457343639c111cd0c44ea576ca2d386d49c3694e404470d2f386549c30bce204470c29364d91bf4c8e01546fc2e364959bd6c8d90256cda536c909b6474db14e6d8a136c109b34a8da2546cca53640909d4a6d5c626bc36356d99ad0d8d5a666ac1293a92da9088c956a69c36325599a3ad0d1b5c68da2324d89926a4d00246493533c1b1924ccce350648a9324179920bacc2346552932a569952acc905c64c363241489d48ec445f635b631a9b18d0d8c445762c2e312d5989294c424627518aecd2976496c1568608ae3041717648ebf2465fc9d2fc49176462bba4a5ec262ee4d578288bc1345dc90aec5189d2a4b4b525cc2a2d297d71048b4a5b5be362d295d6b6c8b62545ac122d294d694624e94a59232ac9155644cab22552742fac3179612baaa355551a2ab91795c6baae345550aaab2991592c8aa13b556322ab161552c8aa1372742f13a1694c8daa645d5322aa989b54c4baa62552742ba909014829aa40402742b26e92d45088a1d6850c2e26e91d40272a01354dc232744fd3a2769e4584e89ba744cd370889b82c4dc1213a149350a895a5f4cc1225696d308d89806c4ad2ba58d912d4a8960244ad2993a1291ead493a6c49c3623d5991e8cc8f25d47922a431a1216c88f06e47daa23c1989d08e8e35435a2fa355b0d68b68b36c458b622c580d68ae89b5c44ca821f5910f2708845443c9a1ad14d076928613441da0a0e949072ba8425041c291acd59028b081454409b2204d50d62be7f15c3f8aa1fc510d62b67cc6c3e6301f4d00f96a86b1573de281e2990f12b87a1543c4aa1e4550f12886b153358a79dc970d629675d683aeb01ac51ce88a07414c38d2a1c65b0e56807214438cb21ac50cd78b46bc5635d211ae568dd4a06b95635c9f1b4550d72646c24035c211ac4d49d08c63366319ab18c998c64ac672643392a19c590c60dc65a6c32d2a18c198c74b863a4431ca218c1589d05e622542da2f9845b0b68ae5eb5d2f5a697ad14bd2bc5b2562e62d173158b929c5b2462dcab16c5189d05c50b6a2ca361641b0a16cc50b5a2bab415c170a16ac50a6a28533142968a14ac53a6829cb21421b8a52a85086628924144510a10ac4e827278ad13c4c09d04c0082320e2f932988990dc41c5725dab106d6c956ac41b5324db3106d2c832944834520c2f106168830ac4185220c2511096c894884425320c2310b17c858ae4183e20c1900206c810aa0145f1d1370fc154744d83a2621e9360f4980742c43a06e1d0368e81b0750783a06200a2b8e4d58026b63805c1b5ab0dc9286d068013531ac360d4d9802696340540092f80495c65ad4012471662f8c09b0602d83006c1662b8b8d185d4742e034165a90b2d28592480113215a328ad154020be2a45e141aa8a0d14518d0281370082f0041684b8da25c5d12e2a80415c020ac230461182208c0f0020a40104a0eeb50841b03bacc1dc660fa3407cd903b0dc1e3540ec3300411c396a80cc5f0deb603316c346d81a2600662b862d70314a017d640bd1c03314c2969214b410a4af052548290a40cb5609d2203296c234b811a5408d2203294c194960ca4307c2e034d581c4880e2340692903492819044010460562f82c5b0158ae0103e0122f824150104d80806c0122b808170040a805b5e02dab0081180569e02b4b01cae00ad1c056860204400819004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_71 : dagCheckRootsV4 m_71 g_71 ep_71 1011 bds_71 (dagTraceF m_71 s_71 9 f_71) (cur_71 0) s_71 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_0 : treeBlockF 0 32 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_1 : treeBlockF 32 64 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_2 : treeBlockF 64 96 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_3 : treeBlockF 96 128 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_4 : treeBlockF 128 160 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_5 : treeBlockF 160 192 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_6 : treeBlockF 192 224 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_7 : treeBlockF 224 256 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_8 : treeBlockF 256 288 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_9 : treeBlockF 288 320 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_10 : treeBlockF 320 352 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_11 : treeBlockF 352 384 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_12 : treeBlockF 384 416 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_13 : treeBlockF 416 448 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_14 : treeBlockF 448 480 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_15 : treeBlockF 480 512 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_16 : treeBlockF 512 544 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_17 : treeBlockF 544 576 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_18 : treeBlockF 576 608 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_19 : treeBlockF 608 640 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_20 : treeBlockF 640 672 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_21 : treeBlockF 672 704 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_22 : treeBlockF 704 736 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_23 : treeBlockF 736 768 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_24 : treeBlockF 768 800 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_25 : treeBlockF 800 832 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_26 : treeBlockF 832 864 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_27 : treeBlockF 864 896 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_28 : treeBlockF 896 928 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_29 : treeBlockF 928 960 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_30 : treeBlockF 960 992 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_71_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) = true := by decide +kernel
theorem nj_71_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_71_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_71_1 h1 h2)
theorem nj_71_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_1 (fun _ h1 h2 => treeBlockF_at nb_71_2 h1 h2)
theorem nj_71_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_2 (fun _ h1 h2 => treeBlockF_at nb_71_3 h1 h2)
theorem nj_71_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_3 (fun _ h1 h2 => treeBlockF_at nb_71_4 h1 h2)
theorem nj_71_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_4 (fun _ h1 h2 => treeBlockF_at nb_71_5 h1 h2)
theorem nj_71_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_5 (fun _ h1 h2 => treeBlockF_at nb_71_6 h1 h2)
theorem nj_71_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_6 (fun _ h1 h2 => treeBlockF_at nb_71_7 h1 h2)
theorem nj_71_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_7 (fun _ h1 h2 => treeBlockF_at nb_71_8 h1 h2)
theorem nj_71_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_8 (fun _ h1 h2 => treeBlockF_at nb_71_9 h1 h2)
theorem nj_71_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_9 (fun _ h1 h2 => treeBlockF_at nb_71_10 h1 h2)
theorem nj_71_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_10 (fun _ h1 h2 => treeBlockF_at nb_71_11 h1 h2)
theorem nj_71_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_11 (fun _ h1 h2 => treeBlockF_at nb_71_12 h1 h2)
theorem nj_71_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_12 (fun _ h1 h2 => treeBlockF_at nb_71_13 h1 h2)
theorem nj_71_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_13 (fun _ h1 h2 => treeBlockF_at nb_71_14 h1 h2)
theorem nj_71_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_14 (fun _ h1 h2 => treeBlockF_at nb_71_15 h1 h2)
theorem nj_71_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_15 (fun _ h1 h2 => treeBlockF_at nb_71_16 h1 h2)
theorem nj_71_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_16 (fun _ h1 h2 => treeBlockF_at nb_71_17 h1 h2)
theorem nj_71_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_17 (fun _ h1 h2 => treeBlockF_at nb_71_18 h1 h2)
theorem nj_71_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_18 (fun _ h1 h2 => treeBlockF_at nb_71_19 h1 h2)
theorem nj_71_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_19 (fun _ h1 h2 => treeBlockF_at nb_71_20 h1 h2)
theorem nj_71_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_20 (fun _ h1 h2 => treeBlockF_at nb_71_21 h1 h2)
theorem nj_71_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_21 (fun _ h1 h2 => treeBlockF_at nb_71_22 h1 h2)
theorem nj_71_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_22 (fun _ h1 h2 => treeBlockF_at nb_71_23 h1 h2)
theorem nj_71_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_23 (fun _ h1 h2 => treeBlockF_at nb_71_24 h1 h2)
theorem nj_71_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_24 (fun _ h1 h2 => treeBlockF_at nb_71_25 h1 h2)
theorem nj_71_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_25 (fun _ h1 h2 => treeBlockF_at nb_71_26 h1 h2)
theorem nj_71_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_26 (fun _ h1 h2 => treeBlockF_at nb_71_27 h1 h2)
theorem nj_71_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_27 (fun _ h1 h2 => treeBlockF_at nb_71_28 h1 h2)
theorem nj_71_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_28 (fun _ h1 h2 => treeBlockF_at nb_71_29 h1 h2)
theorem nj_71_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_29 (fun _ h1 h2 => treeBlockF_at nb_71_30 h1 h2)
theorem nj_71_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := block_join nj_71_30 (fun _ h1 h2 => treeBlockF_at nb_71_31 h1 h2)
theorem nc_71 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_71 g_71 ep_71 bds_71 1011 (dagTraceF m_71 s_71 9 f_71) cur_71) i = true := nj_71_31
theorem lb_71 : LowerBin m_71 s_71 g_71 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_71 kn_71 sub_71 gl_71 rc_71 nc_71

def m_72 : Nat := 0xffff0000ffff
def s_72 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_72 : Nat := 0x5370000177f
def ep_72 : Nat := 0x124800000000000000000000003200000068000005040000060800000032000012200000050400001440
theorem epk_72 : ep_72 = edgePack 0xffff0000ffff g_72 := by decide +kernel
def bds_72 : List (Nat × List Nat × Nat × Nat) := [(m_64, s_64, 7, g_64), (m_46, s_46, 5, g_46), (m_48, s_48, 5, g_48)]
theorem kn_72 : KnownBin bds_72 := by
  intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_64
  · exact lb_46
  · exact lb_48
theorem sub_72 : ∀ b ∈ bds_72, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_72 : ∀ b ∈ bds_72, canon b.1 g_72 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_72 : Nat → List (Nat × Nat) := fun _ => []
def f_72 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_72 : dagCheckRootsV4 m_72 g_72 ep_72 0 bds_72 (dagTraceF m_72 s_72 7 f_72) (cur_72 0) s_72 7 = true := by decide +kernel
theorem nc_72 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_72 g_72 ep_72 bds_72 0 (dagTraceF m_72 s_72 7 f_72) cur_72 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_72 : LowerBin m_72 s_72 g_72 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_72 kn_72 sub_72 gl_72 rc_72 nc_72

def m_73 : Nat := 0xffff0000ffff0000
def s_73 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_73 : Nat := 0x111000001170000
def ep_73 : Nat := 0x6000000000000000000000010000000160000010000000106000001110000011200000111000001140000
theorem epk_73 : ep_73 = edgePack 0xffff0000ffff0000 g_73 := by decide +kernel
def bds_73 : List (Nat × List Nat × Nat × Nat) := [(m_65, s_65, 7, g_65), (m_49, s_49, 5, g_49), (m_51, s_51, 5, g_51)]
theorem kn_73 : KnownBin bds_73 := by
  intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_65
  · exact lb_49
  · exact lb_51
theorem sub_73 : ∀ b ∈ bds_73, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_73 : ∀ b ∈ bds_73, canon b.1 g_73 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_73 : Nat → List (Nat × Nat) := fun _ => []
def f_73 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_73 : dagCheckRootsV4 m_73 g_73 ep_73 0 bds_73 (dagTraceF m_73 s_73 7 f_73) (cur_73 0) s_73 7 = true := by decide +kernel
theorem nc_73 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_73 g_73 ep_73 bds_73 0 (dagTraceF m_73 s_73 7 f_73) cur_73 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_73 : LowerBin m_73 s_73 g_73 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_73 kn_73 sub_73 gl_73 rc_73 nc_73

def m_74 : Nat := 0xffffffff
def s_74 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_74 : Nat := 0x117177f
def ep_74 : Nat := 0x16680000000000160068000000000106060800000000011212200000000001141440
theorem epk_74 : ep_74 = edgePack 0xffffffff g_74 := by decide +kernel
def bds_74 : List (Nat × List Nat × Nat × Nat) := [(m_54, s_54, 7, g_54), (m_55, s_55, 7, g_55), (m_56, s_56, 7, g_56), (m_57, s_57, 7, g_57), (m_58, s_58, 7, g_58), (m_59, s_59, 7, g_59), (m_61, s_61, 7, g_61), (m_62, s_62, 7, g_62)]
theorem kn_74 : KnownBin bds_74 := by
  intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_54
  · exact lb_55
  · exact lb_56
  · exact lb_57
  · exact lb_58
  · exact lb_59
  · exact lb_61
  · exact lb_62
theorem sub_74 : ∀ b ∈ bds_74, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_74 : ∀ b ∈ bds_74, canon b.1 g_74 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81 0x1e3f78cdd3f74ced2f94ae527b48dc3f70cec2f90ae427b08fc1fd06f417f04c01f 6 63 5 31 10 1023 14 16383
def f_74 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_74 : dagCheckRootsV4 m_74 g_74 ep_74 1 bds_74 (dagTraceF m_74 s_74 9 f_74) (cur_74 0) s_74 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74 : treeBlockF 0 1 (dagCheckNodeV4 m_74 g_74 ep_74 bds_74 1 (dagTraceF m_74 s_74 9 f_74) cur_74) = true := by decide +kernel
theorem nc_74 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_74 g_74 ep_74 bds_74 1 (dagTraceF m_74 s_74 9 f_74) cur_74) i = true := fun _ h1 h2 => treeBlockF_at nb_74 h1 h2
theorem lb_74 : LowerBin m_74 s_74 g_74 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_74 kn_74 sub_74 gl_74 rc_74 nc_74

def g_75 : Nat := 0x11105370117177f
def ep_75 : Nat := 0x6124800000426000016680010003200160068010005040106060801110032011212200111050401141440
theorem epk_75 : ep_75 = edgePack fullMask g_75 := by decide +kernel
def bds_75 : List (Nat × List Nat × Nat × Nat) := [(m_70, s_70, 10, g_70), (m_71, s_71, 10, g_71), (m_74, s_74, 10, g_74), (m_68, s_68, 9, g_68), (m_66, s_66, 9, g_66), (m_69, s_69, 8, g_69), (m_72, s_72, 8, g_72), (m_73, s_73, 8, g_73), (m_67, s_67, 8, g_67)]
theorem kn_75 : KnownBin bds_75 := by
  intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_70
  · exact lb_71
  · exact lb_74
  · exact lb_68
  · exact lb_66
  · exact lb_69
  · exact lb_72
  · exact lb_73
  · exact lb_67
theorem sub_75 : ∀ b ∈ bds_75, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_75 : ∀ b ∈ bds_75, canon b.1 g_75 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_75 : Nat → List (Nat × Nat) := unpackCursorV4 0x40f593a8fd2ae86f4058001 0x3d6f3d6d3d6b4d6a3d673d663d653c6f3c6e3c6d3c5f3c5e4c5d496f496b49674963395f395b39573953594f594d594b794959476945594359414d6f4d6e6d6d3c6f4c6b3c674c633c5f3c5d6c5b5c593c573c556c535c51496b496a49694967496649636961495749564955694f394b394769433d6f4d6b3d674d634a6f6a6d4a6b4a6a4a674a664a656a5f3a5b3a577a53496f496e696d795f595e395b395a3957395679535952492f492e492d3d6f3d6b3d673d635c6f8c6e4c6b4c6a4c674c665c635c623c5f3c5e5c5d696f496b49676963395b395a395939573956395359513947394639453d6f3d6b3d673d636a6f4a6b4a677a633a5f5a5d3a5b3a5a3a573a563a55596f896e496b496a4967496659635962395f395e595d392f392e392d3c5f4c5b3c575453415f495b49573153214f394b39471143003f 13 8191 5 31 11 2047 16 65535
def f_75 : Nat → Nat × Nat := unpackForestF 0xc5395f95394f94303f 1 11
set_option maxHeartbeats 0 in
theorem rc_75 : dagCheckRootsV4 fullMask g_75 ep_75 6 bds_75 (dagTraceF fullMask rootStock 11 f_75) (cur_75 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_75 : treeBlockF 0 6 (dagCheckNodeV4 fullMask g_75 ep_75 bds_75 6 (dagTraceF fullMask rootStock 11 f_75) cur_75) = true := by decide +kernel
theorem nc_75 : ∀ i, 0 ≤ i → i < 6 → (dagCheckNodeV4 fullMask g_75 ep_75 bds_75 6 (dagTraceF fullMask rootStock 11 f_75) cur_75) i = true := fun _ h1 h2 => treeBlockF_at nb_75 h1 h2
theorem lb_75 : LowerBin fullMask rootStock g_75 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_75 kn_75 sub_75 gl_75 rc_75 nc_75

def wg : List Gate := [⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [17, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4277074632 * 2 ^ 32 + 4276676736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4277074632 * 2 ^ 32 + 4276676736)) (13 - 1) := by
  rw [show canon fullMask (4277074632 * 2 ^ 32 + 4276676736) = g_75 by decide]
  exact lb_75

end PEqualNP.Outside.L_meta_92597

theorem PEqualNP.Outside.L_meta_92597 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277074632 * 2 ^ 32 + 4276676736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277074632 * 2 ^ 32 + 4276676736) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92597.table2_from_lowerBin (4277074632 * 2 ^ 32 + 4276676736) 13 PEqualNP.Outside.L_meta_92597.root_lb PEqualNP.Outside.L_meta_92597.wg 18 rfl PEqualNP.Outside.L_meta_92597.wfits PEqualNP.Outside.L_meta_92597.weval
