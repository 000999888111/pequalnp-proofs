import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92563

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
      (Bool.rec true (knownClosesF bounds st) (dagPartF st.2.1 goal (Nat.xor mask goal)))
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
  rw [hsp, hkt, hdp, knownClosesF_eq hgoals st, knownCloses_sound hknown hsub nd hk hlive]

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
theorem certRange {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := fun _ hl hh => treeBlockF_at h hl hh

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

def m_1 : Nat := 0x404040404040404
def s_1 : List Nat := [0x4000400040004, 0x40400000404, 0x4040404]
def g_1 : Nat := 0x400040404
def ep_1 : Nat := 0x4040000000004000004000000000400040000000000000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x404040404040404 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x404040404040404 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x1010101010101010
def s_2 : List Nat := [0x10001000100010, 0x101000001010, 0x10101010]
def g_2 : Nat := 0x1000101010
def ep_2 : Nat := 0x10100000000010000010000000001000100000000000000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x1010101010101010 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x1010101010101010 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x22002200220022
def s_3 : List Nat := [0x2000200020002, 0x2200000022, 0x220022]
def g_3 : Nat := 0x200020022
def ep_3 : Nat := 0x2002000000002000000200000000000000000000000020002000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x22002200220022 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x22002200220022 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x44004400440044
def s_4 : List Nat := [0x4000400040004, 0x4400000044, 0x440044]
def g_4 : Nat := 0x400040044
def ep_4 : Nat := 0x4004000000004000000400000000000000000000000040004000000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x44004400440044 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x44004400440044 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x50005000500050
def s_5 : List Nat := [0x10001000100010, 0x5000000050, 0x500050]
def g_5 : Nat := 0x1000100050
def ep_5 : Nat := 0x10004000000010000000400000000000000000000000000000000000000010001000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x50005000500050 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x50005000500050 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x30003000300030
def s_6 : List Nat := [0x10001000100010, 0x3000000030, 0x300030]
def g_6 : Nat := 0x1000100030
def ep_6 : Nat := 0x10002000000010000000200000000000000000000000000000000000000000000000000000001000100000
theorem epk_6 : ep_6 = edgePack 0x30003000300030 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x30003000300030 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x222200002222
def s_7 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_7 : Nat := 0x200000222
def ep_7 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x222200002222 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x444400004444
def s_8 : List Nat := [0x40400000404, 0x4400000044, 0x4444]
def g_8 : Nat := 0x400000444
def ep_8 : Nat := 0x44000000000000000000000000400000040000000040000040000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x444400004444 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x444400004444 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x505000005050
def s_9 : List Nat := [0x101000001010, 0x5000000050, 0x5050]
def g_9 : Nat := 0x1000001050
def ep_9 : Nat := 0x104000000000000000000000001000000040000000000000000000000010000010000000000000000000
theorem epk_9 : ep_9 = edgePack 0x505000005050 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0x505000005050 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0x303000003030
def s_10 : List Nat := [0x101000001010, 0x3000000030, 0x3030]
def g_10 : Nat := 0x1000001030
def ep_10 : Nat := 0x102000000000000000000000001000000020000000000000000000000000000000000000001000001000
theorem epk_10 : ep_10 = edgePack 0x303000003030 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0x303000003030 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0x550000005500
def s_11 : List Nat := [0x110000001100, 0x50000000500, 0x5500]
def g_11 : Nat := 0x10000001500
def ep_11 : Nat := 0x140000000000000000000000000000000000000001000000040000000100000010000000000000000000
theorem epk_11 : ep_11 = edgePack 0x550000005500 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0x550000005500 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0x55000000550000
def s_12 : List Nat := [0x11000000110000, 0x5000000050000, 0x550000]
def g_12 : Nat := 0x1000000150000
def ep_12 : Nat := 0x14000000000000000000000000000000000000000100000004000000010000001000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x55000000550000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0x55000000550000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0x330000003300
def s_13 : List Nat := [0x110000001100, 0x30000000300, 0x3300]
def g_13 : Nat := 0x10000001300
def ep_13 : Nat := 0x120000000000000000000000000000000000000001000000020000000000000000000000010000001000
theorem epk_13 : ep_13 = edgePack 0x330000003300 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0x330000003300 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0x33000000330000
def s_14 : List Nat := [0x11000000110000, 0x3000000030000, 0x330000]
def g_14 : Nat := 0x1000000130000
def ep_14 : Nat := 0x12000000000000000000000000000000000000000100000002000000000000000000000001000000100000
theorem epk_14 : ep_14 = edgePack 0x33000000330000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0x33000000330000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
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

def m_15 : Nat := 0xf0000000f0
def s_15 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_15 : Nat := 0x1000000070
def ep_15 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_15 : ep_15 = edgePack 0xf0000000f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xf0000000f00
def s_16 : List Nat := [0x50000000500, 0x30000000300, 0xf00]
def g_16 : Nat := 0x10000000700
def ep_16 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400
theorem epk_16 : ep_16 = edgePack 0xf0000000f00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xf0000000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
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

def m_17 : Nat := 0xf0000000f0000
def s_17 : List Nat := [0x5000000050000, 0x3000000030000, 0xf0000]
def g_17 : Nat := 0x1000000070000
def ep_17 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040000
theorem epk_17 : ep_17 = edgePack 0xf0000000f0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xf0000000f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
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

def m_18 : Nat := 0x22222222
def s_18 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_18 : Nat := 0x20222
def ep_18 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x22222222 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0x44444444
def s_19 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_19 : Nat := 0x40444
def ep_19 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_19 : ep_19 = edgePack 0x44444444 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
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

def m_20 : Nat := 0x50505050
def s_20 : List Nat := [0x10101010, 0x500050, 0x5050]
def g_20 : Nat := 0x101050
def ep_20 : Nat := 0x10400000000000100040000000000000000000000000001010000000000000000000
theorem epk_20 : ep_20 = edgePack 0x50505050 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0x50505050 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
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

def m_21 : Nat := 0x30303030
def s_21 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_21 : Nat := 0x101030
def ep_21 : Nat := 0x10200000000000100020000000000000000000000000000000000000000000101000
theorem epk_21 : ep_21 = edgePack 0x30303030 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0x30303030 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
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

def m_22 : Nat := 0x55005500
def s_22 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_22 : Nat := 0x1001500
def ep_22 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
theorem epk_22 : ep_22 = edgePack 0x55005500 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0x55005500 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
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

def m_23 : Nat := 0x55005500000000
def s_23 : List Nat := [0x11001100000000, 0x5000500000000, 0x5500000000]
def g_23 : Nat := 0x1001500000000
def ep_23 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000000000
theorem epk_23 : ep_23 = edgePack 0x55005500000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0x55005500000000 &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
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

def m_24 : Nat := 0x33003300
def s_24 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_24 : Nat := 0x1001300
def ep_24 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
theorem epk_24 : ep_24 = edgePack 0x33003300 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0x33003300 &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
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

def m_25 : Nat := 0x33003300000000
def s_25 : List Nat := [0x11001100000000, 0x3000300000000, 0x3300000000]
def g_25 : Nat := 0x1001300000000
def ep_25 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000000000
theorem epk_25 : ep_25 = edgePack 0x33003300000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_25 : KnownBin bds_25 := by intro b hb; simp [bds_25] at hb
theorem sub_25 : ∀ b ∈ bds_25, 0x33003300000000 &&& b.1 = b.1 := by intro b hb; simp [bds_25] at hb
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

def m_26 : Nat := 0xf000f0
def s_26 : List Nat := [0x500050, 0x300030, 0xf0]
def g_26 : Nat := 0x100070
def ep_26 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_26 : ep_26 = edgePack 0xf000f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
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

def m_27 : Nat := 0xf000f00000000
def s_27 : List Nat := [0x5000500000000, 0x3000300000000, 0xf00000000]
def g_27 : Nat := 0x1000700000000
def ep_27 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400000000
theorem epk_27 : ep_27 = edgePack 0xf000f00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_27 : KnownBin bds_27 := by intro b hb; simp [bds_27] at hb
theorem sub_27 : ∀ b ∈ bds_27, 0xf000f00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_27] at hb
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

def m_28 : Nat := 0x55550000
def s_28 : List Nat := [0x11110000, 0x5050000, 0x550000]
def g_28 : Nat := 0x1150000
def ep_28 : Nat := 0x140000000000000104000000000000011000000000000000000000
theorem epk_28 : ep_28 = edgePack 0x55550000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_28 : KnownBin bds_28 := by intro b hb; simp [bds_28] at hb
theorem sub_28 : ∀ b ∈ bds_28, 0x55550000 &&& b.1 = b.1 := by intro b hb; simp [bds_28] at hb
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

def m_29 : Nat := 0x555500000000
def s_29 : List Nat := [0x111100000000, 0x50500000000, 0x5500000000]
def g_29 : Nat := 0x11500000000
def ep_29 : Nat := 0x1400000000000001040000000000000110000000000000000000000000
theorem epk_29 : ep_29 = edgePack 0x555500000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_29 : KnownBin bds_29 := by intro b hb; simp [bds_29] at hb
theorem sub_29 : ∀ b ∈ bds_29, 0x555500000000 &&& b.1 = b.1 := by intro b hb; simp [bds_29] at hb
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

def m_30 : Nat := 0x33330000
def s_30 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_30 : Nat := 0x1130000
def ep_30 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_30 : ep_30 = edgePack 0x33330000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_30 : KnownBin bds_30 := by intro b hb; simp [bds_30] at hb
theorem sub_30 : ∀ b ∈ bds_30, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_30] at hb
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_30] at hb
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_30 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 1 bds_30 (dagTraceF m_30 s_30 3 f_30) (cur_30 0) s_30 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 1 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 3 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 1 (dagTraceF m_30 s_30 3 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x333300000000
def s_31 : List Nat := [0x111100000000, 0x30300000000, 0x3300000000]
def g_31 : Nat := 0x11300000000
def ep_31 : Nat := 0x1200000000000001020000000000000000000000000000011000000000
theorem epk_31 : ep_31 = edgePack 0x333300000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_31 : KnownBin bds_31 := by intro b hb; simp [bds_31] at hb
theorem sub_31 : ∀ b ∈ bds_31, 0x333300000000 &&& b.1 = b.1 := by intro b hb; simp [bds_31] at hb
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_31] at hb
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_31 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 1 bds_31 (dagTraceF m_31 s_31 3 f_31) (cur_31 0) s_31 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 1 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 3 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 1 (dagTraceF m_31 s_31 3 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0
def s_32 : List Nat := [0x5050, 0x3030, 0xf0]
def g_32 : Nat := 0x1070
def ep_32 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_32 : ep_32 = edgePack 0xf0f0 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_32 : KnownBin bds_32 := by intro b hb; simp [bds_32] at hb
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_32] at hb
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_32] at hb
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_32 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 1 bds_32 (dagTraceF m_32 s_32 3 f_32) (cur_32 0) s_32 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 1 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 3 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 3 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f00000000
def s_33 : List Nat := [0x50500000000, 0x30300000000, 0xf00000000]
def g_33 : Nat := 0x10700000000
def ep_33 : Nat := 0x600000000000000000000000000000102000000000000010400000000
theorem epk_33 : ep_33 = edgePack 0xf0f00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_33 : KnownBin bds_33 := by intro b hb; simp [bds_33] at hb
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_33] at hb
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_33] at hb
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_33 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 1 bds_33 (dagTraceF m_33 s_33 3 f_33) (cur_33 0) s_33 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 1 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 3 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1 (dagTraceF m_33 s_33 3 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00
def s_34 : List Nat := [0x5500, 0x3300, 0xf00]
def g_34 : Nat := 0x1700
def ep_34 : Nat := 0x60000000000000012000000000000001400
theorem epk_34 : ep_34 = edgePack 0xff00 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_34 : KnownBin bds_34 := by intro b hb; simp [bds_34] at hb
theorem sub_34 : ∀ b ∈ bds_34, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_34] at hb
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_34] at hb
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_34 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 1 bds_34 (dagTraceF m_34 s_34 3 f_34) (cur_34 0) s_34 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 1 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1 (dagTraceF m_34 s_34 3 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1 (dagTraceF m_34 s_34 3 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff0000
def s_35 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_35 : Nat := 0x170000
def ep_35 : Nat := 0x6000000000000001200000000000000140000
theorem epk_35 : ep_35 = edgePack 0xff0000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_35 : KnownBin bds_35 := by intro b hb; simp [bds_35] at hb
theorem sub_35 : ∀ b ∈ bds_35, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_35] at hb
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_35] at hb
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_35 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 1 bds_35 (dagTraceF m_35 s_35 3 f_35) (cur_35 0) s_35 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 1 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1 (dagTraceF m_35 s_35 3 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1 (dagTraceF m_35 s_35 3 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00000000
def s_36 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_36 : Nat := 0x1700000000
def ep_36 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_36 : ep_36 = edgePack 0xff00000000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_36 : KnownBin bds_36 := by intro b hb; simp [bds_36] at hb
theorem sub_36 : ∀ b ∈ bds_36, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_36] at hb
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_36] at hb
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_36 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 1 bds_36 (dagTraceF m_36 s_36 3 f_36) (cur_36 0) s_36 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 1 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1 (dagTraceF m_36 s_36 3 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 1 (dagTraceF m_36 s_36 3 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0x1111111111111111
def s_37 : List Nat := [0x101010101010101, 0x11001100110011, 0x111100001111, 0x11111111]
def g_37 : Nat := 0x101011101111111
def ep_37 : Nat := 0x10100000000010000010000000001000100000010101000100000000000000000000000000000000000000
theorem epk_37 : ep_37 = edgePack 0x1111111111111111 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_37 : ∀ b ∈ bds_37, 0x1111111111111111 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0x2222222222222222
def s_38 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_38 : Nat := 0x200020222
def ep_38 : Nat := 0x2022000000002000002200000000200020020000000020002020000000000000000000000000000000000
theorem epk_38 : ep_38 = edgePack 0x2222222222222222 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3), (m_7, s_7, 4, g_7), (m_18, s_18, 4, g_18)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_3
  · exact lb_7
  · exact lb_18
theorem sub_38 : ∀ b ∈ bds_38, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_38_1 (Nat.sub p 32)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 43 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
abbrev check_38 := dagCheckNodeV4 m_38 g_38 ep_38 bds_38 43 (dagTraceF m_38 s_38 6 f_38) cur_38
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 43 check_38 = true := by decide +kernel
theorem nc_38 : ∀ j, 0 ≤ j → j < 43 → check_38 j = true := (certRange nb_38_0)
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0x4444444444444444
def s_39 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_39 : Nat := 0x400040444
def ep_39 : Nat := 0x4044000000004000004400000000400040040000000040004040000000000000000000000000000000000
theorem epk_39 : ep_39 = edgePack 0x4444444444444444 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8), (m_19, s_19, 4, g_19)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_4
  · exact lb_8
  · exact lb_19
theorem sub_39 : ∀ b ∈ bds_39, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_39_1 (Nat.sub p 32)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 43 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
abbrev check_39 := dagCheckNodeV4 m_39 g_39 ep_39 bds_39 43 (dagTraceF m_39 s_39 6 f_39) cur_39
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 43 check_39 = true := by decide +kernel
theorem nc_39 : ∀ j, 0 ≤ j → j < 43 → check_39 j = true := (certRange nb_39_0)
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x505050505050505
def s_40 : List Nat := [0x101010101010101, 0x5000500050005, 0x50500000505, 0x5050505]
def g_40 : Nat := 0x101010501050505
def ep_40 : Nat := 0x4040000000004000004000000000400040000000000000000000001010100010000000000000000000000
theorem epk_40 : ep_40 = edgePack 0x505050505050505 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_40 : ∀ b ∈ bds_40, 0x505050505050505 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := fun _ => []
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0x5050505050505050
def s_41 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_41 : Nat := 0x1000101050
def ep_41 : Nat := 0x10104000000010000010400000001000100040000000000000000000000010001010000000000000000000
theorem epk_41 : ep_41 = edgePack 0x5050505050505050 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_9, s_9, 4, g_9), (m_20, s_20, 4, g_20)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_5
  · exact lb_9
  · exact lb_20
theorem sub_41 : ∀ b ∈ bds_41, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_41_1 (Nat.sub p 32)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 43 bds_41 (dagTraceF m_41 s_41 6 f_41) (cur_41 0) s_41 6 = true := by decide +kernel
abbrev check_41 := dagCheckNodeV4 m_41 g_41 ep_41 bds_41 43 (dagTraceF m_41 s_41 6 f_41) cur_41
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 43 check_41 = true := by decide +kernel
theorem nc_41 : ∀ j, 0 ≤ j → j < 43 → check_41 j = true := (certRange nb_41_0)
theorem lb_41 : LowerBin m_41 s_41 g_41 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0x303030303030303
def s_42 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_42 : Nat := 0x101010301030303
def ep_42 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_42 : ep_42 = edgePack 0x303030303030303 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_42 : ∀ b ∈ bds_42, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := fun _ => []
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 4 f_42) (cur_42 0) s_42 4 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 4 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0x3030303030303030
def s_43 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_43 : Nat := 0x1000101030
def ep_43 : Nat := 0x10102000000010000010200000001000100020000000000000000000000000000000000000001000101000
theorem epk_43 : ep_43 = edgePack 0x3030303030303030 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_10, s_10, 4, g_10), (m_21, s_21, 4, g_21)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_6
  · exact lb_10
  · exact lb_21
theorem sub_43 : ∀ b ∈ bds_43, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_43_1 (Nat.sub p 32)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 43 bds_43 (dagTraceF m_43 s_43 6 f_43) (cur_43 0) s_43 6 = true := by decide +kernel
abbrev check_43 := dagCheckNodeV4 m_43 g_43 ep_43 bds_43 43 (dagTraceF m_43 s_43 6 f_43) cur_43
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 43 check_43 = true := by decide +kernel
theorem nc_43 : ∀ j, 0 ≤ j → j < 43 → check_43 j = true := (certRange nb_43_0)
theorem lb_43 : LowerBin m_43 s_43 g_43 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0x55005500550055
def s_44 : List Nat := [0x11001100110011, 0x5000500050005, 0x5500000055, 0x550055]
def g_44 : Nat := 0x1001500150055
def ep_44 : Nat := 0x14004000000014000000400000000000000000000100040004000000010010001000000000000000000000
theorem epk_44 : ep_44 = edgePack 0x55005500550055 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_12, s_12, 4, g_12), (m_23, s_23, 4, g_23)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_12
  · exact lb_23
theorem sub_44 : ∀ b ∈ bds_44, 0x55005500550055 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_44_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_44_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_44 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_44_1 (Nat.sub p 32)) (cc_44_0 p) (Nat.blt p 32)
def f_44 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 43 bds_44 (dagTraceF m_44 s_44 6 f_44) (cur_44 0) s_44 6 = true := by decide +kernel
abbrev check_44 := dagCheckNodeV4 m_44 g_44 ep_44 bds_44 43 (dagTraceF m_44 s_44 6 f_44) cur_44
set_option maxHeartbeats 0 in
theorem nb_44_0 : treeBlockF 0 43 check_44 = true := by decide +kernel
theorem nc_44 : ∀ j, 0 ≤ j → j < 43 → check_44 j = true := (certRange nb_44_0)
theorem lb_44 : LowerBin m_44 s_44 g_44 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xaa00aa00aa00aa
def s_45 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_45 : Nat := 0x200020022
def ep_45 : Nat := 0x2002000000002000000200000000000000000000000020002000000000002000200220000000000000000
theorem epk_45 : ep_45 = edgePack 0xaa00aa00aa00aa g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_45 : ∀ b ∈ bds_45, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := fun _ => []
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 4 f_45) (cur_45 0) s_45 4 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 4 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0x5500550055005500
def s_46 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_46 : Nat := 0x100010001001500
def ep_46 : Nat := 0x140000000000000014000000000000000000010001000100040001000100010010000000000000000000
theorem epk_46 : ep_46 = edgePack 0x5500550055005500 g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_22, s_22, 4, g_22)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_22
theorem sub_46 : ∀ b ∈ bds_46, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := fun _ => []
def f_46 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 0 bds_46 (dagTraceF m_46 s_46 4 f_46) (cur_46 0) s_46 4 = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_46 g_46 ep_46 bds_46 0 (dagTraceF m_46 s_46 4 f_46) cur_46 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_46 : LowerBin m_46 s_46 g_46 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0x33003300330033
def s_47 : List Nat := [0x11001100110011, 0x3000300030003, 0x3300000033, 0x330033]
def g_47 : Nat := 0x1001300130033
def ep_47 : Nat := 0x12002000000012000000200000000000000000000100020002000000000000000000000001001000100000
theorem epk_47 : ep_47 = edgePack 0x33003300330033 g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_14, s_14, 4, g_14), (m_25, s_25, 4, g_25)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_6
  · exact lb_14
  · exact lb_25
theorem sub_47 : ∀ b ∈ bds_47, 0x33003300330033 &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_47_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_47_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_47 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_47_1 (Nat.sub p 32)) (cc_47_0 p) (Nat.blt p 32)
def f_47 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 43 bds_47 (dagTraceF m_47 s_47 6 f_47) (cur_47 0) s_47 6 = true := by decide +kernel
abbrev check_47 := dagCheckNodeV4 m_47 g_47 ep_47 bds_47 43 (dagTraceF m_47 s_47 6 f_47) cur_47
set_option maxHeartbeats 0 in
theorem nb_47_0 : treeBlockF 0 43 check_47 = true := by decide +kernel
theorem nc_47 : ∀ j, 0 ≤ j → j < 43 → check_47 j = true := (certRange nb_47_0)
theorem lb_47 : LowerBin m_47 s_47 g_47 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xcc00cc00cc00cc
def s_48 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_48 : Nat := 0x400040044
def ep_48 : Nat := 0x4004000000004000000400000000000000000000000040004000000000000000000000000000400040044
theorem epk_48 : ep_48 = edgePack 0xcc00cc00cc00cc g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_48 : ∀ b ∈ bds_48, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 4 f_48) (cur_48 0) s_48 4 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 4 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0x3300330033003300
def s_49 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_49 : Nat := 0x100010001001300
def ep_49 : Nat := 0x120000000000000012000000000000000000010001000100020000000000000000000100010001001000
theorem epk_49 : ep_49 = edgePack 0x3300330033003300 g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13), (m_24, s_24, 4, g_24)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_13
  · exact lb_24
theorem sub_49 : ∀ b ∈ bds_49, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := fun _ => []
def f_49 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 0 bds_49 (dagTraceF m_49 s_49 4 f_49) (cur_49 0) s_49 4 = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_49 g_49 ep_49 bds_49 0 (dagTraceF m_49 s_49 4 f_49) cur_49 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_49 : LowerBin m_49 s_49 g_49 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xf000f000f000f
def s_50 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_50 : Nat := 0x1000700070007
def ep_50 : Nat := 0x6000000000006000000000000000000000000000000000000000000010002000200020001000400040004
theorem epk_50 : ep_50 = edgePack 0xf000f000f000f g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 4, g_17), (m_27, s_27, 4, g_27)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_17
  · exact lb_27
theorem sub_50 : ∀ b ∈ bds_50, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := fun _ => []
def f_50 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 0 bds_50 (dagTraceF m_50 s_50 4 f_50) (cur_50 0) s_50 4 = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_50 g_50 ep_50 bds_50 0 (dagTraceF m_50 s_50 4 f_50) cur_50 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_50 : LowerBin m_50 s_50 g_50 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xf000f000f000f0
def s_51 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_51 : Nat := 0x1000100070
def ep_51 : Nat := 0x10006000000010000000600000000000000000000000000000000000000010001000200000001000100040
theorem epk_51 : ep_51 = edgePack 0xf000f000f000f0 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_15, s_15, 4, g_15), (m_26, s_26, 4, g_26)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_15
  · exact lb_26
theorem sub_51 : ∀ b ∈ bds_51, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_51_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_51_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_51 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_51_1 (Nat.sub p 32)) (cc_51_0 p) (Nat.blt p 32)
def f_51 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 43 bds_51 (dagTraceF m_51 s_51 6 f_51) (cur_51 0) s_51 6 = true := by decide +kernel
abbrev check_51 := dagCheckNodeV4 m_51 g_51 ep_51 bds_51 43 (dagTraceF m_51 s_51 6 f_51) cur_51
set_option maxHeartbeats 0 in
theorem nb_51_0 : treeBlockF 0 43 check_51 = true := by decide +kernel
theorem nc_51 : ∀ j, 0 ≤ j → j < 43 → check_51 j = true := (certRange nb_51_0)
theorem lb_51 : LowerBin m_51 s_51 g_51 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0x555500005555
def s_52 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_52 : Nat := 0x11500001555
def ep_52 : Nat := 0x144000000000000000000000001400000040000001040000040000000110000010000000000000000000
theorem epk_52 : ep_52 = edgePack 0x555500005555 g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11), (m_29, s_29, 4, g_29)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_11
  · exact lb_29
theorem sub_52 : ∀ b ∈ bds_52, 0x555500005555 &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_52_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_52_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_52 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_52_1 (Nat.sub p 32)) (cc_52_0 p) (Nat.blt p 32)
def f_52 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 43 bds_52 (dagTraceF m_52 s_52 6 f_52) (cur_52 0) s_52 6 = true := by decide +kernel
abbrev check_52 := dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52
set_option maxHeartbeats 0 in
theorem nb_52_0 : treeBlockF 0 43 check_52 = true := by decide +kernel
theorem nc_52 : ∀ j, 0 ≤ j → j < 43 → check_52 j = true := (certRange nb_52_0)
theorem lb_52 : LowerBin m_52 s_52 g_52 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xaaaa0000aaaa
def s_53 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_53 : Nat := 0x200000222
def ep_53 : Nat := 0x22000000000000000000000000200000020000000020000020000000002000002220000000000000000
theorem epk_53 : ep_53 = edgePack 0xaaaa0000aaaa g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_53 : ∀ b ∈ bds_53, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_53 : Nat → List (Nat × Nat) := fun _ => []
def f_53 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 0 bds_53 (dagTraceF m_53 s_53 4 f_53) (cur_53 0) s_53 4 = true := by decide +kernel
theorem nc_53 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_53 g_53 ep_53 bds_53 0 (dagTraceF m_53 s_53 4 f_53) cur_53 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_53 : LowerBin m_53 s_53 g_53 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0x5555000055550000
def s_54 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_54 : Nat := 0x101000001150000
def ep_54 : Nat := 0x14000000000000000000000000000000140000010100000104000001010000011000000000000000000000
theorem epk_54 : ep_54 = edgePack 0x5555000055550000 g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12), (m_28, s_28, 4, g_28)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_12
  · exact lb_28
theorem sub_54 : ∀ b ∈ bds_54, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_54 : Nat → List (Nat × Nat) := fun _ => []
def f_54 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 m_54 g_54 ep_54 0 bds_54 (dagTraceF m_54 s_54 4 f_54) (cur_54 0) s_54 4 = true := by decide +kernel
theorem nc_54 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_54 g_54 ep_54 bds_54 0 (dagTraceF m_54 s_54 4 f_54) cur_54 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_54 : LowerBin m_54 s_54 g_54 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def m_55 : Nat := 0x333300003333
def s_55 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_55 : Nat := 0x11300001333
def ep_55 : Nat := 0x122000000000000000000000001200000020000001020000020000000000000000000000011000001000
theorem epk_55 : ep_55 = edgePack 0x333300003333 g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10), (m_13, s_13, 4, g_13), (m_31, s_31, 4, g_31)]
theorem kn_55 : KnownBin bds_55 := by
  intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_10
  · exact lb_13
  · exact lb_31
theorem sub_55 : ∀ b ∈ bds_55, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_55_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_55_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_55 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_55_1 (Nat.sub p 32)) (cc_55_0 p) (Nat.blt p 32)
def f_55 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 43 bds_55 (dagTraceF m_55 s_55 6 f_55) (cur_55 0) s_55 6 = true := by decide +kernel
abbrev check_55 := dagCheckNodeV4 m_55 g_55 ep_55 bds_55 43 (dagTraceF m_55 s_55 6 f_55) cur_55
set_option maxHeartbeats 0 in
theorem nb_55_0 : treeBlockF 0 43 check_55 = true := by decide +kernel
theorem nc_55 : ∀ j, 0 ≤ j → j < 43 → check_55 j = true := (certRange nb_55_0)
theorem lb_55 : LowerBin m_55 s_55 g_55 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0xcccc0000cccc
def s_56 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_56 : Nat := 0x400000444
def ep_56 : Nat := 0x44000000000000000000000000400000040000000040000040000000000000000000000000400000444
theorem epk_56 : ep_56 = edgePack 0xcccc0000cccc g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_56 : ∀ b ∈ bds_56, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_56 : Nat → List (Nat × Nat) := fun _ => []
def f_56 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 0 bds_56 (dagTraceF m_56 s_56 4 f_56) (cur_56 0) s_56 4 = true := by decide +kernel
theorem nc_56 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_56 g_56 ep_56 bds_56 0 (dagTraceF m_56 s_56 4 f_56) cur_56 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_56 : LowerBin m_56 s_56 g_56 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0x3333000033330000
def s_57 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_57 : Nat := 0x101000001130000
def ep_57 : Nat := 0x12000000000000000000000000000000120000010100000102000000000000000000000101000001100000
theorem epk_57 : ep_57 = edgePack 0x3333000033330000 g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14), (m_30, s_30, 4, g_30)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_14
  · exact lb_30
theorem sub_57 : ∀ b ∈ bds_57, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_57 : Nat → List (Nat × Nat) := fun _ => []
def f_57 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_57 : dagCheckRootsV4 m_57 g_57 ep_57 0 bds_57 (dagTraceF m_57 s_57 4 f_57) (cur_57 0) s_57 4 = true := by decide +kernel
theorem nc_57 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_57 g_57 ep_57 bds_57 0 (dagTraceF m_57 s_57 4 f_57) cur_57 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_57 : LowerBin m_57 s_57 g_57 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_57 kn_57 sub_57 gl_57 rc_57 nc_57

def m_58 : Nat := 0xf0f00000f0f
def s_58 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_58 : Nat := 0x10700000707
def ep_58 : Nat := 0x60000000000000000000000000600000000000000000000000000000102000002020000010400000404
theorem epk_58 : ep_58 = edgePack 0xf0f00000f0f g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16), (m_33, s_33, 4, g_33)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_16
  · exact lb_33
theorem sub_58 : ∀ b ∈ bds_58, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_58 : Nat → List (Nat × Nat) := fun _ => []
def f_58 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 m_58 g_58 ep_58 0 bds_58 (dagTraceF m_58 s_58 4 f_58) (cur_58 0) s_58 4 = true := by decide +kernel
theorem nc_58 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_58 g_58 ep_58 bds_58 0 (dagTraceF m_58 s_58 4 f_58) cur_58 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_58 : LowerBin m_58 s_58 g_58 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def m_59 : Nat := 0xf0f00000f0f0
def s_59 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_59 : Nat := 0x1000001070
def ep_59 : Nat := 0x106000000000000000000000001000000060000000000000000000000010000010200000001000001040
theorem epk_59 : ep_59 = edgePack 0xf0f00000f0f0 g_59 := by decide +kernel
def bds_59 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_10, s_10, 4, g_10), (m_15, s_15, 4, g_15), (m_32, s_32, 4, g_32)]
theorem kn_59 : KnownBin bds_59 := by
  intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_15
  · exact lb_32
theorem sub_59 : ∀ b ∈ bds_59, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_59 : ∀ b ∈ bds_59, canon b.1 g_59 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_59_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_59_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_59 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_59_1 (Nat.sub p 32)) (cc_59_0 p) (Nat.blt p 32)
def f_59 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_59 : dagCheckRootsV4 m_59 g_59 ep_59 43 bds_59 (dagTraceF m_59 s_59 6 f_59) (cur_59 0) s_59 6 = true := by decide +kernel
abbrev check_59 := dagCheckNodeV4 m_59 g_59 ep_59 bds_59 43 (dagTraceF m_59 s_59 6 f_59) cur_59
set_option maxHeartbeats 0 in
theorem nb_59_0 : treeBlockF 0 43 check_59 = true := by decide +kernel
theorem nc_59 : ∀ j, 0 ≤ j → j < 43 → check_59 j = true := (certRange nb_59_0)
theorem lb_59 : LowerBin m_59 s_59 g_59 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_59 kn_59 sub_59 gl_59 rc_59 nc_59

def m_60 : Nat := 0xff000000ff
def s_60 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_60 : Nat := 0x1700000077
def ep_60 : Nat := 0x6000000000000000000000000000000000000000060000000000000012000000220000001400000044
theorem epk_60 : ep_60 = edgePack 0xff000000ff g_60 := by decide +kernel
def bds_60 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15), (m_36, s_36, 4, g_36)]
theorem kn_60 : KnownBin bds_60 := by
  intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_15
  · exact lb_36
theorem sub_60 : ∀ b ∈ bds_60, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_60 : ∀ b ∈ bds_60, canon b.1 g_60 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_60 : Nat → List (Nat × Nat) := fun _ => []
def f_60 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_60 : dagCheckRootsV4 m_60 g_60 ep_60 0 bds_60 (dagTraceF m_60 s_60 4 f_60) (cur_60 0) s_60 4 = true := by decide +kernel
theorem nc_60 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_60 g_60 ep_60 bds_60 0 (dagTraceF m_60 s_60 4 f_60) cur_60 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_60 : LowerBin m_60 s_60 g_60 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_60 kn_60 sub_60 gl_60 rc_60 nc_60

def m_61 : Nat := 0xff000000ff00
def s_61 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_61 : Nat := 0x10000001700
def ep_61 : Nat := 0x160000000000000000000000000000000000000001000000060000000100000012000000010000001400
theorem epk_61 : ep_61 = edgePack 0xff000000ff00 g_61 := by decide +kernel
def bds_61 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13), (m_16, s_16, 4, g_16), (m_34, s_34, 4, g_34)]
theorem kn_61 : KnownBin bds_61 := by
  intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_16
  · exact lb_34
theorem sub_61 : ∀ b ∈ bds_61, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_61 : ∀ b ∈ bds_61, canon b.1 g_61 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_61_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_61_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_61 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_61_1 (Nat.sub p 32)) (cc_61_0 p) (Nat.blt p 32)
def f_61 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_61 : dagCheckRootsV4 m_61 g_61 ep_61 43 bds_61 (dagTraceF m_61 s_61 6 f_61) (cur_61 0) s_61 6 = true := by decide +kernel
abbrev check_61 := dagCheckNodeV4 m_61 g_61 ep_61 bds_61 43 (dagTraceF m_61 s_61 6 f_61) cur_61
set_option maxHeartbeats 0 in
theorem nb_61_0 : treeBlockF 0 43 check_61 = true := by decide +kernel
theorem nc_61 : ∀ j, 0 ≤ j → j < 43 → check_61 j = true := (certRange nb_61_0)
theorem lb_61 : LowerBin m_61 s_61 g_61 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_61 kn_61 sub_61 gl_61 rc_61 nc_61

def m_62 : Nat := 0xff000000ff0000
def s_62 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_62 : Nat := 0x1000000170000
def ep_62 : Nat := 0x16000000000000000000000000000000000000000100000006000000010000001200000001000000140000
theorem epk_62 : ep_62 = edgePack 0xff000000ff0000 g_62 := by decide +kernel
def bds_62 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12), (m_14, s_14, 4, g_14), (m_17, s_17, 4, g_17), (m_35, s_35, 4, g_35)]
theorem kn_62 : KnownBin bds_62 := by
  intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_17
  · exact lb_35
theorem sub_62 : ∀ b ∈ bds_62, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_62 : ∀ b ∈ bds_62, canon b.1 g_62 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_62_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_62_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_62 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_62_1 (Nat.sub p 32)) (cc_62_0 p) (Nat.blt p 32)
def f_62 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_62 : dagCheckRootsV4 m_62 g_62 ep_62 43 bds_62 (dagTraceF m_62 s_62 6 f_62) (cur_62 0) s_62 6 = true := by decide +kernel
abbrev check_62 := dagCheckNodeV4 m_62 g_62 ep_62 bds_62 43 (dagTraceF m_62 s_62 6 f_62) cur_62
set_option maxHeartbeats 0 in
theorem nb_62_0 : treeBlockF 0 43 check_62 = true := by decide +kernel
theorem nc_62 : ∀ j, 0 ≤ j → j < 43 → check_62 j = true := (certRange nb_62_0)
theorem lb_62 : LowerBin m_62 s_62 g_62 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_62 kn_62 sub_62 gl_62 rc_62 nc_62

def m_63 : Nat := 0x55555555
def s_63 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_63 : Nat := 0x1151555
def ep_63 : Nat := 0x14400000000000140040000000000104040000000000011010000000000000000000
theorem epk_63 : ep_63 = edgePack 0x55555555 g_63 := by decide +kernel
def bds_63 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 4, g_19), (m_20, s_20, 4, g_20), (m_22, s_22, 4, g_22), (m_28, s_28, 4, g_28)]
theorem kn_63 : KnownBin bds_63 := by
  intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_20
  · exact lb_22
  · exact lb_28
theorem sub_63 : ∀ b ∈ bds_63, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_63 : ∀ b ∈ bds_63, canon b.1 g_63 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_63_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_63_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_63 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_63_1 (Nat.sub p 32)) (cc_63_0 p) (Nat.blt p 32)
def f_63 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_63 : dagCheckRootsV4 m_63 g_63 ep_63 43 bds_63 (dagTraceF m_63 s_63 6 f_63) (cur_63 0) s_63 6 = true := by decide +kernel
abbrev check_63 := dagCheckNodeV4 m_63 g_63 ep_63 bds_63 43 (dagTraceF m_63 s_63 6 f_63) cur_63
set_option maxHeartbeats 0 in
theorem nb_63_0 : treeBlockF 0 43 check_63 = true := by decide +kernel
theorem nc_63 : ∀ j, 0 ≤ j → j < 43 → check_63 j = true := (certRange nb_63_0)
theorem lb_63 : LowerBin m_63 s_63 g_63 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_63 kn_63 sub_63 gl_63 rc_63 nc_63

def m_64 : Nat := 0x5555555500000000
def s_64 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_64 : Nat := 0x101011500000000
def ep_64 : Nat := 0x14000000000000001400000000010101040000000001010110000000000000000000000000
theorem epk_64 : ep_64 = edgePack 0x5555555500000000 g_64 := by decide +kernel
def bds_64 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 4, g_23), (m_29, s_29, 4, g_29)]
theorem kn_64 : KnownBin bds_64 := by
  intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_23
  · exact lb_29
theorem sub_64 : ∀ b ∈ bds_64, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_64 : ∀ b ∈ bds_64, canon b.1 g_64 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_64 : Nat → List (Nat × Nat) := fun _ => []
def f_64 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_64 : dagCheckRootsV4 m_64 g_64 ep_64 0 bds_64 (dagTraceF m_64 s_64 4 f_64) (cur_64 0) s_64 4 = true := by decide +kernel
theorem nc_64 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_64 g_64 ep_64 bds_64 0 (dagTraceF m_64 s_64 4 f_64) cur_64 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_64 : LowerBin m_64 s_64 g_64 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_64 kn_64 sub_64 gl_64 rc_64 nc_64

def m_65 : Nat := 0x33333333
def s_65 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_65 : Nat := 0x1131333
def ep_65 : Nat := 0x12200000000000120020000000000102020000000000000000000000000001101000
theorem epk_65 : ep_65 = edgePack 0x33333333 g_65 := by decide +kernel
def bds_65 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 4, g_18), (m_21, s_21, 4, g_21), (m_24, s_24, 4, g_24), (m_30, s_30, 4, g_30)]
theorem kn_65 : KnownBin bds_65 := by
  intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_21
  · exact lb_24
  · exact lb_30
theorem sub_65 : ∀ b ∈ bds_65, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_65 : ∀ b ∈ bds_65, canon b.1 g_65 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_65_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2b0a86a0a461884210805f17c1e1781d15615054141501404c52144510405003c47805801 0x7c9a46d2a168d024678a33a0f4806a8825180aa00905028da4d5122b48d5929a5945609a9e098402ca94c401a060510268b34a51a326919227a413544929e118202c624c25a40a0d0304828340c121a928b48c523a211b0e518626c2046081b508de426ee1275c1b9c09c102e000f 10 1023 4 15 10 1023 17 131071
def cc_65_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170b050a805020100440200 0x54536128b31358092d2135408ad0354c12be492749b0a45991abc49a509a5845601a8e0562098f934 9 511 4 15 10 1023 17 131071
def cur_65 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_65_1 (Nat.sub p 32)) (cc_65_0 p) (Nat.blt p 32)
def f_65 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_65 : dagCheckRootsV4 m_65 g_65 ep_65 43 bds_65 (dagTraceF m_65 s_65 6 f_65) (cur_65 0) s_65 6 = true := by decide +kernel
abbrev check_65 := dagCheckNodeV4 m_65 g_65 ep_65 bds_65 43 (dagTraceF m_65 s_65 6 f_65) cur_65
set_option maxHeartbeats 0 in
theorem nb_65_0 : treeBlockF 0 43 check_65 = true := by decide +kernel
theorem nc_65 : ∀ j, 0 ≤ j → j < 43 → check_65 j = true := (certRange nb_65_0)
theorem lb_65 : LowerBin m_65 s_65 g_65 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_65 kn_65 sub_65 gl_65 rc_65 nc_65

def m_66 : Nat := 0x3333333300000000
def s_66 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_66 : Nat := 0x101011300000000
def ep_66 : Nat := 0x12000000000000001200000000010101020000000000000000000000000101011000000000
theorem epk_66 : ep_66 = edgePack 0x3333333300000000 g_66 := by decide +kernel
def bds_66 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 4, g_25), (m_31, s_31, 4, g_31)]
theorem kn_66 : KnownBin bds_66 := by
  intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_25
  · exact lb_31
theorem sub_66 : ∀ b ∈ bds_66, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_66 : ∀ b ∈ bds_66, canon b.1 g_66 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_66 : Nat → List (Nat × Nat) := fun _ => []
def f_66 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_66 : dagCheckRootsV4 m_66 g_66 ep_66 0 bds_66 (dagTraceF m_66 s_66 4 f_66) (cur_66 0) s_66 4 = true := by decide +kernel
theorem nc_66 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_66 g_66 ep_66 bds_66 0 (dagTraceF m_66 s_66 4 f_66) cur_66 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_66 : LowerBin m_66 s_66 g_66 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_66 kn_66 sub_66 gl_66 rc_66 nc_66

def m_67 : Nat := 0xf0f0f0f0
def s_67 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_67 : Nat := 0x101070
def ep_67 : Nat := 0x10600000000000100060000000000000000000000000001010200000000000101040
theorem epk_67 : ep_67 = edgePack 0xf0f0f0f0 g_67 := by decide +kernel
def bds_67 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 4, g_20), (m_21, s_21, 4, g_21), (m_26, s_26, 4, g_26), (m_32, s_32, 4, g_32)]
theorem kn_67 : KnownBin bds_67 := by
  intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_21
  · exact lb_26
  · exact lb_32
theorem sub_67 : ∀ b ∈ bds_67, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_67 : ∀ b ∈ bds_67, canon b.1 g_67 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_67_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_67_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_67 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_67_1 (Nat.sub p 32)) (cc_67_0 p) (Nat.blt p 32)
def f_67 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_67 : dagCheckRootsV4 m_67 g_67 ep_67 43 bds_67 (dagTraceF m_67 s_67 6 f_67) (cur_67 0) s_67 6 = true := by decide +kernel
abbrev check_67 := dagCheckNodeV4 m_67 g_67 ep_67 bds_67 43 (dagTraceF m_67 s_67 6 f_67) cur_67
set_option maxHeartbeats 0 in
theorem nb_67_0 : treeBlockF 0 43 check_67 = true := by decide +kernel
theorem nc_67 : ∀ j, 0 ≤ j → j < 43 → check_67 j = true := (certRange nb_67_0)
theorem lb_67 : LowerBin m_67 s_67 g_67 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_67 kn_67 sub_67 gl_67 rc_67 nc_67

def m_68 : Nat := 0xff00ff
def s_68 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_68 : Nat := 0x170077
def ep_68 : Nat := 0x600000000000000000000000000006000000000000001200220000000000140044
theorem epk_68 : ep_68 = edgePack 0xff00ff g_68 := by decide +kernel
def bds_68 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 4, g_26), (m_35, s_35, 4, g_35)]
theorem kn_68 : KnownBin bds_68 := by
  intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_26
  · exact lb_35
theorem sub_68 : ∀ b ∈ bds_68, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_68 : ∀ b ∈ bds_68, canon b.1 g_68 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_68 : Nat → List (Nat × Nat) := fun _ => []
def f_68 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_68 : dagCheckRootsV4 m_68 g_68 ep_68 0 bds_68 (dagTraceF m_68 s_68 4 f_68) (cur_68 0) s_68 4 = true := by decide +kernel
theorem nc_68 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_68 g_68 ep_68 bds_68 0 (dagTraceF m_68 s_68 4 f_68) cur_68 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_68 : LowerBin m_68 s_68 g_68 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_68 kn_68 sub_68 gl_68 rc_68 nc_68

def m_69 : Nat := 0xff00ff00000000
def s_69 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_69 : Nat := 0x1001700000000
def ep_69 : Nat := 0x16000000000000000000000000000100060000000000010012000000000001001400000000
theorem epk_69 : ep_69 = edgePack 0xff00ff00000000 g_69 := by decide +kernel
def bds_69 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 4, g_23), (m_25, s_25, 4, g_25), (m_27, s_27, 4, g_27), (m_36, s_36, 4, g_36)]
theorem kn_69 : KnownBin bds_69 := by
  intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_25
  · exact lb_27
  · exact lb_36
theorem sub_69 : ∀ b ∈ bds_69, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_69 : ∀ b ∈ bds_69, canon b.1 g_69 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_69_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_69_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_69 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_69_1 (Nat.sub p 32)) (cc_69_0 p) (Nat.blt p 32)
def f_69 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_69 : dagCheckRootsV4 m_69 g_69 ep_69 43 bds_69 (dagTraceF m_69 s_69 6 f_69) (cur_69 0) s_69 6 = true := by decide +kernel
abbrev check_69 := dagCheckNodeV4 m_69 g_69 ep_69 bds_69 43 (dagTraceF m_69 s_69 6 f_69) cur_69
set_option maxHeartbeats 0 in
theorem nb_69_0 : treeBlockF 0 43 check_69 = true := by decide +kernel
theorem nc_69 : ∀ j, 0 ≤ j → j < 43 → check_69 j = true := (certRange nb_69_0)
theorem lb_69 : LowerBin m_69 s_69 g_69 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_69 kn_69 sub_69 gl_69 rc_69 nc_69

def m_70 : Nat := 0xffff
def s_70 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_70 : Nat := 0x1777
def ep_70 : Nat := 0x60000000000000060000000000000012220000000000001444
theorem epk_70 : ep_70 = edgePack 0xffff g_70 := by decide +kernel
def bds_70 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 4, g_32), (m_34, s_34, 4, g_34)]
theorem kn_70 : KnownBin bds_70 := by
  intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_32
  · exact lb_34
theorem sub_70 : ∀ b ∈ bds_70, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_70 : ∀ b ∈ bds_70, canon b.1 g_70 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_70 : Nat → List (Nat × Nat) := fun _ => []
def f_70 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_70 : dagCheckRootsV4 m_70 g_70 ep_70 0 bds_70 (dagTraceF m_70 s_70 4 f_70) (cur_70 0) s_70 4 = true := by decide +kernel
theorem nc_70 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_70 g_70 ep_70 bds_70 0 (dagTraceF m_70 s_70 4 f_70) cur_70 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_70 : LowerBin m_70 s_70 g_70 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_70 kn_70 sub_70 gl_70 rc_70 nc_70

def m_71 : Nat := 0xffff00000000
def s_71 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_71 : Nat := 0x11700000000
def ep_71 : Nat := 0x1600000000000001060000000000000112000000000000011400000000
theorem epk_71 : ep_71 = edgePack 0xffff00000000 g_71 := by decide +kernel
def bds_71 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 4, g_29), (m_31, s_31, 4, g_31), (m_33, s_33, 4, g_33), (m_36, s_36, 4, g_36)]
theorem kn_71 : KnownBin bds_71 := by
  intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_29
  · exact lb_31
  · exact lb_33
  · exact lb_36
theorem sub_71 : ∀ b ∈ bds_71, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_71 : ∀ b ∈ bds_71, canon b.1 g_71 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_71_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730ae2a1a4690a4218805f17c1e1781e0745d0561414c530485204451044101401003c47805801 0x7c0c46d0a1485014e78a12a0c4c042e8190808a8500b260db416920a64c8a244c83e4019300b85044a140249828d011058b3425518a65088244904e40211e0b8204459402498169009460303c0c261a908c464514220990e1385084203e0819508ce4266e1235c199c08c1026000f 10 1023 4 15 10 1023 17 131071
def cc_71_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c170a1502805011080040000 0x4e506326351297890b6105606348294010c490276830a32989f3c4c9a0826821940c8a04624811340 9 511 4 15 10 1023 17 131071
def cur_71 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_71_1 (Nat.sub p 32)) (cc_71_0 p) (Nat.blt p 32)
def f_71 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_71 : dagCheckRootsV4 m_71 g_71 ep_71 43 bds_71 (dagTraceF m_71 s_71 6 f_71) (cur_71 0) s_71 6 = true := by decide +kernel
abbrev check_71 := dagCheckNodeV4 m_71 g_71 ep_71 bds_71 43 (dagTraceF m_71 s_71 6 f_71) cur_71
set_option maxHeartbeats 0 in
theorem nb_71_0 : treeBlockF 0 43 check_71 = true := by decide +kernel
theorem nc_71 : ∀ j, 0 ≤ j → j < 43 → check_71 j = true := (certRange nb_71_0)
theorem lb_71 : LowerBin m_71 s_71 g_71 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_71 kn_71 sub_71 gl_71 rc_71 nc_71

def m_72 : Nat := 0x5555555555555555
def s_72 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_72 : Nat := 0x101011501151555
def ep_72 : Nat := 0x14144000000014000014400000001400140040010101040104040001010110011010000000000000000000
theorem epk_72 : ep_72 = edgePack 0x5555555555555555 g_72 := by decide +kernel
def bds_72 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 7, g_39), (m_41, s_41, 7, g_41), (m_44, s_44, 7, g_44), (m_52, s_52, 7, g_52), (m_63, s_63, 7, g_63), (m_46, s_46, 5, g_46), (m_37, s_37, 5, g_37), (m_54, s_54, 5, g_54), (m_40, s_40, 5, g_40), (m_64, s_64, 5, g_64), (m_22, s_22, 4, g_22), (m_23, s_23, 4, g_23), (m_28, s_28, 4, g_28), (m_29, s_29, 4, g_29), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_11, s_11, 4, g_11), (m_12, s_12, 4, g_12), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_19, s_19, 4, g_19), (m_20, s_20, 4, g_20)]
theorem kn_72 : KnownBin bds_72 := by
  intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_39
  · exact lb_41
  · exact lb_44
  · exact lb_52
  · exact lb_63
  · exact lb_46
  · exact lb_37
  · exact lb_54
  · exact lb_40
  · exact lb_64
  · exact lb_22
  · exact lb_23
  · exact lb_28
  · exact lb_29
  · exact lb_1
  · exact lb_2
  · exact lb_4
  · exact lb_5
  · exact lb_11
  · exact lb_12
  · exact lb_8
  · exact lb_9
  · exact lb_19
  · exact lb_20
theorem sub_72 : ∀ b ∈ bds_72, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_72 : ∀ b ∈ bds_72, canon b.1 g_72 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_72_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc86f3bc2f0bc2c3ac692a4290a064490240902408c62188211751d0741c1701b16c1b060cbd06801 0x1a120192301f16c1e06c1c25c1b15c1a05c193471d457182300c0441546d0e465144550b0460f06c0c0540c3541056a0e5660d4660b066084570606c054570405403044284572635b2434b20232171321605a13057120561104a0a047090460703e02032953479124b8b23b8614b7f13b651235d04b5303b31023010130001f 10 1023 4 15 11 2047 20 1048575
def cc_72_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8320c8311c0700bc6b4ac2b0a85dd705c06c5b06c192641722b4a024490204711843304801 0x20236b94657e8aad8119d036370546e6a8ed5a9cab3384666c0cccd15e522bc825b8c497088c4b8914105a7c0aef4159e025350476808cc80b810112f1605e4c088488f0110f06c54078c098909192e1623a264b41b96036ab06c1c0caa4188a02a8d0451007c140c939ab253663824068081193619130440d88515cc0981b120 10 1023 4 15 11 2047 19 524287
def cc_72_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc29aa4290a0680a02809c6709c1da705c06c5b06c192641722b4a02449020471184330481004001 0x190d2f1925e2233b22956012b00235f03e82065780b8b01157066ae24770d6ed92dda233b22b56016ab02b5503e78065500b8881151160a26c110484f8093a06c9805948d8a1918d01623a2453c1ba7036cd06c720cb2c189f82ab80456605c1408a492b47266382406c082293619130880d90d15cc09837044 10 1023 4 15 11 2047 19 524287
def cc_72_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0b46d0b42b2ac292735c0701b15d1705c1705c1615455050504401003c42d080200441000400 0x1f4983e9b04502146023b85b3c00c7e362f84c5ec5bbd0b6f916cda2cbdc58b98aaec1458606284087380c85011d6289d11b76a32f3455d428db85b358aa6b354dead5b559b62336a166ce8afd915fa8ad72157e22adc052b48a3e8146c40b76812e1018a0021cc03208047082b61123 10 1023 4 15 11 2047 19 524287
def cc_72_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9410a21041180300200388700b3158ab0560869082104028010016a2c0544a81501742c0580b01422805000a 0x281b0be2329f27cee4ca6830980219e0325204544a0179309b6c3349854099171229907c960ca6017148228f4b34494e8528c19599d2a738545d891ac059970a72c1452811940132702720d2a3d254a24685297264a5d490ae04b9205282084980992813906b51e96a392b4515b8d252e0485902dc60293c0424804d2411c534b844950652a24a34413e75264b612d2019c3819160228e08e15adc225a832b50455a049f38132630b68c0ce000c88811 11 2047 4 15 10 1023 19 524287
def cc_72_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x909018100100 0x501617e263484a5dc90cd86152063460a52c10bea40 8 255 4 15 10 1023 19 524287
def cur_72 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_72_5 (Nat.sub p 160)) (cc_72_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_72_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_72_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_72_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_72_0 p) (Nat.blt p 32)
def f_72 : Nat → Nat × Nat := unpackForestF 0x51929a30532c94e5928cf3619e27d3c06658a9cb151986c330986601f4c02e960a72c14405a3c924692253240a40525c635a8c4b51895a3094c6029014770ed2e1ca34393e870320252e01adc025a802b50055a009f4001901276eed89f5b03ba62772dcee5b5dcb63c018772c4cd15d98ad39c6d738aacc55d98ab3314a6aad4dc5b1aab3354666b6a8d459998a3b3146678aecc0640491af34b5e496bc8cd8491af0465e07cbc0b80425aa35b544b6a88cd50ad2a05a57246a8159501f2a02e0107696d8945b0259624b0dc961b52c362602c4b0c46515d252b1925b474cc6492d11362206c438ae648c4c82d1fc6d3f8aa6415cc82b1904a36ad4741b0dab31b466376a86c198c82399046338ae640b8041194a622f4c052588a4371486d290d8540f0a43101457276ac04d6c95b30134b224d8441b0862b812321e2d83c1b0622b8d25c1a2b83417065a38c230022640416852368a455020ae04158082505d6a0f0d8175982e33063540b0cc0411c0823044570207c0c1b00e2b8185403088040c804098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_72 : dagCheckRootsV4 m_72 g_72 ep_72 165 bds_72 (dagTraceF m_72 s_72 9 f_72) (cur_72 0) s_72 9 = true := by decide +kernel
abbrev check_72 := dagCheckNodeV4 m_72 g_72 ep_72 bds_72 165 (dagTraceF m_72 s_72 9 f_72) cur_72
set_option maxHeartbeats 0 in
theorem nb_72_0 : treeBlockF 0 128 check_72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_72_1 : treeBlockF 128 165 check_72 = true := by decide +kernel
theorem nc_72 : ∀ j, 0 ≤ j → j < 165 → check_72 j = true := (block_join (certRange nb_72_0) (certRange nb_72_1))
theorem lb_72 : LowerBin m_72 s_72 g_72 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_72 kn_72 sub_72 gl_72 rc_72 nc_72

def m_73 : Nat := 0x3333333333333333
def s_73 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_73 : Nat := 0x101011301131333
def ep_73 : Nat := 0x12122000000012000012200000001200120020010101020102020000000000000000000101011001101000
theorem epk_73 : ep_73 = edgePack 0x3333333333333333 g_73 := by decide +kernel
def bds_73 : List (Nat × List Nat × Nat × Nat) := [(m_38, s_38, 7, g_38), (m_43, s_43, 7, g_43), (m_47, s_47, 7, g_47), (m_55, s_55, 7, g_55), (m_65, s_65, 7, g_65), (m_49, s_49, 5, g_49), (m_37, s_37, 5, g_37), (m_57, s_57, 5, g_57), (m_42, s_42, 5, g_42), (m_66, s_66, 5, g_66), (m_24, s_24, 4, g_24), (m_25, s_25, 4, g_25), (m_30, s_30, 4, g_30), (m_31, s_31, 4, g_31), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14), (m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10), (m_18, s_18, 4, g_18), (m_21, s_21, 4, g_21)]
theorem kn_73 : KnownBin bds_73 := by
  intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_38
  · exact lb_43
  · exact lb_47
  · exact lb_55
  · exact lb_65
  · exact lb_49
  · exact lb_37
  · exact lb_57
  · exact lb_42
  · exact lb_66
  · exact lb_24
  · exact lb_25
  · exact lb_30
  · exact lb_31
  · exact lb_0
  · exact lb_2
  · exact lb_3
  · exact lb_6
  · exact lb_13
  · exact lb_14
  · exact lb_7
  · exact lb_10
  · exact lb_18
  · exact lb_21
theorem sub_73 : ∀ b ∈ bds_73, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_73 : ∀ b ∈ bds_73, canon b.1 g_73 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_73_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc86f3bc2f0bc2c3ac692a4290a064490240902408c62188211751d0741c1701b16c1b060cbd06801 0x1a120192301f16c1e06c1c25c1b15c1a05c193471d457182300c0441546d0e465144550b0460f06c0c0540c3541056a0e5660d4660b066084570606c054570405403044284572635b2434b20232171321605a13057120561104a0a047090460703e02032953479124b8b23b8614b7f13b651235d04b5303b31023010130001f 10 1023 4 15 11 2047 20 1048575
def cc_73_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8320c8311c0700bc6b4ac2b0a85dd705c06c5b06c192641722b4a024490204711843304801 0x20236b94657e8aad8119d036370546e6a8ed5a9cab3384666c0cccd15e522bc825b8c497088c4b8914105a7c0aef4159e025350476808cc80b810112f1605e4c088488f0110f06c54078c098909192e1623a264b41b96036ab06c1c0caa4188a02a8d0451007c140c939ab253663824068081193619130440d88515cc0981b120 10 1023 4 15 11 2047 19 524287
def cc_73_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc29aa4290a0680a02809c6709c1da705c06c5b06c192641722b4a02449020471184330481004001 0x190d2f1925e2233b22956012b00235f03e82065780b8b01157066ae24770d6ed92dda233b22b56016ab02b5503e78065500b8881151160a26c110484f8093a06c9805948d8a1918d01623a2453c1ba7036cd06c720cb2c189f82ab80456605c1408a492b47266382406c082293619130880d90d15cc09837044 10 1023 4 15 11 2047 19 524287
def cc_73_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0b46d0b42b2ac292735c0701b15d1705c1705c1615455050504401003c42d080200441000400 0x1f4983e9b04502146023b85b3c00c7e362f84c5ec5bbd0b6f916cda2cbdc58b98aaec1458606284087380c85011d6289d11b76a32f3455d428db85b358aa6b354dead5b559b62336a166ce8afd915fa8ad72157e22adc052b48a3e8146c40b76812e1018a0021cc03208047082b61123 10 1023 4 15 11 2047 19 524287
def cc_73_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9410a21041180300200388700b3158ab0560869082104028010016a2c0544a81501742c0580b01422805000a 0x281b0be2329f27cee4ca6830980219e0325204544a0179309b6c3349854099171229907c960ca6017148228f4b34494e8528c19599d2a738545d891ac059970a72c1452811940132702720d2a3d254a24685297264a5d490ae04b9205282084980992813906b51e96a392b4515b8d252e0485902dc60293c0424804d2411c534b844950652a24a34413e75264b612d2019c3819160228e08e15adc225a832b50455a049f38132630b68c0ce000c88811 11 2047 4 15 10 1023 19 524287
def cc_73_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x909018100100 0x501617e263484a5dc90cd86152063460a52c10bea40 8 255 4 15 10 1023 19 524287
def cur_73 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_73_5 (Nat.sub p 160)) (cc_73_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_73_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_73_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_73_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_73_0 p) (Nat.blt p 32)
def f_73 : Nat → Nat × Nat := unpackForestF 0x51929a30532c94e5928cf3619e27d3c06658a9cb151986c330986601f4c02e960a72c14405a3c924692253240a40525c635a8c4b51895a3094c6029014770ed2e1ca34393e870320252e01adc025a802b50055a009f4001901276eed89f5b03ba62772dcee5b5dcb63c018772c4cd15d98ad39c6d738aacc55d98ab3314a6aad4dc5b1aab3354666b6a8d459998a3b3146678aecc0640491af34b5e496bc8cd8491af0465e07cbc0b80425aa35b544b6a88cd50ad2a05a57246a8159501f2a02e0107696d8945b0259624b0dc961b52c362602c4b0c46515d252b1925b474cc6492d11362206c438ae648c4c82d1fc6d3f8aa6415cc82b1904a36ad4741b0dab31b466376a86c198c82399046338ae640b8041194a622f4c052588a4371486d290d8540f0a43101457276ac04d6c95b30134b224d8441b0862b812321e2d83c1b0622b8d25c1a2b83417065a38c230022640416852368a455020ae04158082505d6a0f0d8175982e33063540b0cc0411c0823044570207c0c1b00e2b8185403088040c804098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_73 : dagCheckRootsV4 m_73 g_73 ep_73 165 bds_73 (dagTraceF m_73 s_73 9 f_73) (cur_73 0) s_73 9 = true := by decide +kernel
abbrev check_73 := dagCheckNodeV4 m_73 g_73 ep_73 bds_73 165 (dagTraceF m_73 s_73 9 f_73) cur_73
set_option maxHeartbeats 0 in
theorem nb_73_0 : treeBlockF 0 128 check_73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_73_1 : treeBlockF 128 165 check_73 = true := by decide +kernel
theorem nc_73 : ∀ j, 0 ≤ j → j < 165 → check_73 j = true := (block_join (certRange nb_73_0) (certRange nb_73_1))
theorem lb_73 : LowerBin m_73 s_73 g_73 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_73 kn_73 sub_73 gl_73 rc_73 nc_73

def m_74 : Nat := 0xf0f0f0f0f0f0f0f0
def s_74 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_74 : Nat := 0x1000101070
def ep_74 : Nat := 0x10106000000010000010600000001000100060000000000000000000000010001010200000001000101040
theorem epk_74 : ep_74 = edgePack 0xf0f0f0f0f0f0f0f0 g_74 := by decide +kernel
def bds_74 : List (Nat × List Nat × Nat × Nat) := [(m_41, s_41, 7, g_41), (m_43, s_43, 7, g_43), (m_51, s_51, 7, g_51), (m_59, s_59, 7, g_59), (m_67, s_67, 7, g_67), (m_15, s_15, 4, g_15), (m_26, s_26, 4, g_26), (m_20, s_20, 4, g_20), (m_32, s_32, 4, g_32), (m_21, s_21, 4, g_21), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_2, s_2, 4, g_2), (m_9, s_9, 4, g_9), (m_10, s_10, 4, g_10)]
theorem kn_74 : KnownBin bds_74 := by
  intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_41
  · exact lb_43
  · exact lb_51
  · exact lb_59
  · exact lb_67
  · exact lb_15
  · exact lb_26
  · exact lb_20
  · exact lb_32
  · exact lb_21
  · exact lb_5
  · exact lb_6
  · exact lb_2
  · exact lb_9
  · exact lb_10
theorem sub_74 : ∀ b ∈ bds_74, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_74 : ∀ b ∈ bds_74, canon b.1 g_74 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_74, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_74_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009a39a09a09439409409408e38e08e08e08458408408408408407a57a078178076176074174072158d3af17202a001 0x1e45001b25001815001c45001b35001715001945001835001725001105c00b04c00903c00702c00501c01105c01004c00f03c00e02c00d01c00b05400905400705400505401f45201d35201a25201615201505e01405d01305c01205500c05200a04d00803d00602d00401d0a54530a235209e34209525208924207515205a14205605f04e05e04905303205202e04f02504e02004300304245045343c35342434340d2523f02423cc23237715230d14228a13225405e2410531d305219d04e1830430fd0420c703e0a6033002032d5d343d2e243cc2233c4c143b701339fc1238ef04373003346302300101300001f 12 4095 5 31 11 2047 24 16777215
def cc_74_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46d0b42d0b4285a02719c261982516358060180511405012248102401003888620080200800d403 0x1d0223a05c20098e00f1b0163401c70088d8111a022484518c6850c909f8a13e05d7a09cf0135d8263904518084dc0f5a816b301d626a0c094178a80a050542a0a0141512827050504a09c54169af2c3521469aac94948a926052142b8901b118262203c4205878d40e12819150 10 1023 4 15 11 2047 19 524287
def cc_74_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0700bc6b486a1084210751d06c9b064990641724591044110440c524c9018c60180330c0300c003 0x5f340ba68184d4301a05e250b8481d114b91a96f340d44a59490310af5b1529e0bcfc1497826d9360b04c15c581f03053130a20614c8c2801851230a0260f9176a9a4ac341a8465484ca78193e16c9a0b930132581e4a02c8e6a11494210a84745088481045022a2844340802810914209a040240 10 1023 4 15 11 2047 19 524287
def cc_74_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcbf0f4bd0f0775dc370d4aba99651816007c5875c55254132394c2300c02c447100400881100400 0x7d3405d1407d3407b2407b3407f4507e3507c3407a2505c140782507715088451863508334280250792427614e5b1425705d2604e1604273350703406e25066240420506724073450703406d25069240611506c2407134e703426b2426414e601425104e410426c3406c340672406c3405f1406e4506d3506b340662405e150672405d14067340693426824e662426314e5c1425004e4004264230631305d2405f240 10 1023 4 15 11 2047 20 1048575
def cc_74_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc35716e0557a834c672ce09850a9eabc16eadc1b0af75e0b4960ab14e8768c298022e404788a51042000b801 0xa1452a035e9f352982528f240831526f1405405e460523104d9a350993406e1505e1401c0509c34e993429724e8c2426d1422a04e1b0425f1406c1409a450993508b240821506b14097250811509d4519b350983429624e8a242801506a1425805d2904e1a04293350903407f1505c140450505d14093450903408c2507e150691407d1409134e903428e24e8b2427c1425304e440428e23068130671407b1408c3508b3407a1506614094452923528f3408d25e8a25279152651405205e430523004d85350843407f2507a240190508734e843427e2427814e611422804e180427b2407d2408545084350822507c240601407b2405f140823428124e7a2427714e5e1422704e170427d340 11 2047 4 15 11 2047 20 1048575
def cc_74_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x947282504738e110e20413821042083e37c0f81f03b3760ec1d8383700e01c0353538734ba95217419421004 0xc0460bf360b506cbd450bc350ad05cba4604c14cb406cb84502314cac05cb6260b5160b4060b205cb103cb002cae250ad150ac050aa06ca903ca802cc6462c5452c3362c1352be262bb252b9162b7152b306eaf062ab05ea7052a4360a13509f3409d260942508a24088160741505b140480601f0502c04c0c040932508c24073150611401e0509c25087150a4451a334e9f3429b2509224286150721425905d2b04e1d0429a2508b240851506014047050912307113099250902408415070140 11 2047 4 15 11 2047 20 1048575
def cc_74_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8ec33798c8d9ab33c9c4aa512185c22110872b81b2d86c3293c67258cc601b0c00c0000 0xdf348de450dd150ca040db050e5451e324ee0150dc142da04ec9042d4140d8348d625cd3150cf140d6350d1130d4348d3450cf140cb050d124ed014ecf142cd04eca042cd030cb150ca140d7452d525ed2152ce140cc05ec9052fb453f825ef424eee152e7142d9052c8042c4360c0260ba160c2350bd250b8150c4460bf260b606cc2450bc250ae05c 9 511 3 7 11 2047 20 1048575
def cc_74_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xaeb23e1ab9a6e4dc192b02600bc552a914a89411922138c6c4ba1702a4504910c61621d0380520a014002800 0x40a64041b1580b90003c7f81660514afe6a77b341b91295988caa42a5371329982fcac17a4c0a70f0528581fc080f9fc066030320791a3cc541da280e60506c0203f0d21f44d8f725c7a9263c8581d82a0e81407283035c14192080eb1406b0203e8d45f2692f5341750993540c9e22a0e40500791c3dd149ec6bcf5352780a938c149a8080f33487892e34c14196080f145071028384141e48a2f024e778a73a0509c00a0d20426f8203b4d21d64b8de050650203acd41a2060d00306e82833c101d88a4ea25e748af3a0549b80a4ce0406f8a0398d21c84b8de1506e8a0391141c42a0e224e708a7374509b609ccb042 11 2047 4 15 11 2047 21 2097151
def cc_74_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa429098e519064090240902407d5f0785e07450d40100400c4288a0280a020880200620180000000 0x11f3508f1a04748c22c069150348b02e4541301e0791302c8880e44c0d22206925351919a0c808ca382651b05d8d026c640fa3007b1703c8a01a8300ca2405b1001d872284349021828008040838a84141420e8a10405082a28410542148a50925e841290208f60c2a503052 10 1023 4 15 11 2047 21 2097151
def cc_74_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc6e1b82d1b42c1a11ea781e0781a4681826016258160508e6380e0380e025463180330c03000c00 0x9d1184f0902786813a3409f2284f4d02764a139230a8a2953cd4a9868147252a11184fc57a702a52c05e8e0294300f66c8c1352609a0b046c182602612e030981184b40825c4612d1208da2ecc89261048331231978914b008a362d92a05c948264a00f24e059244509112047c502488a1212408f0a0488d42426811d130 10 1023 4 15 11 2047 21 2097151
def cc_74_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e101df13d17a0ec9d83a16aad41a8332534915189e53c0744b39422624c0890c51442805009104e08010002 0x57cd06bc47d57232aa09f4ec4ca0807c17032ad1a04e84c2b46815a340ac120560d02b88a15b350ac9a055c9427226155450aa0a8591142c66a360341ae9285588caa627d381329a02ec0c0f82c06550350a69a052c9428c4613e150a21185411429a6814a250a191847c142924814e34ea69a152090a8229d3d1429702747810a9268144230a49a0524d02782814b450a51a8520d02864613b150a21204e85028868146342a292750c90a8029d391429682747410a8246140120 11 2047 4 15 11 2047 21 2097151
def cc_74_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2b9cb1a59ab2149e6acc196319630442754d55a0af55e0b853ba704a4905189f42b4540738951021c412802 0x2ee4a168240b10a84f4502480a16e230a70985d8942da48161150a68a05f914afa6bd7c352ba9295b0902c02a54c1409882f48c14a1c09b7a349bb1a0dd08fad24654b1328381f0700caee8a176350a50a04ec4c0360813c140a48a05dd142ec6a168240af8a8520502e88a15e150bca285e0d46ea6837323eb39195745428e2653505d8301f0680cae06a16d340b49285705428c2613a130b82285b4d02b62a13913091028568502dc69d6d342b59275a090ab22853004e908215ac8c28a24144130ac0a05a5142d068157150a18985c514ade6a56c340b512f59c94aac2a5421309782f48014a1a07b65349b09a0d708caaa27d3e1328281f0640cac48a161350ad92055c8c03008158240ad120589142c26a15f250ac9204f4502b04813c140 11 2047 4 15 11 2047 21 2097151
def cc_74_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ed21e29c23840fcdf83c3780f01c9b90720d8db0333660cc198303600c01802d35a0b41519ec3844a86a80d 0x1ae35ed59296a054b48241a205ecf829744d7b9c4a7ca239e20a96f448b5e0a59e022cd1b0658983202c198350c99282e054334ac195260c7036661143244818604ccb2b0654d831a0d993450c91a061413320ac12a15cc60366389831a2c18c060c50266240f31005986240c28a008c10338ac59b451cc9b165cd0b284c591242c78b12dc50b160dd87062c202729c10af44a165150c01a8e08d26f868379250b8919590542a22653605d8501f07c0cae048169230a80a04f84c03c08180560bf2285f0d42f04c16f240b391858c5829e2813813092830074102100780c030 11 2047 4 15 11 2047 21 2097151
def cc_74_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc155a932c9446a31187abc1d2e869b41929e452210264301648640201003a18088402002 0xd9850d2820e1b5ee0252df95edf152d9052d2020da920dd348de25cda130d9920dd350dc150dc239db92ed9922d882ed0822daa4cda250d9950d0020d8850dda51dca39db150d9122d802ecf822d6a50d3920d5140d6b5cd624cd4950d2920d524cd4a50d2920d0850d3a4ed314ed2942d184ed0042d1810d0950d0120 9 511 3 7 10 1023 20 1048575
def cc_74_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4148281500a0138a434809012021ab4f680bd5692853d4708e01b12ca5448a1101e4384430620c01440a001 0x775141da04076d141da140781145df24e7789083723d770509d90420dc530b406c75c171d603c7540b23f4518f4d46393438c090a24232840509f51327c413de904e79410d0f0427840fdd803e7500cc32032740945d224972c905c31226b8089c21306b40c010344724541c11206f0141ac0207411b1cd34873c971cb248720581c01306f8481bb0606ac0c19f02071c541ba050040931cd352730979cb252718549b90526a8081c7348724971a9030684081c73506e0141b7050720945c62397144b9be1226d8141a8022708941a70206d4101c235c704931b4050680081a6010 11 2047 4 15 11 2047 22 4194303
def cc_74_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2d2b06b1ac2a1a8291951ba6c1b06c17454950541324c130448b62c0b02c065180601802400800 0x1ff2507f8481f82307e8901fa3407e0d01fc4507ecd41f92407dc8c20f451834d420a34281490a002307f4539f61427a81391c0427880f5f45607cc941f2150468141ee1307b00c1ee2507ac081ec2507ac4811a34d7c0945ef2397788c5ed1227a80891a15c6301b1e804c79c0f1e602c791181e324078850037040774541db050 10 1023 4 15 11 2047 22 4194303
def cc_74_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8eb14a283e7784e89d0391720e059ab30660c493d2254406dcd099128a488811001e2294410801001c403800 0x8811421f35085c90215230104102162407e85021d3418708fa152328484f9f91327680f840032860d01f8130860d0216240860d02163408691421935085cd02152407dc4c21345084850222450884d461e34186c902142328444f9f61327c8135d903e0fc0ca0c35082cd02092508108c1fc150838d3a0b342820909ff14e7ec509ec04e47c10a0223081c9020c45082cd42062408048c11e04081cd020223081cd01fa14081cd0209450820d42063408048c1f9140808901f8140808d020434180c8fa012327f84f9f71327ac0f91d032 11 2047 4 15 11 2047 22 4194303
def cc_74_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xee5b6b42e35be94b6904b78cb14620bf57e0f499d2e55c09dd30a5140a800f11d1382610750e00ee09408801 0x22e2308384c23b4528f8d7a3a3528d894a2d24088454a0d1407c0179250527901362c24089c8c20c1407f04c0470408d494226230880541fb130490142342508ac9021f15082c5023c5608ed1823a3608cc9422a2408948c21e150828501f613048c140460407780f00c0308e0d26343418c88fa272328244c9dd03e1140ca354508d0d4226240874542081407e84c2071408d514234350818501f913011010232450870502374508d8d46333418c48fa2523286c502051327cc135dc03e10c0ca2c3508acd0227250868542041308b8d3a2b3428a493a26242864509ee04e488109f81308605022c4508acd42171407dc4c1210408a4942031208084c21614089d14226350854502011308bd1462d3508a8d0a2824e89490a141428004c1ed04e480109e303d88cd261f3418688ca1313e7f04c9db03e1080ca2045087cd421d250864901fb1408588c218240 11 2047 4 15 11 2047 22 4194303
def cc_74_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a114228405800fc5f83f07a4dd983ad3546a8139a7048690120213420840f19e03c06ccd81b03063305100a 0x25e2399744ba5c1229680ba570229680425813095c482653499888ca5f13296c4825903e9580ca88349a18926812339ec4ca741229980ca55022944d824d2606405824f350928940ba1509455824c25091c1724f4609249024404c9355824c3509181724a460924d024304c91c942461504a81424424090c5004c04094d58652461940d4a4e34292c94a4824263c548b914291417987052908138af0428e0942231508f0d46403498e8d06372508bc8ca2215083c4c9f405d7800f848032 11 2047 4 15 11 2047 22 4194303
def cc_74_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4f338396c1602f35ca8d0a2d02803e5b8d86c2d560a95424d20892f1289041120803203 0x2610413fb489f92e4c00c25804137030a0124cfa8c67c25d3a9229b4184be08a794812f0209b0104f2d22784b93583095c104ba0426a0612e0209e9a4cee8ca7627d3a9329a4194b608272681379409b0904e4d22714b9359309a8904de8e66e25d351229a0174b008a6c49935a309a8984ae0826806139a499c118cda4c2692453382e958114c89025e24130920991a44c6972602612e120985264c08c25c2412c030 9 511 3 7 10 1023 21 2097151
def cc_74_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa5a62a60a60a419679229209209018278208207e27e07e07e078378064a4124003653602c52822421a518104a002000 0xa811429f350a6890295230a405429b2407e81029b340a74d0a9c24ea6890a9314ea3c50a5804e7e410a962407e010296340a60d0a9724ea5490a9214ea3850a5704e7dc10a93130a4848290250a3c9028e230a8d14aa1352a7894a99240a508c29115ea3454a8c12d958179f6052c3114f07352c04d0af6252ba090ad9230b3457ac9153ad054aa814ea9050e8b14295417a480537d41499e04e64410d37042a1490689239a088c67a12299408a84342a1c93a82242a0050a730429e44c2640309fc502720400451527e1309e04827103098c0801125ca1516284358a0c9b2822589f4502771309d4482700409880c2560209fcd026f040 12 4095 5 31 11 2047 22 4194303
def cc_74_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf57b2ec3b0e8737cc330c4b109ea5288e2084610805c4701c070175459104411038c951c82504401 0xb09142c1340afc942ba230a3c502bb2404e8102bb340af4d06bc23eae88cab713ea384c9a003e4e40cab8150adc482c8451b18d0ac3250af890ab9230ad853a8d142ad44b59f04e4e010ab1150ab0482b0150aa8481ff050abc532af140ac4d72b0250ab8532aa120ab093aab14eaa850a5a04e7f810ab335eac894aad152aa44825905e7f414aa7350a98d02a513ca88d42a0250a68902982307f01429b240a588c2a2450a7c9429d240a548c1fb050a588c29b240 10 1023 4 15 11 2047 22 4194303
def cc_74_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09629609608876335e25835805615605414c44c04c04c0425366360360360303265222185142140067041021020001 0x2bb140808102dd342b7093adb242b3c53aba14297013a01042b9cd0ee524eb9090ee1242b7c8fade233b688cace14eb2c50eb9142aa44faa6133a504ca5b04e92410e000426900f9920335080cad6140b44482d5130b3c48141030b50532d4120b58d22d5230b4c572cf120b448e6d012eb3c489a302e50008ad8349b5c8cad2132b38481a203e4fc0cacc360b2cd02ca13cb1cd42c2250afc902bd2304f8142c0240aec8c2c7450b14942c1240ae88c13d040b009013c040b14d0ac424eafc90ab814ea40509a104e4ec10abb230b00902c0340 12 4095 5 31 11 2047 22 4194303
def cc_74_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9190318dd6b83702c258097b15a283f67c2f45ac350682c1178ae152aa40e6939260394700c218015c28005 0xbfcd3afc342be893aec242ac053a9f1426a41394a042524102fd450bf0d42eb240b6c8c2c5150520102af14cbe8942f9238b10542ae14cc01146fe350becd0af824eba890af7231b848c2cc151b0c542ad14ea78509a804e51c10af4350bc4d02dd230b085428f140824142f4450bc4d02ec250b6c8c29d1408201426104c81c102f234ebc4d0aee24ebac90ad514eb0450a6004e81810ad414cbbc922ee230b4c5729c130a6c502c0140bb0d42eb340b6c8c2bf150a68502f5452bccd4af0340bb497aea252ba48c6da230b4857abe152a9c5069914097c17a05052b8c942dd240b6c8c2bd150a605028e130810141460404740c2e6239aac4ba971226980b945022a5850144040b8cd06e223eb6c8caaa13ea544c9a503e50c0cae024eb4053abc14297413a03042 11 2047 4 15 11 2047 22 4194303
def cc_74_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4ade3da2d81d80d80d61ce4ce0ce0ce0c45b86b80b80b80b238f274d68668060460046d3a63a03242852800ed026001 0xcc8d4730341cb49432a240c8c8cb2013ea344cb1f12d3240f85b032c6c5431414084c1431a150c584c31913cc64d031b450c6897314140c604f31624ec5453b141429a013a12042c7514b1c25ec5c54b1314099c17a11052c44d4310340c3c4f373452dc4d4f6b341d8094b55240d0c8cb3715eccc54f1e152c484fb0e133a2c4ca6605e92c14e100523200f8bb0331680cb0b360c18d4303340c00982f5250ba8902e7230b20582a3150a345020f0605441411c040bd0942ec240b8c8c2a21505401411f040bfc9430a238838141ac04cc2d1470934ec0cd0afe250bcc90b08232b848c2b214ea8450a4a051834141ab04e53c10afd250bac902dd230b1c5420c05047810305248bc88c26305c5380c2fc250bc4902db23082c1414d040c1914b0435ec0cd4afb252bc090302232b688c2d715eb1854a6205e82814993041530102fd350bf0d02e3230a805429014052c141aa04c 12 4095 5 31 11 2047 22 4194303
def cc_74_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2f0373b8d8ec32966b0582c14b92c49dada6c29d24902f9449248209007215080400400 0x340239cfc4bb391223340b863022cec5333b120cf49233c230ce857339130d0892741231cf84c3381223300b862022cd8d8335350cd04f331450cb094329240c988c061040c9c90325230cc51432f250ca0903242301801032724017c1032f341cb88fb26232c884fa9013232c0f85e032c949005d040cb0d072b23ec908cb2113ea3c4c8ca03e1700cb25240c9c90327340c94d0329350ca0d0326250c909028e130c8854321140 9 511 3 7 11 2047 22 4194303
def cc_74_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60bc5bc0b82b80aa7aa0a05a007b36e66e06266015e14e84e04c14444214013653603223203202470ad062003000000 0x35e239c544ba9c1223400b868022a6c50067040d6cd075a23ed148cb1413ea684c8cf03e1980cb5824ecfc53b2b1429b813a1c042d7cd0f5d24ed7090f59242d5c8fb56233d108cb3e14ecd450f2a142c4c4fb11133a644ca6d04e93010e1b0423380f8bc0331940cb53350d40d034b250d149029813086814353450d40d0347240ca45428e1308641426c04c8601035134ed40d0b4d24ed2890b3c14eca050a6b04e85c10b3b14cd38d234d230ce857297120a584c327140d2d1434a340d1490326150a544c32514085810347342d1893b45242ce453b241429a813a15042d5114b52352d3cd034c25ed2494b48241d109033815ec8c54b10131a504c26905e85014b40140cf44c33c130ce448064030 12 4095 5 31 11 2047 22 4194303
def cc_74_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c61218d0c086043020c6e327103691b40c0d5a326b51cc8e04321f14f8062d300942088c4402108d986c03411a00b1025a009 0x37f340e091438124ce005437e13ce1d1478624ee0c5437d1426c013953042decd837a340de44f3c8451f10d47c0343ee0943aa242e608cb8c14ee2050f1e142df04fb78133ad04c9af04e65010d520423640f8be0331d40cb6a250dd88e22305036013372351dd4d276d341da494374242d6490354232c744faa31329341462205035c0f874032d6c94353240d2c8c2a21401cc10042030dc958370450db4d4368260d7c94352240d248c332160a845028d130884180720400fc0c367250d2890347230cc4542200501041036f248d448c27105c1c40c366250d409034523087c14070040dc114b6e35edb4d4b65252d3c9036c232d108c34115ecc054a7005e878148bd0411bc100d404cda8d2766341d8c8fb4b232c6c4faa013234c0f86e032d9d14366350d6c9429f140a404c06d0401b010367450d98d434a240d148c32f1501ac1031913cd8d1436224ccb85431813cda514368351d94d0764241d649036123ed248cb36151cb45431713ea784c8d203e1a80cb5b250d1c90345230cb05429d140a3c4c21d0501a410040030 13 8191 5 31 11 2047 22 4194303
def cc_74_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0784dc761d8315936137c9f07c1a5645906419060544398e0380e02cc8318860180150040000000 0x38f14ce7cd739e250e38532bc120aec4c325140e711439b350e6894324140ae84c3a9451e9cd43a4342e8c947a0250e7493b99242e3453b23142de84c6b91306c813956042e484c3901201e00c395150e444c395239e504bb9012236c0b877022e3c5338f140e4894391238e405438e14ce5c94796239e4c5438d1223680b876022e2cd838a350e244f382150e0050155050e1454381140e1493b8414ee00509b104e55010b7f13c 10 1023 4 15 11 2047 22 4194303
def cc_74_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xda0d05d00d00c65c60a139e18e88268208017467407027006276016005843ed3263012082001e11261200e20e0007000 0x3be239e104bac41223840b881022eec93b9414ecb8509b704e57810bbf343ef493bbc243eb890bba23eee48cfa0232e4c53b8b143cb450b8313edec4cec31326d813995043574108e003e2fc0cc8003237c133b7349eccd07ad23ee708cb8213eb084c8de03e1fc0cbb4450eccd439b240e688c32c1501f81007d040ed1143b3350ec0942c1140a3c4c07c040b005007b040ec0d07af23ee688cb8013eafc4c8dd03e1e80cb7f13ceb5143ac25ccac5037e13ced9143b5351ec8d07b1251eb8943ab23ee648cb8a141ca85037d13eaf84c8dc03e1e40cba6350e94d039c250e68902bd130570141b504cea0d3ba5342e7893b9b242e4853b291426d01395b042568103a6450e94d43a2250ca05028e13056410327140560103a2342e8493b9a242e4053b261426cc13957042 12 4095 5 31 11 2047 22 4194303
def cc_74_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x972ca8a40b1c28e0422a084fe37933c81d86e256f13515a04ca36502da92649204522280e1a7003421a009da4261b30b1425a009 0xf74d434b150c98502e31305a414327140a584c3dd450e885434a140a544c168040e84542e2120f79147dc342f6c93bcf242e8054349142b844c3da12a6f813967042e7c542e0120e78542bc1208a4143d835ef5c94b9d152b7c4827605e8a014b48150b78503d5128f48d439c150c90502dd13089c14325140aec4c3d2450e6c54347140ae84c226050d184c2dc120e6854345140b6c4c3d3452f44d4bd025ef3c94b99152d10502da130f384aa7505e89414bef453fa8d4be4342f8497bdf253f6494bd624ef5090fcd242e6054b43142b644c27405e93814e240526f41399704359810bb7250f2c8e165050398133c3351f28d27c1341ed8943c9242eb8903a9232e1c4fac8132658145640503940f888032f1c923a82306f017087030f0914bc635ef04d4bb5252e9c903c5232e808c39715ecc8549bb05e58c148c0041218103b0250e989039c230b1c500850400640c3b4250e889039b230cc4541620500600c3b3250e949039a23058414084040f0d583c2460f04d83bf260ec8943a4240e648c330150b185028d130580140830400580c3b0250e889039a230cbc542c5140a404c15f05020810017030 13 8191 5 31 11 2047 22 4194303
def cc_74_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x89344821870257f13d15e04f006e5358da44c66630300d3a482d3b31d80dc86e02a692189004041b28d8039a18209181980c0003 0x1000925ff918b5d1305da2443a40b8468113b11606b82a0ff44a1fd22835b1505d8280afc4c0460202c0140536260fe9141d80a82eb14053426022c101d78a835a1407f66a2fe4d05fc11f3cf23275c2a0d64501750993f712a1d007c2280c9d68a832b1404640a0eb0541ac0983f54527e84bceac549ab8a027c05e4620a4d58541748a03f21288128a501cd4e009a0bfe25e7f84a6fd8949f991f3f123379a464ea8549aa8a02e81324f60bc94014d180290e703e1820662240c9f71b03e93507cc680f78981e99283cf2407522c0d50541918a02e713045e0c05c4140900203d22506a62a0ca45015e898170050244080ea0541f689c22e050382098fb9145f61a73e63427ae49cf44909d38a83521427d6264ae44c127828a2d05038009c5bc109ee9283a6150650280a604c1160281210407d0290d444c13c02e16e03074a2a0d405014709822b0502da080fa5149f39af3e63527c44bcf70949d20a934f1407ca264a504c13b82f22a0523300825b0101a70a02e612069a260a5c480b58183e33497c4464d304c9728901bf03e2d4064e8c581720a03e0128 13 8191 5 31 11 2047 23 8388607
def cc_74_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e24f0245b1668534015cdae036e13419a00ca3621b00968cb40571a2c91408244101a34b8c42d1b30d805c824512002b40c4003 0x20f8a42ff1303920b82700c20d22941e35e8326a505c979fd9293681525fc2810744c9618981c805e2f00a43101044d8203dd24065e2a0bf45015009809a040038060fe8941b38a82c514053e2605dc1400d8183661505f8280a404c0bb028099040836ac10691820c9b03f92507b8480f3c8c1df8b03651505f6280a784c0ba828098040034060be84c16209009703077c2a0be44c20b928c1623977a2a0be0488778170960227782c0d905420a09436315065c2805d0141dd8a83621408248a3044939dd0a836114238a09c5cc109dc8b02f714081e2510811460e1a8c1834382a49d04c90dfb12141023e81c466f648c9dc0a83601425ec264710138cc8219720421dc07c30c0cc4a8193b71508182708e01407682640835181669300cd05fa91f3d323276c2a1028509950a02f51324a20a28dc1407601f0940327a4480cb05417a0a02c21301260801140c2042b04064508066a0fec981e89203cf23076a2c0d7c541798a02be13046c0c0248100218183fa2507682a0b045014e8982350500880810145217909827e05c122060ecc541788a028f1304680a02401020322940435e8066a4ffc979fc9293b21525e02810084c94c89827d05e4660a43081044782035e1405de260bb84c14e09008e030 13 8191 5 31 11 2047 23 8388607
def cc_74_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x950490de72d8d634ab35504a42510a3a91c074d3719b80d06680340188cc40620300968cb405a02d0150c4722200d2068001a000 0x44006c87e0b90f813227ab0c394528966bd0ccd4a0e1304072527d44811288c9ec9183c41606e22a4c1c502240992b41304a40c28f4180e702f17f05218c0822881022281f44103987a0642bc0c41901843a4608364c0fe4941f49203d32307862c0cc0541830a02a31304780c048c1405082001f0307f44a0f74901e911833115058e280a884c09202804704003c0610e95820d1304062507b8480f448c1e10b037015058c280a844c11d83017e05008c0800740c1b78a030513080a480fa08c00882e438258808480f9c8c21b8ac36e140608260a0c1b21b02c17d040140061064982019283e624079e460f04581b68a830314051a2608e8180be02809f0408680700300c1b60a8302140862261008941f292043123085e4b90b89321511e01105c8580790ac0b21500e42806c84e0b90981321dab143946286a6dd0ccd8a0c1314012507c84810c88c9e69183c01626d62a0c045021809928b1305020dc8e4188cd82897b05018a0822781021681f42903984a06429c0c40181836a1508462705e81407982641b351844693064d060911f3de2326d22a1084509968a03001323340a25e41407901f09d032 13 8191 5 31 11 2047 23 8388607
def cc_74_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e39e09839809809239209209018a38a08a08a084353938d3423022e11aa1431400e30e00e0083080080061003000000 0x1e48b03741508ba2810849820512845d2408b66d9168d722b1a600f03c8b007915c0b22b00e45406c8a60b91480f2279b0c3b3518be6930ccd06101304092508bc484fd8901f79193c81606e62a11705098f0a030c1324a60c28fc180ce0289810508b209d1541262882118704121e0803ec0f85281943a4608104c0fec941f71203de2306e42c0cc8541858a02c81303000c04941405202004803078e2a0c284c20f9283ed230020099078982271243ec23078c2c11345218489823e06039e0b9130120518183c51606102811244c20e9303eb24089246111c9b22312644223c0200991100f22181644201c 12 4095 5 31 11 2047 23 8388607
def cc_74_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08438408407e37e07837807237207207206c36c06c06c06636606606606036006006005a342c1f21a216214100a 0x47e4608fa6c11cc1b23da2847a3508d60b91e0d802589e47206c8ec6a00884f23502e4743608e62c11c81823802e46f04c8dc0591b0d42358a846a0508d00d919c132330164844629068a5204d8a3f9a947c2628f24a51dc58a3a8a947106e8da0c51a417a3282971d453e1e6a5bf8d0b71929ebf243d3646391854aee0a128a122b6e0bd6a014eac82953404ea3c0872ec10a42817464023004044f2c541bb0a042325081848003c0f21113040b2508c4470f28581ba8a84611384800c06081407e026460038 12 4095 5 31 11 2047 23 8388607
def cc_74_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xe06af51a8cd6632366accf271318dc6230f5783c1c4e06cb61b0ca4f19c96331806c3003 0x93e8a1278d424402049c4509364a126494251a28ca135093a68526853a4c02748704292868124cd42481a049624891c2b925092249a284903409120a1244d3a481a148d14e91609d22010a471a848d230916461224d42441a04954529246a523cd02460af48a05e90e0a52e514e5a9a94b03429562bd29453a4b8294860429046c11f89823a0364803508f64a11b01724123047d2608f02c12011423d128476150 9 511 3 7 11 2047 23 8388607
def cc_74_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xb616c2b2c7f84ae29b8b34642b1958a744c2908f31c2380700d11552644c0909202042d4508640c005408001 0x184f25f83646a05c97c0992f40b28e229517352a284a743490680918ced1525162453a417e7202f4df0539980a53240be600174bc0230060452e0d425a1a000e1249480a12581025b9b04b33509626812e8922578b64aa15c95029928c1824a8284870409280812e0922538ae4930509120812881425ba28cb634e96268529853a508284920429400812d0922568ae49f0509100812440c24f0284900409668a52c8d7a589a94ac15e93a0a523c1025692048e04095a6a12340c2579a8cae3499506832b08ca460194a72509380a00384e253a2849b0509548a52a4d7a541a94a62529340a5280d024f9a849e340948491270572511a749e34293629d26413a448214a0248 11 2047 4 15 11 2047 23 8388607
def cc_74_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0ec0a4e90a4263946418c6308c2308c2308c1e5781d143500400c4288a020880200802006201800 0x1374d426d9a02901309ba6a1368d01478984db3509b4680a384c2690124d10249a0049348172688264d003c01c059338072670124de2519b84833648c5468914d805d9ae09b3580f66a8174d402d9a605933c094060114cd01d9966a1328d014609800603098e6a130c14263a284c20509868a1308d42642294c635298a2bd31054803096cc1052 10 1023 4 15 11 2047 23 8388607
def cc_74_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc387cd712c06f1a96829c67094a50905f57c1f07493a4c1304c0f43c0d2340b2158501405014005 0x13ec9067f11ccf22319de25c7ec48a610170180229f46a13d8d027c9284f224002e0613ccd00fd0984f33409ea6813ed1427d1a84f43409f24a07e44c27a9a01f81309ea6813d4d02799204f33409ee8a13d8d427a1a04f22503ee2613c1142779a84ff4509fa6a13f09467c120cf12319dc25c7d848a7502ecc102e02c0453b1182759b04ea1609b00c13988c1498104e6230524041361176740a4cc41419ce263394485488094d816c9c60b93881327081e4e002c 10 1023 4 15 11 2047 23 8388607
def cc_74_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd9f0b95720d6fac3495fab4b55646c35842f55d93a16c8b293aa6142a841009973205c8b09512281e838007 0x299ab1531462a606a34b8d06959312a4232a522c51d44ca92837521062a3e07d1940ca8da28500150a346a14589468e924d0e241a184633fc541518914ec05d99005c07c08a8d924d0f241a324734108c5510914c702e03c0454651427f0a851a450a2a4a344c9068c11cd022319fa2a0a8448a7582ecc602e03a04542cd02821202a01303f82400700c2891a850f25053e2607ec4800d818516560a2a8c1444d42851a050e250a044813f05814f0981f61209bc0c00680c26201600c020a246a140cd02879284fb15053a2607e84c2892285033409f42a07e44c26e828509230538240a6c4c287a285083409f22a0a684c289a29511352a0e68144097a871294f815253226139c17a6e0294cb03da166a1420d02821284f71505302607e04c285a285083409ec2a07dc4c26d8284f5140a1269d420d0a831275032429e828539813a6d02150623052e240a584c2798a0504450a066813c85414a89850c452a146a541cd028292f5022529e22a4a504c27282f4d905299407b4009267c920cf72319e025c7f048a61817019022 11 2047 4 15 11 2047 23 8388607
def cc_74_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5e2d568b0d829748a0c59bec3602ad26903d9e0f0633012c9048240cc60301806c3003 0x14f8d429e92853b24ca744a14e4540ff010537250a824a14fc5469e09cd38121a6c03c7f404aab9af555252aa02a75284e6a1890d350525500254c91829693052a160a64ac14b09829403652f45054e4811d850297a282a6240a400994b55829623052706ca54ac138c57293036528360a4e2c14981829202652303ca44059480d0152898022030 9 511 3 7 11 2047 23 8388607
def cc_74_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4d682d05a0aab1be30415802e99c1344662b9525222440809001f134a608c0171268484810a614015420804 0xacc8a3590d0ab18a756214206a25b57c1081a89e47206caba0b9570132ad8165a6451b42685678946cb921d8b231aee284ad048ab9827d6e04ead408733010ab3817d5e02eab40460c808aaa0a8d58149a9628352448559809542050aa62a353c4e6ab094d44121a820a0ac804aa41182b1020a9c491548571580101ff01055e020040d12a9128547120a800a0ab8042aa236553360a9a4915188c2a88ae54b148a882614fc181568101fd010a9c4a14f8142a71a853d05002029953cd4aa692954c15ea962a54f014aa41282ac020a76081520d72a392653a0503fc040aac0429c8282aa020a926bd51894aa28af544152a700a4aa40829f09cd42129a722434dc078ff80953b120a7a4914e88c2a00ae539130 11 2047 4 15 11 2047 23 8388607
def cc_74_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc6f0b8695a42909c9da741d0741945c9705c1523d8f03c0f0294a02806410840088200802008002 0xafe6815f4d02c0a28580350afc6815f09009c89857a450af2681625142c39a0585251b044835ec8c6bc097138122ae809b57c0b81f811576560aea6a15d05426b8285702305700415c09415b8104d734dae42a35c44e6b1098d6f12156c02535c5729303656d04cad80795ac0b2b49b056834056a2600d40c2b29a8561050aca8a1580102b0a28560340 10 1023 4 15 11 2047 23 8388607
def cc_74_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf5896eadc1aeb5869245d80b001cbb816e2c95903025e2b855220a40065cc81272042d45089108a08801000 0x5a0452b346a5650d02cf92f598252b0a2a4b0c4c2b902f4de052ad207b64cd02c71202c213027c2401140c2cd9a85992505822604f44802201813c120b368a1634902c20a813b1209ba0a0b004c2cca28592340b062a0afc4c2ceab059c450b346c1644d02cc13058c240b042a0af84c09c0904dc0500860615880b006010593350b24681638942c08a82bd130b2a69d648d0ac812758d242b002855c013a6d82113a130afe28164d142c91a857e140272261368102c81282bc1205762615f4502c722858d350af8280ae84c2cb228d94350b2268563c93ac612157b1425722615bc13a6c82156803db1449360c906c0918d7a12e27c2455840b821011586241b104735f08c6bc89713d122ac005c10408abe9a013c130b0c8a1610d42c01a05832502762615f4902bf9a0584350afc68160c942be120040030afe6804e84c2bf9a057d240 11 2047 4 15 11 2047 23 8388607
def cc_74_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21606c0553aa15067347788710209be37c0ecdd83b0706e01c03536a0c8d362423546809b9302241e812802 0x5be24cb7a4616f04c0a00105ba230b88461708526df898dbb121b7203c4fc04aed1a4dd8232baa2937344cee3090db803259a0256d5182d813052a160b6aac16bc942d682e5b24505984811e0502d92302cb240b540996c1582d7a285ac05cb5a6a16b0542718285aa34059426012c0c2db2b0db4452b666c36c4d06d71292c9232a522a51dc4cad582f521052b5207d1b40cad2a2858a150b486a1674946d3924d98241b2c4636245416409157605dacc05c12008ad2924d99241b464736388c56389156502e08e04568d142c40a05a4450b404a3670906d111cd8c231b0e280b1848aba826d6402e08c04566cd42c69a0599250b0c2a0b144c2ca9182c4120 11 2047 4 15 11 2047 23 8388607
def cc_74_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b439129008658417867427406a56625e45e05a25814e54c138a3423403212a42812421861800e50e00a20a0081004 0x5e0450bbe6817781332122963b352c646818b494f12120e12231c0c2bd80854ef68a95e112ebba2464dc48adc02f5ae053aee0a52180ba3c81185a022ba828376c4e6e7098dcc1215b00257140c2eb8a4dd3131bb225371c486e20182d7012ba448170c102eb9a15d1242bac29d73850ae10215cb2305ac041748922e80ae2d5020282021748d02e08202d40100228a97408c2e50905c00305a6020044572ea22c5d3340ba24b17248c2e78b65ce158b8e2616fc1016901013f010b96480b44082df0105cb348b944b96f40c0a00102d0010b78060b3c082e61a4dc9232b9027d71c4cadd8192ce020b862737144a6de090dba01e28202570cd02e09205be120b824916f48c2e00ae5bc130 12 4095 5 31 11 2047 23 8388607
def cc_74_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xedf92d1722c0ab5a8691a4281a027189620882208096a4cd2148111350d034085200801880600000 0x2fe920dff239be64637bc4b88f09148802e0c00457d0d002f8185fd450bf46a17e0d02fa92005e030bec6801740c2fb1a05f4240bf68a17e8d42fb9a05f32400b80617d0902fb1205f6340be86817e0d42fb9a05f5250be64804744c2f81a85ef340c006a17f8d02fe128df9241be44637c44f6f709711c12290e05c16c08af59a85e6340af40a17a88e2f51a05eb450bcc6817a48e2f20ae5e734ebcc68578c53add027579042bc84a178c8c2f62295e8352bca68178857adc82f578052 10 1023 4 15 11 2047 23 8388607
def cc_74_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x85108208bd4782ec5b2b60684d01a02d741a800da9b032458cb01512a0504a010414c280500a00e61c003800 0x3101a761f342c3849d86490b058a75f7142b7a09d5f810b050a661d348c38461824570a2890144130bec2818691430c9a0614240bea2a050c4c2fa0a057d040c2c68585493b0a12160814ebe62856f013abe021623452c426a5878d030d92f618252c2e48384c903038af5f2152bbe2625084c2dd82f57b052c1e2738444a704090c8b01e0c802583cd030611860b230c1026018c083050a660a120c1849182c8c3048ae608130c2046183852706898e0712191403c18804b02a30604450c062997ec9070091cdf5231be025c47c48a44817061022 11 2047 4 15 11 2047 23 8388607
def cc_74_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0c502188f2d7903a15d00e806d3b681a0ad00559a79924c8e23e498b4acc56025312808484011b28d8039a1060800118042001 0x17a84f31f22863d24cc022a17a44f32022863f341c6c6818c094716120e3c239c30463814547000a85e812e29e2452480b83901163a239bce25c53848a48817071022c5e4838dc8e70a118de612e29a2452400b83801163524ec2229d7fc50ae2827588042c7269d8e0d0f1b1a162e243c684738cc8cf09918e1014ec082877f850af28975e012329824571013ad7821d8704291e05d1ec08c3781162f450c44681868900a589806e0300840418bd143159a862725029426047c480368181491300d80618bd1430b1a0614240bfa2a05204c08f0905860500d606010408318ab0630460c5c8a18a8d43109a0626250c304817f0580a389811c120b0a0c01a80c01f81062b350c3268189c9430a1205fb1500d20618ad1430c9a0616240bf42a161014020018629348c4046170017034010067030c4e8a187cd030a1205830500cc0618b114b151a961e340c504bd89894b12920e13240c1a2bd7e454adf82f5820528f40621940c3111a861f340c344a1850900a3098581050c448a187cd030b1205f815023a261600142df02657f040 13 8191 5 31 11 2047 23 8388607
def cc_74_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a419c49069009009008a38438407a57817807807616e46e06e06a25e65e05e05e05833523403402c412d101008000 0x197850330928660238cbe2a197453332928664151cc42739704864c00f076012cb48c19651432c0a6653350ca46813c01432a9a7652342c9c29d4dc13a77821651238ca268194d143291a8650238c9a29993894326920656451ca86a193cd0b260a753604e9dc085929183249a064804cd2e8a3a40d43439a1682251cf248799c8c72d8a7657143bda28592c4bb238919f5122a6a09d4ac10e7682149702e8f80461d408b20a2864424cb140a12580f3201a8645342c6c6818c494721924e26241c464637b04b8a88915b0051b120a12540b83a01149403cc8249389c9071f11ce1a231bd625c54048a49817073022 12 4095 5 31 11 2047 23 8388607
def cc_74_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8d702b3551a0b0f5eb3c1690d0198ad65a0ac9582474808c4fa1e13a2740c28bd1601941983002400400000 0x33fa2867d350cf64a08184c08f09007c030cfa8a19c4d03351205fa1509f40a005c0803d81867b450ce86819a49027c82807a030d02ac1a011833f22867c360ce66819e8983341205f915040a2604704827c02807903002c0419d4d433a1a066b250cd24808104c27b82853b04ccee69d9d0d0b3692766a242cc229d7e050a9d0274f60429ea0819d51433a1a8671250bee2804744c27a0205f61409e60819c4d0b38127669242cbe29d7d450a9c8274f2042cbc2999b8d733692865d14c4062408084c2fa0a066b450cd46a19a4942f98a0201130cf08a39d8d43399a1672251cde4a19b093b3412165c14ebe42859244c50009853804e9e208598c4e733094e5f12193203c1e004b3091865f1300ee04198cd433011865e14c 11 2047 4 15 11 2047 23 8388607
def cc_74_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x941ca02294f127803c01d08ced6703115880c405d2ae812a692141420810407473909c80d4850d22311007883c01168598092002 0x19a45430a0a02db130d448a5a80d4b4f92f69e252cd02a584c5016d09869d12ab8e0bd63014b5f229eb9352d66685ac097b57129ea8252d4a49da8c90f4e121667152c24284b644c2e302f5b1053b160a550c13a97021d01042d1e8a1a64932800284a403cd1c6a1a68d0b459a0681251d304939e89073c118e5612e41e2454b41467f8284a302e110045a588e72a89720e12294405c21c08b4992766614ec0228550813a7f02169534ed28687a2cd0b40121e92239d224679bc8c7328a765a143c002859504bb25091a0d122a8209d4b010e7e8214a102e8fc04621808a5001e68f249cf6483a288e735918e5312e41824527c0b84281167f241d184739a48c72909720b12293c05c21008b2889e68a450d124b97fc5032809e68e450d1a6a3a2cd4343128e7e241d104739a08c72c8a0dfe140c9e25c82848a4e817083022cfa6a19a8d033d928669240bfa2a02080c3429a4677230a800b82040834322967c352cec681a1097b3d129683241cde48199057afe0a953f05e9f80a51f40c44001867f450cea6819ac9010489807f0300320419fd143389a0669240bf62a08204c08f8904fb0500fc0600600810389807d030 13 8191 5 31 11 2047 23 8388607
def cc_74_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xebbbdb786b4d617b6c3580a893d67842d804f4dbb370686bd5692854c4980e51a22e6458880e312a1c812802 0x35e9b06b8350d6a681ab49835112869e240cf02c188c542f90a02e7130b2c0c14301426c8206a1250c442a17e05010209850b0509b60819dc5435e09c595050a8e099af51475d9a76b5342d4c49da8090b3b0a8621142d742648004c2d9028d94050a8c09d42810b56128675150bee2805184c2c98284da040d6e2918804c2e502e509030ce82a187c5008e898592050a10081ae114b5b1af6b5352d624bdaac94b398a961e140d682645084c2e482f591052a5e08341c1030e8a02e6120c38260514482830186b2349d6246586c4c97289054503ea0a0659c8581720a06af128d586a1868542fa8a02e3130a080a17d8500a20986ac450ce22a1864500a1898503040ce02a0b8848356a28eab342d5449da7890b378a86181425c2261aa44aaa2027502042cdc2a0b80483368a8203120b200a1a9cd7b5312966c1525be24172017ac78296171505bc281a904a3509a866b150be6280b744c2c70285f4140404261a85143350a86161404022616341430a8982dc120 11 2047 4 15 11 2047 23 8388607
def cc_74_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x832bb35b52ce66512f9949aa024c226012849213f51d14d4a6a0286928c9404a022191008803e31f00f807063801c00e00646019 0xdb46a19fc5417889814d120120061b7d17b6f2296d9352dac4bdb4094b3f0a92f0130d98244530482e982f59c05290006223c0c36d2286ac340d424817e85410489814b1209ba0a01140c00e0106da450c562a08204c0a509051205003604081c4c0a48906da450cfa2a08184c0a409059b050088061b715836da306d9450d56681a809033e0b062a15040a26051c482cd030511050086060068083148a02ef120daa290bb8482e802e08e020daa681adc8c00882e6d7358dac681ad88c36a0ac6281405da24173c1b36982c51004011a04189c5417609811f120a1e0a02300c33d8a82eb13023c241664140458186d1460da08a1ad4d034f12067a160c4c2a0ba84c08e090598060a1c0a02280c36781400c020c4a2a0ba4503658986cc450d68681b2c903648ae6c813c854259b181336281642a01cd860d9b081736081e6e2562dc08c5b751436c1b16b3340da44ddb3898b66920e9c240cf22c5890541740986ca12226e2417341bacb831530051a1a0a11fc0c4448186c702ed88053b0008a32810803020 13 8191 5 31 11 2047 23 8388607
def cc_74_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x93943360c6ecd703359579ab445812c01584aa14b5240d200900451a2811408434202100fc67e03f01f80f0647916688180da003 0x70b452e126bdc1cd4f821a96f8253dba483c048e77f919e9c231d0e2a58c8501808915d805eb680a768414a5801748302313c045be91837ca286dc360d7a681ab4903188b05fc15060026083c4828b0304de05013a0601200817f89820e120138061bf117b7ca296db352dee4bdb4494b180a92fe130de0244834482a982f51505290406226c0c3509a05fd1505fa2608304804d018047020db46a18bc5417e09820b120132061be95837ca306d9350d40681b409434f120686160c5c2a0bec4c1050905a00601300601180837a8a42fa120aa40b825c083428a82f9120dea6a1af08c0080266f7360dec691aec8c3420b06f41485f024167c182a882e6f304812c041a0c5817b8a06ef130de08c1ae8d03779206ed16cdd82791084b3750266e902c884039b9c1b37302e6e503cdfaac3bed1837c2296d8352d72681bc897b671296f1241d50481a08583168a92f6130ddc2447d4482d9830d9e060aa00bd45014a40818895030dd605dba00a77201146d021064041b851836f2286dc360d70681a88903408b05f91505ea260544482ce8304dc05012806007c083561a05fb1505e82605404804981801e020dc2ac1b791436d9b06ab340da24c1a78903400b062c1505e626053c4828982809203003a040bc84c0a7090091030 13 8191 5 31 11 2047 23 8388607
def cc_74_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b1b965c80dc46e030b57c4b265902b0d4c6a224b325812066d23601910c804ad2310e987403431810c0039416309101980c0003 0x39083672005ce3e059c64d83859a872f342e08681bf498771128f2b249d9c483af88c74b8b0642150e522857b4501860915b6061b4c0c14cc1468e02872604ee44093c7810a90820ccc04097205c29408b208a871c128a360a12e00f370928f1b249da2483c508e756918e40150e3428580050185891532051a340a12dc0b852011696150614261bf09478c11ce951506122452d80b851811694160c7e2a1c584e31f0a8601140a320a1a4c5431e8a0714451e2649da485431e0a155604ea30085a4458184098711128e328a3c5cd3b8a9a1f04342df64a3b8090f8911cf10233d50463a405431d8a1307122aaa09d4c410e8b8214b502e90804628808b478a870e128b4a0a12d00f37d128f0d249da0483c0c8e751118e8e150e182857f8501830915b5051b480a12cc0b85081163a14060a261c289276f918e391306082452c80b85001168d160c702a1c204e3460a8637140df24a3b789078311ce9e231d162a18d85038289d30312296205c27c08b450a85ff140b460a1a245431a898703452e044bda2054b1a0a05d905eb440a58cc54181098700128 13 8191 5 31 11 2047 23 8388607
def cc_74_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08638608608608038007a37a07a07a07435cc3923232e22a228114a1400e30e00e0083080080061003000000000 0x73f46073e16073d06073b05c73a04c73902c7374505de1404be04073506c73405c73302c74c56274b4517493627473427442625dd24274216274014273c06e73806273604e7320428e64528cf3538be3418a325388f24185b2338061525dc13230d1227ef05e7e40537ad05278803e7720334bb03274d02e7310230fd02269a16064515072a14069915064414071c35070e34000e02c71b46070d45072e24c69816064315072d1285a706051d0504ba03c72c02871a36070c35072a34072836c72735c72334c00e02c72504c72402c72301c 12 4095 5 31 11 2047 24 16777215
def cc_74_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xe47073b98bada69948a0d0257289446a3111732bd267b3c18cc04b2412066300d8600600 0xe128ec28a5d7cd4baf12f75d252ea20a5d6cd27aa9a0f5313eea007d5e80cbab9a0756450eaa6a1d648e3a90a6757248eac8a1d54d42bc820753450ea46a1d41143ad228758351ea8683d444fba781f578032ee08a5db0d4fb39a0f6215eeb827dd3814af081974a360e8c4c1cfc1b3a41a85e0250e6e0b9d29583a2930743160e908a177c903a08a0746560e8a6c1cf81b3a19b012813ce7a0d9d04d008009e4be04c 9 511 3 7 11 2047 23 8388607
def cc_74_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c12ce584b096120e4048090114e284236d8d457b2b4542954dd1a12c8544990d61642c05809208a08810002 0x3bf2304e214cef40d9df1183bd8b077a060ef00b9ddc0f3bb01677435061e2604000c3c3ab1785462f086a3e08d07bf93130e232efa2c5d004cbbc837775062ee607dcc80cbad82876f351ee2693da0d07b089f75a050bd8065db88e3b00a65eb040af40617a80c3b722876b34001c249d64142f481876f560ed48a1da0d43b691c76616cebe299d744f3ac0305e8040af0061d5c103b592476415ceac0a15e4102f3818755050bcc081da914bb49af768352ec62bdd5014af2820764340bc8061d90d42f1818766251eca493d74907b1918de2022ec06a1d4c143b0228752050 11 2047 4 15 11 2047 23 8388607
def cc_74_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xf56fb55a8cd663236db4516731c8c44620fb7c3e1d4e870ad8fe633012c66300d8603003 0x1e401418a0107a335ef404a5e7c57bcf0a978f052626041e6c943c702879b450f1a0a003c4f3ce22979a252f322bde6054bc6029796149f20283e384a7c580f213012f24281e44943c691c790150f28299e48933c8928790150424041e39143c692878b450f2a8a1e4c547c78a0f8c129f1403c84404bd5a297a925ef482a7e74507cb894f89052624025e19183c093077c06cf0cac1e00983bf0b0783450622481dd0133c1a28310240e82281e05583c023077b06c 9 511 3 7 11 2047 23 8388607
def cc_74_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21442884c5981302424628c110a204407ccf81f03e072aabd48a36460794d21822e2494450620c01440a001 0x4d614cef40d9ef8173de81e7bc02cf746c1ee4d418f898112030f6c8a17c0103db2285ef040f6e6a3ed4d07da09f7b313222425b7b80c88909e73d06cf620b9ec0133d78167e2351fba683f68947ea120fc7233bda264c7848be201ffbf03ef760673300cbdc017fb202ef5c04643c08bcb0287a8151f58293e78507ce094f9505063a025e9c547d50a4f98141f46262c7004bcd91c7a614c63604084c043d112031a020632021e991400791a7a1140f280a0c60043d42b07a736cf404a1e688e3cf0a87a514cf30271e4c1818b810211010f444a0c58083c90207a235cf42499e4414109010315010 11 2047 4 15 11 2047 23 8388607
def cc_74_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xe059ab0adf2ab5416804979211c9ed38566ac856aac14ea98528a144027c4da0ed1c03805208210018830006 0x3efa285ff140fc08a1f70947e9120fde239f904637f8501980917c504df6a05c48c08be89a87c9340f9a4a17f4541978987d825065c241f71147eb9a87d0342fb649df2c90afe0a132d130f8609d37810bdd01efcf350f98681f28942fd8a832c130fb069df30d0beb1277c9242bf4285f0813a6e8217d6250656241f65147eb9a87ce342faa49df2090afc8a132a130f8209d37010bdc81efcf350f944a0ca44c030890122030fa26a1f349419409806012024206017c483e8a287c9250bf02801784826d82005d120f9e8a1f30942fb8a005c1209b4080c9c4c2fb0a07cd450f986a17d450193098325130be8281f29143e49a85f3140648261f4d183e92287d0360f9c6a1f2c983e41285f214064626016c4826c820120030f66058030083e32307c5450be2281358103e1128322020f844a0c840826b11efc3151f82283f004a7d9890b20012 11 2047 4 15 11 2047 23 8388607
def cc_74_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe5786c3562a49482815009892c650c55883089c53175c6b8159a8350094d282234407cc9e1120f41c003800 0x7f724034002033f0107fe3497f62327fd13e7f113260d03233e0207f724033d0207f92487f515c33c0200640107f934060c0307f73487f415c60b03006301033b01060a0200114547f52307f413060902033a01001115c6080303390207fb3587fa3407f82587f62407f316c7f21587f11406070303380200620108042498022317ff1497fc1317f01236060223370127ed56060525077e1507ed5606042507e805c7ea4603362407431407ea4603352407e604c7e84506031404e20407e63503341301280307ee4617ec4517eb3617e935160224233323277d1427421327e704e7750427e503e7380327e14506011407e04507d92517d32417e32397cb2316001403321227c604d7b702e1250227e12497cd2417df2397ca2313311227b602e124022 11 2047 4 15 11 2047 24 16777215
def cc_74_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x9209208e28268208208207c37c07256c36a16a06a06816046006005c25065005005004a32722601c51a10e60a20a0005 0x81e45081d24082545082415181f14181c12974f01e15301281a56081945081805c81634981234180e13e78b03e4f00328134508123504ef04081123881134081345081235081023880d14c80e45080d34081545081435180f34180c13e78a03e4ee03280a56080935080805c85445085035184734184225183824182723381b13e81713357713280b12e80712321012278903e77f0334ed03274e02e7440231520227fe1417fb1318051297f21213420126110308011497fa1318031297f11216100303410127f924060f0408013417f823280013e7f213260e032 12 4095 5 31 11 2047 24 16777215
def cc_74_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xce19c303e00be36d276c597ecf49bb37062cc41792965029c512a11402800da8ed1c0254318510a014020804 0x83034283d24e82924282214e58314279004e4f904282114c83b35c83a25082014c21c12084145183f35082f34283e25183c25083924e82824281f14e58214280913121b13078f04e4f804283545083035082925058114021a1300421204f704015c03001902083545083135082b25021913015b03001802021813015a03083545083335082e25021713004112015903083345083035082a2505801404f604001702057f1404f504083145083035082d25057e1400401204f40401580304f304082e45082d3508292504f204015703021613057d14082b45082a35082925057c14021513083756083646083445083236082f35082c26082825057b14021413003f1204f104015603001602082614982214181e12975001e15501282325082215015402082114c82114082325081d23882215082014c 11 2047 4 15 11 2047 24 16777215
def cc_74_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049023c6ed97603895c40e206c2b601666b205902a9121a8e13f41f80fc07073709b80cc84cd20310008003840f68498202008 0x85f06c85e04c85d03c88e56288c46288945088436287f35087726e87226287125186a25082716261214034313086612205a1207f006e7c706278204150104074703116603086302e86002985c02273202100302085a23981612e22312275b02e16502285724e82614e58a14279604e50004285934985834384b34185624985524383c24183723382513e81a13358913281512e80a12322212279503e7810334ff03275a02e74602316402284f45085225c4fe04075903c84e45085335184b35084125183624185123982c23181412e2211227800414fd04075802e16302275703c84f24982e24184a23982b23181312e22012275602e16202283524184c23982923181212e21f12275502e16102281113c84a45084925c58814081013c84e45084d35184b35084625183424184823982823181914158714080f12e21e12275402e16002283335082a34082e25082924058615015f03084435c84025079404c15e02084645183f35083234284525183c25084324e82c24282414e58514279304e4fc04274503115d03083135082d34082b25082924021d1304fb05079204c84034e82d34283a24e82a24282314e58414279104e4fa042 13 8191 5 31 11 2047 24 16777215
def cc_74_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0551282500a0138a68c3a7cae55a2b404fa90cfa9d230a58899930134240480900c6180300330600c001800 0x61d13034e12087b14834d1207f505c16b02087a14861c1307f405c50603087b34087a24001105c87e45887d34087c24087915861b13034c1207f306c87805850503016a02061a14034b13004212050404016903082e15034a1300411207cd05016803082d1506191400401207cc05050304087656087545087435086c25082c16061814034913003f1207cb06050204016703087302800c02061715034814086713086f35082b15057c1403471307ca05057d14021613086f45082a1506161402151307c905061513034612082915061414034513087045286e35286d25e86c25282815261314034413086b12a7f105e7c805286945086835086725086514c86413c42a12c86205c86102c42a01c 11 2047 4 15 11 2047 24 16777215
def cc_74_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf05936c05546aa0538e88b402a004b2a5052238b34582206ed2696b19959aa634e2a0b4ecc649301151875a2e6141890834a00d 0x8a145189f34e87434289324e86e24283f15062a14289e13221b1307ea0517d70507a004e51104262914035e12089c34988223262813235d12079f03e51003283e16035c14089a12888135062715058314035b13050f05083d15035a12089845188034289724e86c24283c15062614235913089612a79e04e50e04283b15035812083a15021c1207d605089435e8932528391523571207fd05e7d50526251503561408911288a245389d35287f34289b25e89925389525289224e89024386a2428381526241423551307fc05e7e90537d405279d04e78404350d04288d46088a45088836088035087626086c25083716062314035413007412050c04017103001f02088135058114035313007312017003001e02088d56088a45088736088335087025083616057b1403521300721207d30604d904016f03001d02035113007112016e03088635083515035013007012016d03088b45e88a45288535287d25e87525283415234f13086912206f1207fa05e7d205274803116c03088645062214021a13006e12050b04001c02088645088135086f25058014021913006d1204db04012203001b02021813006c12088645083315021713006b1207d105012103088856088746088545088035086e25083216062114021413006a1207d006050a04012003001a02088135083115057e1400691207cf0504da04062013006812050903057f14006712088145083015061f14006612050804088345288235e88035287c25e87425282f15261e1408681220651207f605e7ce052783041507040 13 8191 5 31 11 2047 24 16777215
def cc_74_69 : Nat → List (Nat × Nat) := unpackCursorV4 0x879420dddad4d6432f9549a9e34b224892408e24609e28f007803919c80e406c33601b00cc66603301980c062f90a68218100004 0x8cb4528c935e8c73538c43528b82538892418c12398bf23386a23184715263214036b12280205e7ec0537dd05276702e74b02317b02236a13022312017a0308bd4598b94518883428b624e8762426311423691308b01222221207a804e51604274a0311790308ba5608b94608a13608873508982606301505851403681302211205150504de04017803012502086f34058615036713022012017703012402088635062f15036613021f1201760308ba5608b946088535086e34087525086c24084616062e15036513021e1207dc0601750301230208451603641408af1308b41383631207a604c1740208441503621208b44508a024000f03c8b65608b535c89f2508431608b31383611207db0607a504c8b20381730208b056089e3508af2508ad16c8ac13c45612c8aa05c8a902c45601c8a706c8a604c8a503c8bc5608bb4618b845189d3508843428b72518952508b124e87224284216062d1423601308ae1222101207eb0617da0607a404e5140427490311720308ab02e8a80298a402273802110f0208a136088335087434089826087025086c24084116062c15058214035f1307d90605130504dc04086f25062b15058414021d1305120504dd0408401508a01387d80507a104c 13 8191 5 31 11 2047 24 16777215
def cc_74_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xca1b6ab60b60b03b00b00aa3aa0aa0a43a40a40a409e36d96c06446404ad4623a63a03433023001ca163122066060003 0xe02c8e25608cd4508e125c85116063c1408df1287e306051804076d03c8de0288dc5608cc4508db3508d926c8d824c72323c8d605c8d502c72301c8d306c8d204c8d102c8e45608cb4508e33518c43508bb2618a225188c2418dd23987223185016063b1408da1325771303711227ee0617e20607850415170408d703e8d40398d00327750314cc03076c02e17f02284f1508ce1287e105076b03c8ba2518cd2498752418c323987023184e1508cc1425871403701227ed0517e005076a02e17e02263a14036f1308ca24988b23163913036e12276902e17d02284d1606381508c813884c1506371408b925188a2418c623986c23184b1506361408c513a36d12276802e17c02284a1505881407df0508491506351308c34528c225e84815263414080305e7de05263315036c1308c0128 12 4095 5 31 11 2047 24 16777215
def cc_74_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00da3da0d43d40d40d40ce3ce0c83c80c80c80c23aac8728227667607036c26066005a337230316d103084042040002 0x8fe3401d613c55c04c8fc5608081507b10508fa06c8f904c8f802c8f646064814055c0408f406c8f305c8f202c9065619054619033529013428072526472428ff1528fd1428fb05e8f70528f504e8f10429f34519ea3519cb3439c125199c24396823380614264613237712295104e9460437ad04292f03e91e03355903290702e8f00231d302285a1503761308bd2518ee23985915037512277102e1820228581606451408ec1388571506441408e54518ea24e8561506431427ac04e51d0428551603741308e81288e43518ed3498eb3438c43418bc2518e92498e724389524188e2338541506421323731227ab03e78703351c03277002e74c02318102264115058a14051b0508e525989825188d2418e22398762316401408dc13258913037212278604151a04076f02e18002285316063f1508db14063e1408e012851904076e03c85215063d1308e04508ce340 12 4095 5 31 11 2047 24 16777215
def cc_74_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xa594465b4a188d011e23a2722e059aa9a4e49c12925040a788f01c23806c4b28f718624c480630c00cc18003 0x92e56192c45292b3619293418172523782329271528fd13292505e92105291f03e8f103281605091935191d34991734190d13e81505065603265503091845291b35e91735291215e81405265404091623890c14c6530404f003091523891115c8130504ef03081205065204065103081104091645091535000e12481004065003091956091846091736091423891015c90b14c90913c80f05064f0404ee03091135064e03091135064d03091225191024190f23990923164c02290c35080e05090c45080d04000e12890d45190b34290a24e90924280c04291c45191a35191334390e14e90813e80b04264b03290436080a2608fc06c90235064a2508f605c9045608092509001509024606492408fe1409003501e713c7b105c 11 2047 4 15 11 2047 24 16777215
def cc_74_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x84900a003c4744e45c0b355349c9382524a0904fa9872a6540918f31e030c6009312018c300600c00cc18003 0x93423893914c38202015501093c25038102093c35c93814c82305015401082205038002037f01082104093945000f23493815082004037e01093e56093d35c93b26093323893a16093714c93113881f05037d02015301093425081e05093445081d04000f13c93545193324293214e93114281c04294445194224e93f15193614393012981b04237c01292d46081a26092606c92d56081925092815092a45037b24092004c92a46037a2408fe14092845056d14c7be05c9265608181507be05092406c92303c92202c9203603791301d6030 11 2047 4 15 11 2047 24 16777215
def cc_74_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4b592a1540a09402714c29632862ac41754cdd81b005a6a8d502734e090d202132b8504730e012a1c830806 0x96035195823295f13e95313266203295924895615c39202007801095b25039102095b34895515c66103007701095935066003065f03039002038f01065e02001034495625095515065d02038e01001014c95d36095c34895a26095824895716095415c95314865c03038d02007601096625196423996115195e13995212365b02238c01294f56065a25094a05c94f56065925092815094c46038b24094804c94c46038a24090014094a46065814056d0409483603891301e703095046194e45194d36194b3516572423882329271428ff13294904e92104294703e8f703282605093e15194514993a14193512982505038701294115193d14194313993113138601293c25038502038401094135e93b25294015e93a152824052383020 11 2047 4 15 11 2047 24 16777215
def cc_74_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xca1b6aac5a2598592392078d7807807807237207206c36c06c06636606606606032f92c1206200165122101046002000 0x1004c98446c98336098226097f14866c13039d12095405c97e04858f03022802066b14039c13001912058e04022703082b15039b1300181207ca05022603082a15066a1400171207c905058d04082915066914039a13097c56097b46097a3609792608281506681403991300161207c805058c04022503097802800c02097646097536097426097214c97113c44212c96f06c96e02c44201c96c05c96b04c96a03c99b56199946099645299336098c35298b26198526097d25e97725282715266714039813097312207512095205e7c705292904158b04090103122403097002e96d0299690228f102103202066603096014995d13196712995712166503039701296315195c13196512995312139601295b24039502039401096334995a23296213e957132664032393020959240663040 12 4095 5 31 11 2047 24 16777215
def cc_74_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xb905b0e77320d8d1c035e8cea5686b1197c6a4d4c323191047693911a149da4831f28e8860a2c216006282840c40220100080002 0x9a005c99f04c99e03c9bf5609be4619bb4519b836098c3429b72619b32609ab24e9772428381506791423aa1309a712215212094b0517d405093604e5970429030312300309a402e9a102999d0228f702110f02099846099745099236098d35097c2609792508371606781403a913008812059604022f0300480203a813008712022e03099a45e99745299135298325e97b2528361523a713097612208612095d05e7d305290203122d03098e3504f71403a613008512022c0300470209903508351503a513008412022b03099856099746099536098f35098a2608341504f11403a41300831207d20504d904022a03004602098e3508331504f61400821207d10504db04067713008112059503099545299435e98d35298225e97a25283215267614097512208012095a05e7d005292a04159404099045067514015c13007f12059304004502099045083115015b13007e1207cf05012203015a13007d12099045098e3509892504f414015913007c1204da0401210300440204f514007b12098e45083015067414007a12059204099256099146098f45098d36098826082f1506731401561300791207ce0505910401200300430206721503a314097413098935082e1504f21403a21307cd0504f314015813098945082d1506711401571307cc0506701303a112098a45298835298725e97925282c15266f1403a013098612a95705e7cb05266e13039f12098114839e12095605c22902098014866d13095505c590030981350980250 13 8191 5 31 11 2047 24 16777215
def cc_74_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5b71abacad88d04da6b1358aa895020a388688b21602c05089889a120240480630c01801983006000c00000 0x9bd5609bc46099135098834097b2509792408411606801503b51301631207d90602360301250209893504fb1403b413016212023503012402099035067f1503b31301611202340309bd5609bc4609ba36098f3509b626067e1504f81403b213016012059c0504dc04023303012302098935067d1504fa14015f12059b0504dd04084015015e1207d80509ba4519b934e9883429b024e97a24283f15067c1429a912215d12094c0517d705093b04e59a04283e1603b11409a813098e35067b1504f91403b013059905083d1503af1209b645198d3429b524e97924283c15067a1423ae1309b412a93a04e5980429af1383ad12093904c23202083b1403ac12083a1509ae1387d605093804c9af4509ae25000f03c9b25609b136c9b02608391509ad1383ab1207d505093704c9ac0382310209aa5609a93609a82609a615c9a513c45612c9a306c9a202c45601c 11 2047 4 15 11 2047 24 16777215
def cc_74_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0ee0ea2e81d4ad40d40d40ce3ce0ce0c83c80c80c23c20c20c20bc38b970d6c26066005a35624a64a04432121a300d 0x9de4509dd35000e02c9e15609e04609df26c8481506881409dc1287de0505a204091403c9db0289d95609d84609d73609d525c9d424c72323c9d206c9d102c72301c9cf05c9ce04c9cd02c9e85609e64609e53619e23609ca2619bb2519962419da2399772318471506871409d61324ed1303c012294e0517dd05092c0415a10409d303e9d00399cc0329210314cc03091302e2390229ba36099535097a3409b626098a2509792408461606861504fc1403bf1307dc0605a00504de0406851403be1209c93499942326841323bd12094003e59f0328451603bc1409c71288441503bb1209c535e9b92528431523ba12096205e7db0526831503b91409c31289ca4539b83529933429c825e9c62539b32529c424e9c22439852428421526821423b813096105e94d0537da05293f04e92b04359e0423b71301651202380309c04599bc4519923429b224e97c2426811423b61309aa12216412093e04e59d042904031237030 12 4095 5 31 11 2047 24 16777215
def cc_74_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xa71cdb22650e28134081f86f827633b01cc6c325f12c99640ac354127193809633991b0ca5a4c31968b0c5042800a50310088002 0xa01350a002509ff150a0d462a0c452a0a362a08352a07262a06252973162866152a0206e9690629fe05e85c052b5d453b4f352b3e342b11252adb242acc15eac1153a9a152a8b14ea79143a4414296805385b04369b0313cc021a0e0199fd01300201185a1503cb1309c02519fb2398591503ca12291d02e24002285816069a1409f91388571506991409e94519f724e85615069814294504e5a70428551603c91309f51289e83519fa3499f83439e23419bf2519f62499f42439b324199b2338541506971323c812294403e92e0335a603291c02e90602323f0226961403c71309f224999a2316951303c612291b02e23e0228531606941509f01388521506931309e74529ee25e85115269214096705e7e30526911503c51309ec1289e64529f135e9ef3539e23529be2539992419ed2399eb2339852318501526901403c412296605e9500537e205291a02e90502323d02268f1505001405a50509e92599b62519982419e123997c23168e1409d91324ff1303c312292d0415a404091902e23c02284f1504fe1407e10509bd2519e724998a2419e023997b23184e1509d81324fd1303c212294f0517e005091802e23b02284d16068d1509d714084c15068c1409bc2519972419e423997923184b15068b1409e313a3c112291702e23a02268a1409de1285a304091603c84a1509dd1287df05091503c849140689130 13 8191 5 31 11 2047 24 16777215
def cc_74_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4622f578bc5aa8b32984a6511a8c46214e557a4cf6783198096330d8603018018000000 0xa1d350a1a130a1b350a1a230a1f351a1e349a15341a1c232a19132a14250a1215000d038a14450a11150a12450a11250a17452a1635ea15352a13252a10152a42453a3e352a39342a2e252a20242a1805ea0f04ea0b360976160a0506ca09350869150a0105ca0b460975160a0406ca09450868150a0005c97416004a128a0306c8671500211289ff05ca05360a04260a03160 9 511 3 7 11 2047 24 16777215
def cc_74_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xf376779b1d15dad34ca449641198c40e00f96730548a04ca0d00802e960a250281082c02 0xa40451a3f34ea3a342a35250a29242a1304ea34240a33250a22240a3d148a1d05ca28230a32250a27240a3c452a3b35ea3a352a31252a26240a1c05ea34340a33350a32340a38148a1205ca3634ea32342a3024ea23242a1104ea34148a33450a32350a22240a30250a37451a35350a31342a2f24ea21242a1004ea2b340a2a350a27340a2d148a1b05ca2b148a2a450a27340a23250a2834ea27342a2524ea22242a1a04ea25230a23350a22340a2c452a29352a26340a2425ea21252a1905ea1d240a1b140 9 511 3 7 11 2047 24 16777215
def cc_74_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c334660cb19612c2584b09612c25846573ad5199330624c41882f25e0a5948290520914af9050d41440a001 0xa57014a56014a55014a54014a5705ca5604ca5503ca5402c00d01ca5e15da5d14da5c13da5b12d97905186c04169e0313cf021a5a01aa59019a58018a5301600c01186b15069d1403ce130004120a4f350a4d250a4f450a4c250a4d450a4c350a50452a4e352a4b252a4a05e97805200401d004128a4806c9ff05ca4704ca4603ca77452a72352a6a252a6615fa6415ea5f153a5215297705386a04169c0313cd021a5101ba49019a45013003011a41350a3d340a38250a2d24000d014a40360a3c350a3a340a37260a2c250a21240a43148a1f06ca1705ca1504ca2b240a2a250a23240a41148a1405ca36250 11 2047 4 15 11 2047 24 16777215
def cc_74_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d0573a87232313ca780d5da8332534a4113a2036e6c0d81921f43c0780f01682c02b0500a014028005 0xa7e14ca7d13ca7c0186a41403d5130021120a8a562a88462a85362a83262a7f16ea7b1628710516a30413d4031a06021a7a01985c011a76450a71350a75350a70250a6915d97c051a780497c80416a20313d3021a5001901f011a760497ca041a7403958e0313d2021a4f01901e011a74450a6f350a75450a6e250a6815d97b051870041a7303958c0313d1021a4e01901d011a710497c90416a1031a6d029227021a4d01901c01186f041a6f03958d031a6c029226021a4c01901b011a6d450a6c350a70450a6e350a6715d97a05186e0416a0031a6b029225021a4b01901a011a69460a68360a67260a5e160a5e45da6504997804186d03169f0213d0011a5e26ca6315ca6214ca6113ca60018 11 2047 4 15 11 2047 24 16777215
def cc_74_84 : Nat → List (Nat × Nat) := unpackCursorV4 0x9612c2584656fedc192b1156cac132a604a27d8e91d03646c0b28f71863004989012018c300330600c018003 0x33128a0306ca9e05ca9d04ca9c03cabf451aba342ab2242aae14faac14eaa8143a521429850518720436a80313d9021aa701ba9f019a9b013032011984051a9904997e0416a70213d8011a95250a94150983051a90039a9702958f0213d7011a8f039a95029590021a93019229011a93250a94250982051a8e0396a6021a92019228011a8f250981150a8f350980150a90352a8e25297f152a8d05e97e052a9835ea96252a9115297d053a8c0396a50213d6011a89460a87360a84260a89560a86360a8216ca87560a86460a8116ca84560a6325ca8016ca82360a81260a80160 11 2047 4 15 11 2047 24 16777215
def cc_74_85 : Nat → List (Nat × Nat) := unpackCursorV4 0x98115e28432734e4193b2056eac1582923f47c0f81f03686c0ab1502a0540828c41442804108010018830006 0xabe0497cd041abc0395040313dd021aa5019047011abc450ab7340abd450ab6240ab014d98a051875041abb0395020313dc021aa4019046011ab90497cc0416ac031ab5029169021aa3019045011989041ab7039503031ab4029168021aa2019044011ab5450ab4340ab8450ab6340aaf14d9880518740416ab031ab3029167021aa1019043011ab1560ab0350aaf250a5d150a5d34d987051aad0398730316aa0213db011a5d25ca8016caab14caaa13caa90189861606a91403da130033120aa5350aa3250aa5450aa2240aa3450aa2340aa6451aa4342aa1242aa004e87304203301d 11 2047 4 15 11 2047 24 16777215
def cc_74_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c80c239f29e09459218668607c57c07a16e66a26a06626605c54e74834804234204203c33c03c036330318c14200a 0xade4506b4140add04cb0d452b06352afd340af825eaf4253aeb252ad215eac6153ab215298c05387f0416b3031adf029adc023166021a20019a0801308901187e041ada0398780316b20213e3011ad6230ad5130ad104987d031ad80295050213e2011ad0039ad6029506021ad401916b011ad4230ad5230acf04987c0316b1021ad301916a011ad024087b140ad034087a140ad1342acf242879142ace04e878042ad9349ad7232ad2132acd0498770336b00213e1011aca460ac8360a84260aca560ac7350ac515cac8560ac7450ac415cac5350ac4250a631506af1403e013004a120acb561ac9452ac6352a83252ac315ea7b15298b0616ae0413df031a07021ac2019969011abe450ab9350abd350ab8250ab115d876051ac00497cb0416ad0313de021aa6019048011 12 4095 5 31 11 2047 24 16777215
def cc_74_87 : Nat → List (Nat × Nat) := unpackCursorV4 0xa608138007657607226666606606606036005275204474404404404022ca2632412402211a41a01a01051001000c2006 0xb0434eb03343b01342afb24eaf6243af0242ad514eac7143ab614298f043aff039afe033507031ae3029ade02316c021a26019a0901308f011afa039afc029509021a2501908e011afa3406b7130afb230af90498820316b6021a2401908d011af7460af6450af524c881041af3039592031aee029122021a2301908c01198e041af1039508031aed029121021a2201908b011aee350aed340af2350af0340aef23d98d0518800416b5031aec029120021a2101908a011ae9350ae4340ab5250ae8138ae8340ae9450ae4340ae7138ae205cae534eae4342ad424eab4242ae104eae2250ae1230aea452ae6352ae3340ad325eab3252ae005e 12 4095 5 31 11 2047 24 16777215
def cc_74_88 : Nat → List (Nat × Nat) := unpackCursorV4 0xc05be1be0be0bc1b44b40b40b02a46a40a409e37b27a07a072458d5614684604414403c422d2201851801800a70a0005 0xb1f34eb1c342a9324ea6c242b1804eb1b138b1b340b1d450b1c350b1a138b1704cb18250b17240b20451b1e350b19342a9224ea6b242b1604eb144606ba140b1304cb3a451b33350b2a342b2524eb21243aeb242a9114ea85143a6a1429930518840436b9031b15029b12023224021a2e019a0a013095011b0c450ab9250a2d128b0f04cb0b350b10342b01340ac8151ab8150992051b0e0497ce0416b8031aea029171021a2c019094011a2b128b0c0497cf041b09039593031ae9029170021a2a019093011ae8138b09450af3350ae7138b0804cb0b450b0a341b01340af7251af2250991051883041b07039591031ae602916f021a29019092011b05039ae502916e021a28019091011990041b020394da031ae402916d021a27019090011afc34eaf1342ad624eab7242b0004e 12 4095 5 31 11 2047 24 16777215
def cc_74_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xc72c60c60be4a4da409a59a09a09059006b36815885805804a748148040426d2601c51c01820c60c00c00c0063003000 0xb4b452b4935eb47353b44352b2a252afd240ad715eac9153aba152996053889041b41039b3f0335010313e4021a39019a0c01309e011b32450a71250a38128b3c04cb31350b3d342b2e340a87151a70150888051b3b0497d00416bd031b2002922f021a3701909d011b39039b1f02922e021a3601909c011b2934eaf3342a9524ea6f242b3604eb3834eb37343b2e342b2824eb24243af2242a9414ea86143a6e142887043b35039b34033594031b1e029b1402322d021a35019a0b01309b011a34128b320497d1041b2d03950b031b1d02922c021a3301909a011886041b2f0394db031b1c02922b021a32019099011b1b138b2d450af1340b1a138b2c05cb31450b30351b2e350b23241af0240995051885041b2b03950a031b1902922a021a31019098011b27039b29029595021a30019097011b273506bc130b28250994051b260396bb021a2f019096011b24460b23450b2224cb1d350b1c340a6d250 12 4095 5 31 11 2047 24 16777215
def cc_74_90 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b53965c80e406e230b57c4b265902b0d4c6a224b325812066d23601b00c884ad2310e987403431a00c0839416309101980c0003 0xb5a460b4c450b3b360b0e350ac0260a78250a43128b6104cb6003cb5f02cb59360b4b350b6f342b44340b3a260b0d250b6d242aeb240acb161abf160a8a151a77150b6a14eb66149b62142a7b141a5214099b06188e051b5e0497c70416be0313ef021a420190a5011b0c350a76250a41128b5b03cb0b250b5c242af2240a89151a7515088d051b5a0497d3041b540395960313ee021a400190a4011b393503ed130b3825099a051b580393ec021a3f0190a3011b37260b0a250b56238b09350af3340a74250b36250b08240b54451b35350b07342a9724ea73242b5304eb343603eb130b5103cb59451b5734eb55343b44342b33250b06242a9614ea88143a7214299905188c043b52039b5003358b0313ea021a3e019a0d0130a2011b32350abe250a3d128b4d03cb31250b4e242af0240aca151abd150998051b4c0497d2041b4303950c0313e9021a3c0190a1011b053403e8130b04230b4a04988b0313e7021a3b0190a0011b30260b03250b48238b2f350b02340b2e250b01240b4623a99705188a041b450394d90313e6021a3a01909f011b2d350af1340abc250b2c250b00230b43452b2b352aff340ad825eabb252b4205eafe3503e5130b4003c 13 8191 5 31 11 2047 24 16777215
def cc_74_91 : Nat → List (Nat × Nat) := unpackCursorV4 0x9078a38438407e37837237207207206c36c06634ec2b22432401e31e01e01831801801611031001001000a3062022001 0xba1452b9d353b98341b8d252adf232b8805eb7f03eb7b3609aa160b7706cade3506cc150b7305cb7b5609a9160b7606c9a8160127128b7506c6cb1400ff128a4704cb77460b76260b75160b73450add240a47140b7d562b7c451b7a362adc342b79262b782429a71626ca142b7406e99d062b7204e6c0042c43452c2c353c1b341bee252adb232be615ebdf153bc4152bb513eba3133a4413299c05388f0416bf0333f0021b7e019b710130fd011b3d260b10250b6e240b5c360b4e350b6e340b6c36cb6b35cb6734c00d018b6914cb6813cb6712cb6516cb6415cb63018b3c250b0f240b5b350b4d34000d018 12 4095 5 31 11 2047 24 16777215
def cc_74_92 : Nat → List (Nat × Nat) := unpackCursorV4 0x84ae29b8b34642c09532a04aa905022003e27c0e19c036255899130260448628a2140208400710e01c029005 0xb9f450b9c340b95250ae723000d014ba0560b9b450b99350b94260ae6240ab3230b9e138b8c06cb8504cb8303cb93240b92250ab4240b9c148b8a05cae5230b91250ae4240b9b452b9a35eb99352b90252ae3240b8905eb97349b91341b8f23eab5232b8203eb93340b92450b91350b95138b8104cb93148b92450b91350ab4240b8f450b96450b94351b90341b8e23eab3232b8003eb8a340ae2130b8a350ae1130b8c251b8b249b83241b89231ae0122b86350b82150b86450b8115000d028b82450b81350b87452b85352b8425eb83252b80152 11 2047 4 15 11 2047 24 16777215
def cc_74_93 : Nat → List (Nat × Nat) := unpackCursorV4 0x88b10218bd6764ec1c939068ab5d51aa04e69c13824348084d0821042078cf01e03c06ccc18cc1621580a001 0xbbf0497d6041bb9029bbd019232011bbd450bbe4509b0051893041bb8029bbc019231011bb92509af150bb94509ae150bba452bb82529ad152bb705e9ac052bc2452bc025ebbb1529ab053892041bb60293f3011bb3460bb1360bac16cbb3560bb0360bae260bb1560bb0460bab16cbae460a6224cbaa16cbac460bab260baa160ba815cba713cba60188911503f21300ff120bb4562bb2462baf362bad262ba916eba51628900516cd0413f1031b78021ba40196c0011b97250ba0351ba2349b99341b96250aea232b8703eae9240ab5230b9f138b8604cae8230 11 2047 4 15 11 2047 24 16777215
def cc_74_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4542a804979211c9ed3d07a0e51c8336660cc1982e5548a09402624c0819002004006d4678b10ac14002800 0xbdc450af3340bdb450af2240bd714d8980516d1041bde0395980313fb021bcd019125011bdc049599041bda03950f0313fa021bcc019124011bda450af1340bdb450af0240bd614d9b60516d0041bd903950e0313f9021bcb019123011bd7460bd6450aef240a5c140a5c23d9b5051897041bd40296cf0213f8011a5c24cbaa16cbd215cbd113cbd00189b41608961503f7130110120bcc450aee240bcc450aed240bcd351bcb341aec232bca03e6cf03211001d110128b7506cbc805cbc704cbc603cbdd351bd8341aeb232bd513fbd313ebcf133a521329b30518950416ce0333f6021bce01bbc9019bc501310f011bbf250bbe1509b2051bc30497d5041bba0293f50119b1051bc10499ac0418940313f4011 11 2047 4 15 11 2047 24 16777215
def cc_74_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xba3ba0b05aa3a81a80a80a619e49e09e09a28e68e08e08836526405a55814c64824803e53072a32a02432401e318300c 0xc01560c00450bff15cbfd349bf9341bbd23ea6d232bf503ebfa450bf9350a6c240bf8138bf8340bfa450bf9350bf7138bf404cbf5450bf4340bfc450bfb351bf6341bbc23ea6b232bf303ebf156089e150bf005cc14450c10351c07341c0223ebfe233ab2232bbb13ebaf133a6a1329b805189d0416d8033bf2029bef023230021b8d019b7a01317201189c0416d7031bed0296d3021400011afc230afb130be90496d6031beb0295100213ff011afa2406d5140be9341af92326d4132be803e6d3032bec249bea231af8122be704989b0316d20233fe011be4560af7350bae250be4560af6350be215cbe2450af5240a6214089a1503fd130127120be5461be3451af4342bad242be114eba51429b70618990513fc031b79021be001999d011 12 4095 5 31 11 2047 24 16777215
def cc_74_96 : Nat → List (Nat × Nat) := unpackCursorV4 0xe46e40de3bb2ba0b05b00b00a65a608138008007845ed5c14c84c04c03e73c13c03441ad1a01051000c2006000000000 0xc20452c08352aff340beb25ebd9252c1f05eafe350402130c1d03cc28452c2635ec24353c21352c07252afd240bea15ebe3153bd81529bb0536dd041c1e039c1c03350d031401021b98019b7c01317b011c1a039bfd029238021b9701917a011c0634eab9342bbf24ea71242c1704ec19349c18343c0b341c0523ec01233ab8232bbe13ebb1133a70132c16049c150437d70416dc033bfc029bf1023237021b96019b7b013179011c0f450a6f240b95128c1205cc0e450c13351c0b350bb0141a6e1408a10516db041c1103959a031bfb029236021b94019178011b93128c0f04959b041c0a039512031bfa029235021b920191770116da041c0c0394dd031bf9029234021b91019176011bf8138c0a450ab7340bf7138c0905cc0e450c0d351c0b350c00241ab62409ba0516d9041c08039511031bf6029233021b90019175011c060497d8041c04029b8f019174011c044508a0140c054509b905189f041c03029b8e019173011 12 4095 5 31 11 2047 24 16777215
def cc_74_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0c43c40c40be3be0be0b83b80b80b80b23aa4a62a60a22a018ca5b95a05a052438d3422862802232201e20aa043002 0xc3f560c2b450c3e350c3c26cc3b24cb6723cc3915cc3813cb6712cc3616cc3514cc34018b09340a74240b9f128c3003cc12250b08230c30450c2a34000d018c32560c29450c11360b07340bde260a73240b9e128c3105cc2f03cc2e02cc41560c28450c40351c21350c10260b06240c3d232ab2230be5161bdd160bb2141a72140c3a13ec37139c33132ba5131a521309be0618a20516e0041c2d039597031407021b9d01917f011c0f350bdc250b9c128c2a03cc0e250c2b242ab6240be4151bdb1509bd051c2904959c041c20039513031406021b9b01917e011b05340405130b04230c270496df031404021b9a01917d011c0d260b03250c25238c0c350b02340c0b250b01240c2323a9bc0516de041c220394dc031403021b9901917c011c0a350ab7340bda250c09250b00230 12 4095 5 31 11 2047 24 16777215
def cc_74_98 : Nat → List (Nat × Nat) := unpackCursorV4 0x8103e15e84f407813c01dc2e456b3b40d946c435f1af81706b80591a6b0ee47223331980c065c2283140094627210181b4006000 0xc61251c5f241c5e239c58231b16122c5b350bf5150c5b450bf414000d028c5c451c5a342c5924ec58242bf3142c6b451c69351c62343bf2242b15232c5d04ec5703ebf13608b0160c5106cb143506f0150c4f05c8af1501e6128bc805c6ef1401d5128a9d04cc51560bf0250bc8150c4f460b13240a9d140c55561c54461bef352b12342c53252c522428ae1526ee142c5005e8a4052c4e04e6e4042cb9451cb0351c91343bee242b11232c8914ec82143bc4142c7a13ec6d133a9a1329c10518a30436e303340d021c56019c4d0131d3011c1a35040c130c192509c0051c4b03940b021ba2019182011c18260b10240c49238c17250b0f240c42451c16350b0e342bc324ea78242c4704ec1536040a130c4503cc41351c4a349c48343c21341c14250b0d232bc213ebb4133a771329bf051c46049c440437d40416e2033409021ba1019b7d013181011b0c350ab9340a76250b0b240c3f232ab8230bb3141a75140c420597d90516e1041c3203959d031408021ba0019180011c13260b0a250c3e240 13 8191 5 31 11 2047 24 16777215
def cc_74_99 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2b5cab852596f20e404538a108e103f37e0fc1f83c3726b7160a664a27d8da1742a4504988e509408810002 0x9c50518b5041c7f0398b2031411011c042508b4150c7d451c032428b3142c7c04e8b2042c80451c7e24ec021429c40518b1043c7b029410011c78460c01360c7416cc78560c00350c76250c76450aab24cbd215cc74560bff250bd2150c7216cc7113cc700189c316040f1301d5120c79561c77452bfe352c75252c7315ec6f1529c20616f104140e031c52021c6e0196e4011bfd250c68351c6c349c66341bfc250b20232c5c03eb1f230c67452c6a35ec66352bfb252b1e240c6105eb1d240a6d230c65138c5b04cbfa250a6c230c64138c6005cbf9250b1c240b1b230bf8240c65450c64350bf7240b1a23000d014c68560c67460c66360bf6250b19240a6b230c63138c5f05cc5a04cc5803cc60350b18130c60350b17130 11 2047 4 15 11 2047 24 16777215
def cc_74_100 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83d80d80d80d23ca4c24be2be0be0ba2b81a4a7397016466405a55625604c53e73833803233202c32630ec0c1006000 0xca016cc9f13cb6712cc9d15cc9c14cc9b018b2d340abc240c65128c9603cc0a350bda250c64128c9503cc09240b2c230c96450c9535000d018c99560c98460c08350b2b340bd9250abb240c63128c9706cc9403cc9302ccae560cac460cab361ca8360c07250b2a240ca4232a6a230c86151bd8150c77141aba140ca113ec9e139c9a132c6f131a521309ca0618b80516f8041c92039514031418021c62019239011b29230b28130c8c0496f7031c9002959f0214170119c90516f6031c8e0296f3021416011b272406f5140c8c351b262326f4132c8b03e6f3032c8f251c8d239b251229c8051c8a0396f2023415011c87560b24350c8515cc87560b23350c76250c85460b22240aab1409c71604141301e6120c88461c86451b21342c75242c8414ec6f1429c60618b7051413031c53021c830198a4011c06250c051508b6051c810497db041c7d029412011 12 4095 5 31 11 2047 24 16777215
def cc_74_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43f02e46e40de3bb2b62aa6aa0a43a029469408e36b26434ad4432ad2432402020ca0c00c00c0063060060003000000 0xc18260b3d240cbf238c17250b3c240caf451c16350b3b342c8124eac0242cbd04ec15360421130cbb03ccae351cc0349cbe343ca8341c14250b3a232c8013ec79133abf1328bc051cbc049cba0437da0416fd033420021c6b019c5501323f011b3934041f130b38230cb80496fc03141e021c6a01923e011c13260b37250cb6238c12250b36230cad452c11352b35340c9025ebde252cb405eb3435041d130cb203ccac452cb735ecb5353ca8352c10252b33240c8f15ec88153bdd1528bb0536fb041cb3039cb103359e03141c021c69019c5401323d011b32350a71340abe250b31240ca7232a70230c78141abd140caf0597dc0516fa041c9903951603141b021c6801923c011c0f350a6f340bdc250c0e250ca6232a6e230c87151bdb1508ba051cad0495a0041c9803951503141a021c6701923b011c0d260b30250ca5240c0c350b2f340c0b250b2e240caa23a8b90516f9041ca90394de031419021c6601923a011ca7560ca6460ca5360ca325cca224cb6723c 12 4095 5 31 11 2047 24 16777215
def cc_74_102 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83c0cbe1b26b20a85a80a619a69a09058c28c08828807e57076a36a06435e35835805805805234c334c1120c2006000 0x8c01507001404bd130ce6562ce4462ce3362ca4262cdf16ec9a1628bf0516ff041cc9031432021cde019425011cda450cd9350c99251cdc249bd9241b43231cd302ecda249bda241cd8239abc231cd202ecd8450cd9450c98251c20241cd7239abb231cd102ec97151cd5149c93141c1f131b42121cd2350c96250cd2450c95250cd3452cd1352c94252cd015ec93152cdb452cd6352c92253c1e241b41231cd405eccf02eccc4609d9160cc806cccc5609d8160cc706c9d71604e0138cc606c4311304bd128a4603ccc8460cc7360cc6260c1d250b40240a46230ccd562ccb462cca362c1c251b3f241cc92319d6162430122cc506e9cc062cc402e425022d25452d0d352d0825ed05253cf6252c91153c1b141b3e131ce7129cdd123a441219cb0538be0416fe031cce029cc30234bb021424013c1a350423130c192508bd051cc1039422021c6c019240011 12 4095 5 31 11 2047 24 16777215
def cc_74_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b392704869012024043569ecc56b2d050aa0138a16420714d11a03046009a8c7126240318330600c018003 0xa5b238ce016cd0115cd0014ccff0189e31608c51507051404cd130ca9251c22241b45231cfc02e4340224cd01d4cd138cc606ccfa05ccf904ccf802cca8151c21141b44131d0412bd02129cfe123a521219e20518c4041704031cfd02bcfb029cf70234cc021433013cf3450cf23509e1051cf50497de041703031cec019cf30497df041cf10395a3031ceb019cf1450cf24509e00518c3041cf00395a2031cea0199df051cee0499db0418c2031702021ceb3509de150ceb4509dd150cec452cea3529dc152ce905e9db052cf4452cef352ced15e9da0538c1041701031ce8019ce5460ca7260ce216cce5560ca6260ce116cca5260a61238ce016cce2460ce1360ce0260 11 2047 4 15 11 2047 24 16777215
def cc_74_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf3be0b45b40b02a46a40a409e39e09459409028468408407e35b25a05055004653873232c314c0c40c0006000000000 0xd23149d22143bdb141d1c139d18133abd131cf2129ce5123a75121d20049d1f0437e0041d14039d100335a4031cd9029ccc02351a02143a013d1d0497e1041cd8039519031d1b019d1b4508ce140d1c4509e70518cd041cd7039518031d1a019d18560c2b250d1715cd15249bdc241cf1239a74231d1302ed13450c2a240d14450cad251c29241cf0239a73231d1202ed105608cc150d0f05cd1e450cac151c28141d19139d16133aba131cef129ce4123a721219e60518cb041d11039d0e0335a1031cd6029ccb0235170214390138ca04170a031438021d0c019436011c27241b4a231437122d0a02e436022d0b149c26131b49121d090498c9031709021435013c25250b48240a612308c81507081404e0130cab161c24151b47141ce3131d07129c9a1219e50618c7051707041cca031d060299cc021caa260c23250b46240a5b230a5b12d9e40518c6041706031d03019434011 12 4095 5 31 11 2047 24 16777215
def cc_74_105 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2cf01e46e40da5d62d60cc5be7b83b23ac3ac0a63a0388c6526025465404e34a23e63e03831521400a50a00a0005000 0xd43561d16452d42352c3d252d4015ec331529eb061710041d3303144a021d3f01943d011d15450d14350c32251d3d249bde241b54231d3902ecb4151c31141d3b139c2e131b53121d13350c30250d39451d12342c2f242d3814ec2e142d3c451d11342cb3251c2d243b52231d3a04ed3702ed104608dc160d3206c8db15056b138cfa05c44913055b128a9c03cd32560d0f350cfa250cb2260b51240a9c230d35561d0e452d34352cb1261b50241d332318da152448122d3105e8d0052d3002e43d022d54451d0d342d4f24ed4c243cf6242cb0151c2c143b4f131d44129d3e123a9a1219ea0518cf04370f031d36029d2f02355902143c013d2445070e140d234509e905170d041cdc03951d031d2d019d22460b4e240d2b14cd21450b4d240d20450caf251b4c241cf5239a78231d2902ed1f46070c140d2704cd1e350cae151d2c149d2a143bd8141b4b131cf4129ce6123a771219e8051d28049d260437dd04170b031cdb029ccd02351c02143b013d150495a5041cda03951b031d24019d1d249abe241cf3239a76231d2102e 12 4095 5 31 11 2047 24 16777215
def cc_74_106 : Nat → List (Nat × Nat) := unpackCursorV4 0x83638c9bc4d26690330d904bc65e02d8d264920442a200fca707351990c9984a11f30f8068a302180099430e12306183000c6003 0xd55361d26351d62341cba261c44251d6124172913245c122d6003e71e032d5f02e451022d54251d25241d74239d71233cf6231cb9151c43141d6c139d68133bc4131b5d1239f30518e6041d63039d5e0337ad03171d023450013d2445071c140d234508e505171b041d3d0395a7031d5c019d22460b5c240d5a14cd21450b5b240d20450c42251b5a241d4b239ac0231d5802ed1f46071a140d5604cd1e350c41151d5b149d59143bdd141b59131d4a129d43123abf1218e4051d57049d550437e2041719031d3c029d350235a602144f0139f205171803144e021d5301944c011cb8251b5823144d122d5102e44c022cb7151d52139b571219f1051d5003971702144b013cb6260b56240aaa2309f016071614056b130cb5161c40151b55141d42131d4e129c331219ef0618e3051715041d34031d4d0298d0021d1d450d1c3508e2051d4b0497e3041714031d470199ee0518e1041d490398de031713021d1b3508e0150d47451d1a3428df142d4604e8de042d4a451d19342d4814e9ed0518dd043712031d45019d18460c3f260d4116cc3e250aaa238d0115cd41560d17350d012509ec16071114055b130 13 8191 5 31 11 2047 24 16777215
def cc_74_107 : Nat → List (Nat × Nat) := unpackCursorV4 0x330615c21716abd239e70f2183e57c0e5593af3586a4cee1d030a6009a8c712618c19803 0x27ec28c77041462043af006518008e60a51c4b4828c248b5d817230022cc02a38945075dc94cfd0518ed083aea0a517c09e5fa60c494a17a29027e4b04761507bc28197c587120a8eb5941b6f263ae64a6d8890cfc0618eb0a3ac4105cbc18eb902971e0433ee1463a820b97031d70052e58087571a8e96b4172d265adc0f9cb0196adb51d2c683ade4fa7d828c7484172b067ada066db9205e8a38d00299ab4d834ada86803409f52c11d0541ebca06acb61d2a6a3ad6d06db5196b513eb622653e818639c28eb084145e043ad206514408e5e951c472836c24c759c94daf921d586a3a52d06d81196b293eb5f265aaed474a1a0e5e251c464836bc8cf5981f6b202e72a280f784e33e42622e9307af25178c0f3559b0693b50cf9681976983115285e3240 11 2047 4 15 10 1023 23 8388607
def cur_74 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_74_107 (Nat.sub p 3424)) (cc_74_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_74_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_74_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_74_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_74_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_74_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_74_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_74_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_74_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_74_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_74_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_74_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_74_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_74_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_74_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_74_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_74_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_74_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_74_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_74_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_74_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_74_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_74_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_74_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_74_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_74_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_74_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_74_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_74_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_74_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_74_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_74_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_74_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_74_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_74_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_74_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_74_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_74_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_74_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_74_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_74_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_74_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_74_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_74_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_74_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_74_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_74_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_74_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_74_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_74_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_74_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_74_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_74_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_74_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_74_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_74_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_74_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_74_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_74_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_74_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_74_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_74_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_74_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_74_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_74_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_74_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_74_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_74_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_74_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_74_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_74_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_74_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_74_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_74_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_74_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_74_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_74_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_74_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_74_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_74_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_74_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_74_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_74_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_74_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_74_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_74_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_74_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_74_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_74_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_74_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_74_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_74_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_74_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_74_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_74_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_74_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_74_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_74_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_74_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_74_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_74_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_74_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_74_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_74_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_74_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_74_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_74_0 p) (Nat.blt p 32)
def f_74 : Nat → Nat × Nat := unpackForestF 0x6bc019d75253aec0bb5d414eaf239d72253ae40a757919eb8029d6d27dadc0fb5b40ceaf139d69683ad24fb5a40ceaf133d67253ac80fb5949f6b202ed5e073abed0757d20eaf83ed5f05dabc0cc005a1eae019d55293ab4533554a1eac02ed55093aac13355421e97c51d53033aa04e7544176a8039d2f49da9a4a753414e97a43d4b093a8b1475241cea294ed468a3a8c13b5140ce97929d3fac3a7ed4b506b069f95ed3f033a5e48f4f524e9bc51d3b273a6e13b4e228e9c14ed3705da5e0a74c2b0e98352d30463a655834c02f69802ed2f04600290f4b40ce93149d2b299a4c50f4a417693049d27099a4c10f30e29692019d1f293a3e50f4841768f849d1f087a1d14347424e8d450d1b8a1a340674389ce8bd60d172b9a1c4cf45524e89450d138a1a240bb4381ce87d60d0f0b9a1c0cf30da9686019d09293a140bb42424e61a5ed06253a0c0a730d29e7b92bd030339ee4a73fcae67f94ccff0319ee48f3dc15e7e02ecf70539f01733e02667c02ccf704798694b3d424e74452cf30939e11433c628678039ce86a59dc1273a0af674c52ceb8a19d2d4b3a42f674019cc32539bd58b396b066f462cde6c59c1183381b0670260cde2dd9bc06730c91e6e249ccf8a59b492735e2866c450cd747399ed4b354a4e6785ecd08a59a5143341a966815eccf05d9860a7312b1666560cc48c5988d8b31118e63460cc66c198c9833103766202ecc30460028cf3041ce5d349cbf471974d0f2f42765d049cbb07997410f13628e5c049cb16bd96c8e32c5a9e5a05ecb10739640f32c419e26b51caf0b39255832b424e49460c926c39528eb2a41ce49360ca5ac194b183295b0649232ca24b99449332489f64f96cc9f2799244e726cae64d94cc9b0319244cb24eb0649c60c930d992b143255a864983cc930599240e7135a1e48029c8a4a391c0a72291ce45b51c8b07d9140e7134a7641c61c87ac19071472163064194ec8303389a50f20424e3dc51c7f0738f693b1f228e3e04ec7b05389a4fb1bab0e3c560c6e8a58ed1431b92963a560c6e2bd8e05b31c09e638018c6e2a58dc06713499e36349c578a38d4d7b15da8e31d60c638c18c6d8319228632350c632718aed0f17928e30350c5e4838bc8e715c2762c451c5b8a18b0d0b1612762c242c5707d89a06713ab0e27461c4e4a589c90b146b062705ec4f8c189c13b13409800943c4b073888d271251c622343c4709d8881271141e622043b718a58841670b6b0616b51c3eac187cd430b51961da6cc3b49985a4fb0e0ae61c13cc2d2738685b30d0a661a018c2d26585d5830b82e618450c2e07985c0b30b41cdb8b53c294858540f30a424e0e452c27093838d7b0951c60e353c224758440e7071a960fc52c1f0bd8380e70741e60e033b716838340e7055a4e0ab43c1709d82a12705421df7c50c116a38241730441cdf7b51c0f093811143021a8e06039c086a18131430242e604039bef68380c12700e28602450c030537de8faffeb05ffc50bff2b97de8ceff5a4df9c50bf36a37ef142fdda85fc340bf72717e6d06fd2285fa340bf307d7de0a6fc2b05f805cbef0476e294afb414df3a49beb0537ce8c6fa1a0df403ebe70936e257af8230df2560be08a37c5142f80a75f0019b712a77bc0e6f15a8dee049bd98a17b5142f641cde2b41bd68c17ad142f149fdea029bc527d7a0572f409e5e8018bc526778a06ef29a8de6450bca6837940faf140cde305cbc609978c0f2f1409db8952bc309376d14af0424ddb25ebbf093779142ef6285de019bb62a576f14aee6285dba52bb70bd76c0a6dc49f5d2562bb3ac174918aec2b05d8460ba46c575d182e91315d5460baa4c1754582e90b75d315cba627974c062e90b15d2019b71267744d26dfe295cf560b9f8a173c4e2dfda9dce148b998a5732d7ae65a95bfb41b9769371d142e549c5c7351b93291723142e45a85c7341b8f8a171c8fadfd295c4a51b89493714d42e2518dbf85eb808a570d142e01a95c025eb804a5703142e05a85c0152b7f07d6e2066dcab15b9451b7bac16e4d8adc9315b9242b758c16ea982dd4b05b906eb738a16e413adc409800933b5e6856dcd02d79215b5b6cb6b6b96bc53ad9ca65b393cb672596bc526d8cb65b195cb630316bc50ad7c265af83cb5f0596bc1267f629dad242b5b0796b4126d4228dac039b5069d6ac8e2d41a1da9c51b5309d6a00e6d441e5a80339fd6a569890ad341e5a6049b3f8a5694126cfdaf5a4238b3f6a768a8ead141cd9fb52b428a568417acfc1cda003cb3f0673fad0aceda159e04cb3b093625146ce41cd9a34eb3468766c13acd01cd9a033b126a1664126cae28595b51b2f073656d42cb22859605cb2b073624d0aca414d93250b276a164c0e6c4927591460b228a1644932c4921d8b451b1f69d62cd42c6a2858d350b1b6816344e2c59a158ba50b1748162c13ac4814d89c60b1309962408e7f529587342b0f09961c126b7229586049b078a160ed06c222858404cb070735b8d4ac141cd7f34eafe6876040e6bf9a158004eafe0735fc0ceb71a057e029af94615f4d02be424d6e25eaf58c15eb142bd52656e253af30735d8d42bc41cd76340aec47b5dad42bb5a0576029adc4a55c114ab9e28574340ae72715c0d4ab91a7572342ae06815c2942b851857005eadc0535bb142b742656e0239fd4855b40e6b35a4d6c029acd4655ac0a6b4d1856a230ad303359a4cab39a1568340ace48559c13ab3424cfe95eac2ac3595582b0a29563d60ac78a1584d4ab11a8562250ac22bd5840667f4a9d60049a9b8a357c126aee2855e450abb073536d0aae424d59c50ab7073566d02ad22855a340ab305353690aabeb0557b50aaf4a153653eab41cd4d94eaa92995524f2aa40c54d943a9b037541146a9628550342aa28a1544d02a812155004ea9b033538172a702654e03ca9b0273fa54aa6424d4635ea9705351894aa5414d49250a934a1524066a30a9546b52a8f6a151a94aa342f5460399fd29d4f558aa26b053d462a86ac150d1829e9b1542560a7a4c5500d82a0130540160a7a2dd4f85329f09e53e018a7a2c54f40667f4a1d3c049a458a54ec1269ce2853a450a7307348ad4a9c424d35c50a6f0734d6d429b228536350a6b05348a94a99e30533b60a674c148a57e99424d2295ea602b94c05329809e530018a452a74a657694ca6d2993da5325b4a606a94c0cd29818a540b94a81329501e52a02ca5302d48a54a9140dd25452a4f8a1494d4a93228526350a4a4a549417a9140cd2306ca4609948c0f291409cfe942a4329141f14e904a451fc51a3f69d41ed4a8f4a451d452a3a6bd474d4a83da151c148a2f8a346cd3a8bda851a148a328a1464d428bda1518250a2f49d41e94a8b4a4510c52a2b291455142885a9513b4ea27685442d0289518510a5ea226a1444d0288529507a42a196a3432d26875a850ca32a1a6a14348c28649950785ea108a5420d7a841a950a450a104a542314284528508152a0f09d3fa0667fa314ff452a0b8c13fcd8a826284ff3529fe4c53fc94a80db0501a60a032c13fc1ba7fda84ffa509ff2a13fc17a7f4098009239fb4733e8d267e49c4fa3439f749d3e89267d4944fa2438f08a33e49267adaf4f81389eb6a73dc97a7ad1ccf61289eb4671e0d467a52cce65609e7493399182731b0cf1a399e3275398d8276eb04edc609db4d93bb142775a84ed9289db0513988e675eb04ebc609d76c13984ca7512e4ea24c9cc07d3a21b2744164e60399cd0b939a132734164e60328f068738514e725a4ce125e9c725138494e715af4e124e9c325138490e3c128ce045999dac133b1866f2b04de46099d8a33731466e5a74ceb6099d4c33691466d1274da12a99d4c13595826b1b64d62609ae8a135c9426b09c4d603899d49d3515826a1b04d426099d24534a5726949e4ce82e9a20d93440b267414ccf05c99e09933c0f267411478243969ac333517a5a6304cbd609978c12d314a652294ca35e9696c131b582636304c845098d8a131d142635b04b4b529694c330d14a626284c33529864bd30c4aa5a5304bf46c97e6c12fc982601a84c025097e2912fc1225a52f4bc5609788c12f0d825e1304bc0289694a52e91825d1b04ba2609692452e25325c49e4b482e96e0d92dc0b25a414cb505c96a0992d40f25a4114782339672532a494659494ca92399626932c44fa548a8cafb5195f27d2a44e654db04a9b4895b6912a6982565a84a9a489532c12aa942554a84a995c9532912a448e3c0274a3c6194fac128f14651db0ca64609476a329518251c274a436094707d1e010e514a4c9845194327326093a501af4a015e9302a326f5824ddae49e35c9374c126e5824e22849c15093729926050e4c628c9a45093148526253a4c4a14981298f007d23f5864b6b048fc5291f6c325518247da0c9445091f2a524d58247c2f49106c9220792440b247c2949036091f07d1e00ce475a4c8445191b6bd210d46452b048a4609146c122b142455a848a23890868721e946445a8487a4190f47321053a42628c8645090968521293a4252148413e8f005d1e35863c630c825608f16a52051823c5a14803508f12a51fcd023c4a147e5608f10bd1f01b23e02647c02c8f10a51ed1823c42747906c8f20b91e40b23c4214780230010871dc8e639da4c761388e76871d493a39d24c741288e7486e6314a3952cc685608d06a31bd5823792e4704508de2511bc0a23411cc6dd608db6a11a04ca3613646c24c8d007d1aa172354164680398d10d91a2132344164680327316a719c4a233124c661428bf8a51949262fdaf4641388bf6a718a8e63149d45fb528c28a518497a2fd1cc601288bf466e62d062f62cc525608a48c31735822e6304524518a44a31655822c9ae45a4508b22711640e229127457d608af4a114848a2b0b645613c8a405d1521722a4164520298a50d914a1322941e4520227314a712114e27a28c5013889e69d13c4ca241a944e3498904bd1344a224129c4b45189649d12c4aa24129449b5e8934a512093a244944482437314830b958a236b042e46288a8bd11514a17228442d608858c110d1422162842e3628808a5100d7a2062844035285c6a10f11621e1a043c24087a6810f49021e0ac43c05885c4dd0e75821ce28439b508730510b898a17128c35c5286f8a10d6d4a1ad2f435a5286b2550b894219e28433b508674a10b848a190a643213c85c05d0c21721841642e02985d0d90ba1321741e42e0227314670b48e6155a4c2ab4385749d0aa92615521c03c508516a30a49721451cc03b5184f493091142121a8c262398486a10931421252e42423980768308714610d28c2235c84349d00e9460e628c2034e8396a10729460f52741ca5083a6b90749420e527403a41828ac10511820d6284144508338a1050d820c2284183508286a105b1420b5a84142608298a1052d420a52841425080746704c5260722840e1518204a1040542084a041014c81c28303b1420752040e12980727d0315820622840c05c80726702cd26032284063518108a1020d42045a040823880c68301b142035a040613e80725d011582021a840405c807246e6254a01494bf8249803252fe08c6001a0c0013e7f0292ffad25ff49f3f81317f16b0fe2d01fe5a03f8a587f7690fe2901fd1183fa1307f12d8fe2561fc4a03f81237310bcfcb185fb6b03f2c517e56c2fd5181f95a8bf44507e509cfccd41f941f3988537e3472f5cd45f8524bef4507df8a0fbc8e5eb9a0bedc517db49cf5c945f5628bec34e7d56a0fac941f55273d72417c88c0f91141f46283e43607cf8a0f90d41f32283e63507c84c0f93141f25a83e42507ae466f8b181f16283d703f7c02a2f84941f00a0be01297ae07cf78171ef01e3de02c7ae066f72d81ee5a83d702f7b36a2f6d141ecda0bd993e7b3264f5c0b9ebc2e3d784c7af058f5c08dcc4293d61497898a4f54525e252f3d2d607a56d8f4d141e94a63c495379e6bcf42d71e85263cf25279e2bcf3c549e24a0bcc45279b8a0f30949e60af3cc152789252f2c525e2a283ca14c78a2a2f24931e41283c815078a282f1b141e35283c512978b8a0f14079e242939883e773ac4f0d581dce313b9b517838a0ee6d05e02b03c04607734c4efd181dccb13bd46077a2c0ef4181dcc373bb05c776078eec0b1dcc313ba35077307ce620cddc5a4ba745276dac0edd141db51c3a735376b490ed1149da1af3b435274e682ec6945d8d24bb2350763462e9c579d76293b045075d6a4eba979d75293a713e75b692e9f141d651c3a7b51757490eab141d55a83a7b417528a0ea4d41d3c9f3a845074f07ce9c149cc4173995627328a2e95581cc9b13a4450732684e8b581d15b03992627436c0e64589d05a039914273d8c0e7a581cf43039906e7390b8e72131ce4163990627378a0e64139ccc3639985c733058e64109cc41180083371e684e58931cb09439602871e492e54d01c78a1393b6c7276b8e3c139c8c2639182c723038e3c125c7c3638f85c71f058e3c10919229b8e12871a492e34509c4228b8c23971069ce2c4e1c41a1b89c5171349ce208e5c44943882334646a4e1c4a1c3124b861426ff8a4e14925bfdaf3841386ff6a6e0a8e5c149d37fb527028a4e04979bfd1cb801286ff4668c8d09b92b0b7e45e6e48c0df3581be6303724526f36c0de6d21bd5a83799486f3090dc8979b9120b77c606ef480dc8489bb0b637613c6e405cdd2131ba4163720296e50d8dca171b941e3720224644a6d81589b86b03604626de8bcdbd149b022836cd606d98c0db5141b66283603626d36b0da6d01b55a03699586d30b0d809b9b3e30367c506cf050d80989b0120b65c506cb480d80489b20ae36413c6c005cd8a131b14163600296c10d8d82171b041e360022464486d3914daea28b5e1386ba69cd744c9a71a935a4526b7290d68d79ad1a935a13269c684d62d25ac51934e25e6af250d3894daa628b564506a9684d52939aa49534e2526a66bcd4c949a712735212869c486d3b149a862834eb5269d4bcd3a949a749534e242464462d30d09a652634c2496478a2d2c8e5a45a7348b4369349cd228e5a4519b23b5068f492d11141a21a8b462396886a0d13141a252e344239647684d07149a15a4341a5e683482c8e9459eab033d46067f8a0cf51419f62833d36067b8a0cf498191d21b3445167769ccd0d419d22833a350668684cd09459c1a133824e6684a0cdad719b52833424e6698a0cd2d419a528334242647462ccc4a59712832e1516636a0cb84e59752832ea3865d2a0cbc501974a632e12164729ccb11819622832c14c647286c99145955a73263506508a0ca0d41945a032823864c684c9a9419352032614e64725cc91181921a032404c6472468c854990da132224c643492bbb14990524b1e45063c682c7b1418f52631e2395dd6a4c748e58cda7319b43637472c66d098d527319a39633466bbad018bab031746062f8a0c5d14177529b12c5262b8a0c4ad498a5a4312a5e6278a0c4a94989520aeea416138a4c4514184da930fb4e61f684c26d01871a430e2306134bcc33141865a0309a52613482c28d098512730a242613480bba8c584494b03a3060f680c0e52581c98b04248608460c14481820ae304130607242bba57980e30301c50603298bba54d8051caf73505ff472bdcd017f6282f72515fa8a0bf4d417b920af9b505f3680becd017cd282fa3405f3480bdc8c57b89eaf7b505ef680bdc4b9774a92f14525e98a0bd4d017a51c2f13525e669cbccd09789a02f1a505e3460bc4579774972ef4505de680bbc13177491a321425db272b70d2576494adc2325d6684bac5396e0a4ae74585ce680ba4d017392c2e82305ce2d8b9c5616e099ae3b495ca690b9497171d192e393e5c7264b7048571494adca305c3680b72525701242e015c5b9262b7c9316f1182de1305b9242b748c16e40f2dc0324640bcb535856d6b02d4c525a96c2b651816a5a0ad7d605af8a0b529496b1a82d61505a90bcb54d016a41f2320535a7492ab514569524ad14505a38a0b448e5569a12cfc5259f4bcab4945662b02cc45059b8a0b30d81666282cc26055a486b19145655a72c63505928a0b24d41631a12c825058c49cb1b141635a82c624255a462b149255e2282c4239578680b0d1415e128ac1b505834a0af09055f2282be35057f680af8d015f5a02be240578462af31415e5a02bc12e55a284ae95815d1a82ba15055a09eade5455bc9cab825056f242ab41395ac262b583c56b058ab410d5a1b02b434055a05eabf145596282afb4255f29cabe509582282b034055f084ab40b956c2e2ad84c55b058ab408d190292ac1495356bcaac4a54d5292a8c6c5516c0aa4941544ae29a95354b6a4a9cd4152d292a595e54b2a4a6a4e5511af2a3b5c547498a88949510af2a2152535242a844a54d9282a015c5362a2a7ad414f52829b13953b498a729414e4a829b1215374a0a6c0794d42923204e51fac4a6558147e3128fb5152f8a0a3ed054b2b029646051f4c4a5558147cb12933605262c0a4c18147c3729104c522078a440b147c3129034051f07c8c810d47524a5e45251b492a311414662828c2394bc6a4a2b5814563025e25350e8a4a25141439a928725e50f8a0a1c9492f120a8145250b8a0a04d49421a7284342502680a0c8c14092f281c50503680a049492f118a802494ee8a09fc8e53b9a82772514f98a09f2d413e5282772414f28a09e4d413d5a02793404f36809e49413b918a77c504ef6a09dc4b92f0a92754604ea6c09d45812f02fa729494e52629cc8c139490a5e05e4e00b89c01313801e27002c4bc0a699a945375a8266a414da6a09b4d0133518a6685d4cd09a99a0f53341726682d4cd0589a01713402626803c4cd04a99c0913340ea5e0524ca6a0994d012f017a60c524c78a0982d49304af2609524c28a0984d413042925e02e4bd0d897a1312f41625e02346408497492121a29a5c2484b68a296cd39219a925a2484b18a4962d792c5a92433424ac6a2958d252b5a82562324862bc94d149299af2533524a78a094c949218a72522484988a2944d39261a825024849e8a093cd41261a124dc5049b4a09305392652824c04e4860a492c92121e2924a2484938a090ed49241a724834248768091ad412351824395e48b46090e179221a82443404870a490c10919017232c624658a4905181195b12404504656a48fb1811f5b0232a6247a8a08f4d411952923c3604652c48ecd41194a92393604722c08e41811943723705c46e0988dc0b11943123535046a2a08d41411942f23306c4660988cc0b1194292320230010468c08e11809c2300384516928a29091752022894245a6d88b4d711442722b03c4560588ac07114424a2906c4520b88a40f11442100145343dac2898921130a422604843d6bc87a8c91251821e9324464d888c9310f41f22103c4420588840710f41ca1f06c43e0b887c1310f419001353425ac48755810963121b2584362b086c161095b721a0384256c484a8c90c51821293242e4b885c9310941f21503c42a0588540710941ca1306c4260b884c13109419001343423270842d25084a120745141f29083ad7907499207351419ac0833181065b02073434164a282c8e50392720a12840e4868231450452720723e40f25081c8cc0092920613840a692814508fc6292045603f16a6805149014a420135e4026a48044c8fc5a09ffa493ff4627e2978ff4941f8a533f76a27f5140fdda09fba3e3f72547e2948fd2291fa25e3f147c7e44a0fc5198012423cd8a67d7144fb49c1f5b4e3eb26479ad48f96291f41483e56bc7cad48f94991e6b423e26927c48c8f352f1f01283cd4a67b5144f76281ed3423da49c7b44a8f35291ebb5e3d74a479a938f54941e6a433ce8a47a5140f39a91e725e3ce4a479c4a8f35210012323cb470792d24f25211bc4513c749078ad78f15191bc3513c1ac0783180f05b01bc3433b968677c8e4ee5271dca433bb49c7728f8ee5199bc2503b7692757140eada89d9c503b36a0756d04ead289d7b413af47c756940eb2281d625c3ab47c6f0908e66289d434e3996a074b140e95a81ccb423994a2742d08e85271cca5039e6b873c940e65271cd45039a6a0734940e65211bc23238d4a271a8e4e511c9ca12e38d2a071c940e391c1c715038f28071c530e34911bc14e3896c0712d40e249e1bc14337d8a26fa938e11271c214e37d2a06fd140df9261bf15037f6806fc4f0df4a11bc13e3796c06f2d00de49e1bc1330022a46ec8e0dd1a49ba24230e8a46e5580c39a99b645236f4906d8d78db1a91b623230e6826d4d24d86281b0b513668a06ccd40d85a09b0a413628a06c4930d851f1872523566866bc8e4d59271ab24335a6826b48f8d59211ac24e35647c6ac8ccc39201a24523538a0688d48d41a71a834234468069ad20d35181a225e34a8a0694d00d11291a224134568468a938d15211a224030e464670924ce11899fa3933f25c6704c0ce52419ca3033b240672570ce49819c12230e2bc668d80cd1a819a13c30e2a663ed44cc62818fb4132e68265c8f8c7d28195b4132b47c63e900c91a8192340327680648940c95a019224031f464642540c84a018f93e31f25a61c548c4e29189a5e3188a0630970c65a018c13c3132a4628938c50a718a14231328061c4f8c3da8187b4030f27861c4cc008a1145c533088a26148e0c21a718423228b6a4605148c152418135e3026a46048c8a2da117bc512ff69c5eed40bf22817e3502f76845f2940be51c17ba4e2f7462516948ba62917a4502e96a45e2d38bc5a1174b402ee4905dc8c0ba52f175b502eb6805d2948ba518945a422da6865cc8e4b692716d2432e26825c48f8b692117024e2da47c5b48ccb6da116da4e2db4845b48c8a2d181673492ce4645a6d20b4d1816a1202d32b859c4c8b3d1c96792e2cf24459c480a2caf1653602ca6805944f0a2ca995ac512c78a056ad08b11a116224e2b54a057f140afda01603402bf4a056a908ae9a095d23e2bb6805748c8ad51815b9502b724056a538ad4969459522a96bc552948ab9ae1572502af28055c530aa4a915524e2aa29c554508aa49014594e2a56a054ad00a949e14594328c8a4545140a31a914fc5029f6a0518948a69a114d24e29b680534908a312014ab4229549c52cd00a5521146230292260524480a30af14725028e48051c8c0a30a914612d28b2840044c8a251c92ab4928749c4aa924a0a2c1413582824d85049609551993e24927e6904fc9709f11893e12e2552644ead249e1a413c25c2754644ea4f89d49912a9222674924e2d209c52e133a3126e4724dc4b899c9813624c26a4604d44c099c9113403026705c4aa0c8959a4931b482634b84ac8c8985261302302562644b88e49709712e1222562404b40409581f12b9302572404ac0c89541100105e242ac2485184946b012135224f8c0484d08932b01263502424a4493180925a01212422464a048c5409082f121a40243280484138008299203491d48a247cd78751a891d56023a8c0474d80751a191c3492318a0462d448d22811a3502316824651408c51f0ea2422258a245cd38895a8115c5022b6a044ad088a528112a4e2268a044cd40895210ea232223692423140845a890fc5021f6a0422d04871a090e23e21148042b140855a810c34021568042cd0085520108a322128a04245008449f0ea1421f68a241cd387d9a8105c5020b6a03ecd0881a2810335020768040cd007d921100b4120147c404d00805190fb2301fe4a03fc4807d8a70fbc501f76a03f4d007dd200fc3401f74603ec508750990f95601f24a03e4540750278f52511ea4723dc9407a8910f5a501eb2403d4088750270f304c1e60783cc0b0750218f14601e24803c45007501f8ecc511d949c3b2908776280ec9421da8a03b4500764210ea03e1d50b83aa0f0754160ea0330020a43a4924679af0e7c6c1cf4b833c94c72da90e5a5e1cb4a433c8e47252e0e2a511c76a038a8e4714970cf1521be6bc382d70705260df2521be2bc37c548678910de25c1b04a2374d406c11c8dba391b725c3605406d5260d9a501b32a03604886c4280d802e19e0a433ed786b1ae0d624c19f4a43549306a5280cf9521a549c34a538694a10cf9201a302033e178680a80d012019f0a433c088008270c25621848a2335580611b10cc45018468432b580655b00c22621928a0324d00611210c85601842c4318980630b00c60601840dc3101306201e0c402c1840c430a900614a00c204e002086304d243fa290c05600fe6a62f91485f1af0be3520fe6822f4d245ce280b9b511768a02ecd405cda08ba45017347c1fc94859e290b84501676a42dad385b5a10b3b4016b4602ce9785a2280b43401674a41fc8c8595a48a9c501536a22c3140585a80a9b4115e6822bc8f854d280abc501576a02b4d0055da00ac3401574a02a68c8552280aa15015327c1fc5484e2290a84501386a429ad38535a109c3401488a0290d40525a00a43401384a4286d0850d270a23401434842708c0501180a01201382bc2731404e5a009e3401394a0274d004e51809c1520fe2642691804d13009a1600fe0be2589244b11889823012c24425a8c04b4900960220fe0bc24e17049c2609383c1270581fc14c441a8892450110682242d40485a008823211d6a023ad00475180881321100ba2201344401f08803d11007822a170454260880351130682200b44441a08801d0fe0a4219140431200861400fe07e20714840d2f081a521078a0206548412280821501030a41fc0f83fc3607f83c0ff0581fc0cc0082107e3480c88a61f2d443e5a486425e0f58a41ead783d5a906424e0f36901df1443c628077a4e0ef29c1905483b5a40744520eb6a01d09783a0af0741520c82841ccd2036a288724500da49c1c2938384a706d1500df6901bb140374a806d1420db0a01b41383202906c3480c98a41acd403252f06a3480d38a019254833d2706794e0cf2841925003341806485e0ca2a01945003242906404200207c14f18829e290624600a76c418514029da905fc600bf6c014e9882f22805e3500a74a417518029cb105c4500a72a41689802d0b005a0600a70dc1601702c01e05802c0a70c41589402b0a80560500a70bc1501b02a01e05402c0a70a40040cc00e29851c510a369c006d4827e2904fb5e09f6a4006d0825a2884e34e0966a0133140265a804b3420974a012c93800d290454520938a0114d48241a704834208a68011c8c02292f045b5008b68011494800d2103b45108769c0ecd4021228042350076684102d082052703b25007a8a00f4d401f5a003d34007b6800f49401d92103ba500772a00ec53800ca902dc520738a00b6d481c1a703834205b6800d71401ada803634006b6800b6948199a103324e0676800cc90816d20031a300632600b6578171a802e34005f6800b8940175a002e24005b2a400650815db002ba600572c000617c13da4827a3205346009e4c81411802813004f0640061781282e02504c04a0780940b000c29819c510478a0066d0811228022340033484081140101a00202400332840661740cc2701984d0330980741700cc2281c04403307a06c1100cc1681a04403303a0061480bda8017a5002f2a000613c099af0133520264a4054940098a9013a500272a004c14800c2701086c0210980420f0084160018430048a403d140011a900dc5001b6a000894805e2800bb500174a00085480102f00205d0040b80081540342e00684c00d07801a0b00340e00205200b0a80081340242a00203d0070a80080b40142a00201d0030840040c80040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_74 : dagCheckRootsV4 m_74 g_74 ep_74 3449 bds_74 (dagTraceF m_74 s_74 9 f_74) (cur_74 0) s_74 9 = true := by decide +kernel
abbrev check_74 := dagCheckNodeV4 m_74 g_74 ep_74 bds_74 3449 (dagTraceF m_74 s_74 9 f_74) cur_74
set_option maxHeartbeats 0 in
theorem nb_74_0 : treeBlockF 0 128 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_1 : treeBlockF 128 256 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_2 : treeBlockF 256 384 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_3 : treeBlockF 384 512 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_4 : treeBlockF 512 640 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_5 : treeBlockF 640 768 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_6 : treeBlockF 768 896 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_7 : treeBlockF 896 1024 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_8 : treeBlockF 1024 1152 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_9 : treeBlockF 1152 1280 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_10 : treeBlockF 1280 1408 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_11 : treeBlockF 1408 1536 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_12 : treeBlockF 1536 1664 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_13 : treeBlockF 1664 1792 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_14 : treeBlockF 1792 1920 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_15 : treeBlockF 1920 2048 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_16 : treeBlockF 2048 2176 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_17 : treeBlockF 2176 2304 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_18 : treeBlockF 2304 2432 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_19 : treeBlockF 2432 2560 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_20 : treeBlockF 2560 2688 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_21 : treeBlockF 2688 2816 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_22 : treeBlockF 2816 2944 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_23 : treeBlockF 2944 3072 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_24 : treeBlockF 3072 3200 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_25 : treeBlockF 3200 3328 check_74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_74_26 : treeBlockF 3328 3449 check_74 = true := by decide +kernel
theorem nc_74 : ∀ j, 0 ≤ j → j < 3449 → check_74 j = true := (block_join (block_join (block_join (block_join (certRange nb_74_0) (block_join (certRange nb_74_1) (certRange nb_74_2))) (block_join (certRange nb_74_3) (block_join (certRange nb_74_4) (certRange nb_74_5)))) (block_join (block_join (certRange nb_74_6) (block_join (certRange nb_74_7) (certRange nb_74_8))) (block_join (block_join (certRange nb_74_9) (certRange nb_74_10)) (block_join (certRange nb_74_11) (certRange nb_74_12))))) (block_join (block_join (block_join (certRange nb_74_13) (block_join (certRange nb_74_14) (certRange nb_74_15))) (block_join (block_join (certRange nb_74_16) (certRange nb_74_17)) (block_join (certRange nb_74_18) (certRange nb_74_19)))) (block_join (block_join (certRange nb_74_20) (block_join (certRange nb_74_21) (certRange nb_74_22))) (block_join (block_join (certRange nb_74_23) (certRange nb_74_24)) (block_join (certRange nb_74_25) (certRange nb_74_26))))))
theorem lb_74 : LowerBin m_74 s_74 g_74 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_74 kn_74 sub_74 gl_74 rc_74 nc_74

def m_75 : Nat := 0xff00ff00ff00ff
def s_75 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_75 : Nat := 0x1001700170077
def ep_75 : Nat := 0x16006000000016000000600000000000000000000100060006000000010012001200220001001400140044
theorem epk_75 : ep_75 = edgePack 0xff00ff00ff00ff g_75 := by decide +kernel
def bds_75 : List (Nat × List Nat × Nat × Nat) := [(m_44, s_44, 7, g_44), (m_47, s_47, 7, g_47), (m_51, s_51, 7, g_51), (m_62, s_62, 7, g_62), (m_69, s_69, 7, g_69), (m_45, s_45, 5, g_45), (m_60, s_60, 5, g_60), (m_68, s_68, 5, g_68), (m_48, s_48, 5, g_48), (m_50, s_50, 5, g_50), (m_26, s_26, 4, g_26), (m_35, s_35, 4, g_35), (m_27, s_27, 4, g_27), (m_36, s_36, 4, g_36), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_15, s_15, 4, g_15), (m_17, s_17, 4, g_17), (m_12, s_12, 4, g_12), (m_14, s_14, 4, g_14), (m_23, s_23, 4, g_23), (m_25, s_25, 4, g_25)]
theorem kn_75 : KnownBin bds_75 := by
  intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_44
  · exact lb_47
  · exact lb_51
  · exact lb_62
  · exact lb_69
  · exact lb_45
  · exact lb_60
  · exact lb_68
  · exact lb_48
  · exact lb_50
  · exact lb_26
  · exact lb_35
  · exact lb_27
  · exact lb_36
  · exact lb_3
  · exact lb_4
  · exact lb_5
  · exact lb_6
  · exact lb_15
  · exact lb_17
  · exact lb_12
  · exact lb_14
  · exact lb_23
  · exact lb_25
theorem sub_75 : ∀ b ∈ bds_75, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_75 : ∀ b ∈ bds_75, canon b.1 g_75 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_75, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_75_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8351d4341d0340cc6f4bc2f0b86e0b46d0b42a3a468194e328861178de0781e06cda1608bd06801 0x1c3601c5601913c1d5621b3621a16e18162154531334812453113501034007034050240e3480d148040240c4530302406034051240a3480914804024072380613805038043430845303024284532635f2434f2325e202531f2521e24e17243162421423a0f2360b13602036953439124f8b23f8614f7f13f651275d04f5303f31027010170001f 10 1023 4 15 11 2047 20 1048575
def cc_75_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4714c4310c0700bc6f0b86d1b06939c9ad681a06098058951541411f47018460144501044001000 0x1f92643562828c5009b9f1313b459728dcdd14c380a060146a690d0920200a33453060292914e49af463538a6a510d39e9a1bc342742bee053db09e8f1356424a08058691b0903632698b4931501a2a034444c27494581252f2495c490b0918c1209523a2446cac518609b290461006c9d1652a371c36044ac26cd4908af18152 10 1023 4 15 11 2047 19 524287
def cc_75_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc066a94650942509425094241901aa681a06098058951541411f4701846009020080110400100000 0x5f459c86936cd064926e3245c447e8c53708a2e013fbc24f500fab093d646eb86bd6cd4ad12fc423db246b6057cf09ed7135aa24f50179a09a8a0167e6993c532601a4c134906c30cd4691a551349a069138d19f1a0cd2466e27a484d59892cb0461002d0918242b0c14528e4bcf894a123042560 10 1023 4 15 11 2047 19 524287
def cc_75_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b0ac0a8a91a42816f5b0685a0591605815154141501404c4f43c0f03841d004000000000000 0x1a81a8e015d6699ec133c09a78134e86c3bcd47f1a57d349f8691e8d1b51a0f9246ee28d9c0f4901ab30251802bb9183a2b0ed452e64bda894b72306e560d6499bd58b6a316c26ed44c59d14fb229f535ee46a7c4d4b81a769343d06857817ea827e603d1e06ac8094580adf127 10 1023 4 15 11 2047 19 524287
def cc_75_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9410a21042082304200b88700b3158ab056086900a004008010016a2a2540a8150174284500a01402805000a 0x28126bd2459f46aee49a7826960459806a560553012150149b49a9c916691acc94d2c28b304d52c13148168f47b448de851ac213d9d26f384d5d893ad83d9706f2c0d52813940172702f28d263da0c723e7529b265160c9fa484d9208ab40fc980b92817906bd1ed4a392f4415f7027b1a4d5882fa203d8c06a4805cec13c534984682ea9362522c423f8127c461361c22ac03f3a04e7209e15af42352834bee08f6091ac095e600be3c0f6001a9c027 11 2047 4 15 10 1023 19 524287
def cc_75_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x909018101001 0x2914d7a5167d35794968c4d4e11668354d095e124 8 255 4 15 9 511 18 262143
def cur_75 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_75_5 (Nat.sub p 160)) (cc_75_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_75_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_75_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_75_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_75_0 p) (Nat.blt p 32)
def f_75 : Nat → Nat × Nat := unpackForestF 0x5194da309b2c8de591acf24d9e46b3c136589bcb1359849b308d660a6cc1359606f2c0d405a1c93499228b241140527c635e8c6a51897a309ac60350147f0ed261d22c3a3f8708a0253e01af40352804bf008d600af400350127eeed29dda4bbb487b098eed19dd233c1347728ccd14d99af39d61734bcccd4d99a93334e6aac4dd581aa313526e6b498d498999a1b3342678a6cc0f40493af3495e48abc8fd78a2af13f5f8b2bc49c0427aa35e546a4a897d511aaa15f5426aad1b95093aa05e0107e96d292da4a5b484f29896d192d23261344b08c6514cc9af23d61474bc64d4cc9a91934e3eac485580fa311f26e3f4987c988c9a1993423b8b26457ce6371914f378a6644f4d1a41a248338a664494041394a4a2949252920b52614a462928c540d0a42301453278b204d7c96370134f024bc4358484af01253024a40493862b10e560186c4305b8649e0c162024860490856298123a136902114c41a8083400246c1ad2034a4064530226c12d2024a401c53054700a4e0141c0234303048040d8040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_75 : dagCheckRootsV4 m_75 g_75 ep_75 165 bds_75 (dagTraceF m_75 s_75 9 f_75) (cur_75 0) s_75 9 = true := by decide +kernel
abbrev check_75 := dagCheckNodeV4 m_75 g_75 ep_75 bds_75 165 (dagTraceF m_75 s_75 9 f_75) cur_75
set_option maxHeartbeats 0 in
theorem nb_75_0 : treeBlockF 0 128 check_75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_75_1 : treeBlockF 128 165 check_75 = true := by decide +kernel
theorem nc_75 : ∀ j, 0 ≤ j → j < 165 → check_75 j = true := (block_join (certRange nb_75_0) (certRange nb_75_1))
theorem lb_75 : LowerBin m_75 s_75 g_75 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_75 kn_75 sub_75 gl_75 rc_75 nc_75

def m_76 : Nat := 0xffff0000ffff
def s_76 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_76 : Nat := 0x11700001777
def ep_76 : Nat := 0x166000000000000000000000001600000060000001060000060000000112000012220000011400001444
theorem epk_76 : ep_76 = edgePack 0xffff0000ffff g_76 := by decide +kernel
def bds_76 : List (Nat × List Nat × Nat × Nat) := [(m_52, s_52, 7, g_52), (m_55, s_55, 7, g_55), (m_59, s_59, 7, g_59), (m_61, s_61, 7, g_61), (m_71, s_71, 7, g_71), (m_53, s_53, 5, g_53), (m_60, s_60, 5, g_60), (m_70, s_70, 5, g_70), (m_56, s_56, 5, g_56), (m_58, s_58, 5, g_58), (m_32, s_32, 4, g_32), (m_34, s_34, 4, g_34), (m_33, s_33, 4, g_33), (m_36, s_36, 4, g_36), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9), (m_10, s_10, 4, g_10), (m_15, s_15, 4, g_15), (m_16, s_16, 4, g_16), (m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13), (m_29, s_29, 4, g_29), (m_31, s_31, 4, g_31)]
theorem kn_76 : KnownBin bds_76 := by
  intro b hb; simp only [bds_76, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_52
  · exact lb_55
  · exact lb_59
  · exact lb_61
  · exact lb_71
  · exact lb_53
  · exact lb_60
  · exact lb_70
  · exact lb_56
  · exact lb_58
  · exact lb_32
  · exact lb_34
  · exact lb_33
  · exact lb_36
  · exact lb_7
  · exact lb_8
  · exact lb_9
  · exact lb_10
  · exact lb_15
  · exact lb_16
  · exact lb_11
  · exact lb_13
  · exact lb_29
  · exact lb_31
theorem sub_76 : ∀ b ∈ bds_76, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_76, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_76 : ∀ b ∈ bds_76, canon b.1 g_76 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_76, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_76_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8351d4341d0340cc6f4bc2f0b86e0b46d0b42a3a468194e328861178de0781e06cda1608bd06801 0x1c3601c5601913c1d5621b3621a16e18162154531334812453113501034007034050240e3480d148040240c4530302406034051240a3480914804024072380613805038043430845303024284532635f2434f2325e202531f2521e24e17243162421423a0f2360b13602036953439124f8b23f8614f7f13f651275d04f5303f31027010170001f 10 1023 4 15 11 2047 20 1048575
def cc_76_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4714c4310c0700bc6f0b86d1b06939c9ad681a06098058951541411f47018460144501044001000 0x1f92643562828c5009b9f1313b459728dcdd14c380a060146a690d0920200a33453060292914e49af463538a6a510d39e9a1bc342742bee053db09e8f1356424a08058691b0903632698b4931501a2a034444c27494581252f2495c490b0918c1209523a2446cac518609b290461006c9d1652a371c36044ac26cd4908af18152 10 1023 4 15 11 2047 19 524287
def cc_76_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc066a94650942509425094241901aa681a06098058951541411f4701846009020080110400100000 0x5f459c86936cd064926e3245c447e8c53708a2e013fbc24f500fab093d646eb86bd6cd4ad12fc423db246b6057cf09ed7135aa24f50179a09a8a0167e6993c532601a4c134906c30cd4691a551349a069138d19f1a0cd2466e27a484d59892cb0461002d0918242b0c14528e4bcf894a123042560 10 1023 4 15 11 2047 19 524287
def cc_76_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0b0ac0a8a91a42816f5b0685a0591605815154141501404c4f43c0f03841d004000000000000 0x1a81a8e015d6699ec133c09a78134e86c3bcd47f1a57d349f8691e8d1b51a0f9246ee28d9c0f4901ab30251802bb9183a2b0ed452e64bda894b72306e560d6499bd58b6a316c26ed44c59d14fb229f535ee46a7c4d4b81a769343d06857817ea827e603d1e06ac8094580adf127 10 1023 4 15 11 2047 19 524287
def cc_76_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9410a21042082304200b88700b3158ab056086900a004008010016a2a2540a8150174284500a01402805000a 0x28126bd2459f46aee49a7826960459806a560553012150149b49a9c916691acc94d2c28b304d52c13148168f47b448de851ac213d9d26f384d5d893ad83d9706f2c0d52813940172702f28d263da0c723e7529b265160c9fa484d9208ab40fc980b92817906bd1ed4a392f4415f7027b1a4d5882fa203d8c06a4805cec13c534984682ea9362522c423f8127c461361c22ac03f3a04e7209e15af42352834bee08f6091ac095e600be3c0f6001a9c027 11 2047 4 15 10 1023 19 524287
def cc_76_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x909018101001 0x2914d7a5167d35794968c4d4e11668354d095e124 8 255 4 15 9 511 18 262143
def cur_76 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_76_5 (Nat.sub p 160)) (cc_76_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_76_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_76_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_76_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_76_0 p) (Nat.blt p 32)
def f_76 : Nat → Nat × Nat := unpackForestF 0x5194da309b2c8de591acf24d9e46b3c136589bcb1359849b308d660a6cc1359606f2c0d405a1c93499228b241140527c635e8c6a51897a309ac60350147f0ed261d22c3a3f8708a0253e01af40352804bf008d600af400350127eeed29dda4bbb487b098eed19dd233c1347728ccd14d99af39d61734bcccd4d99a93334e6aac4dd581aa313526e6b498d498999a1b3342678a6cc0f40493af3495e48abc8fd78a2af13f5f8b2bc49c0427aa35e546a4a897d511aaa15f5426aad1b95093aa05e0107e96d292da4a5b484f29896d192d23261344b08c6514cc9af23d61474bc64d4cc9a91934e3eac485580fa311f26e3f4987c988c9a1993423b8b26457ce6371914f378a6644f4d1a41a248338a664494041394a4a2949252920b52614a462928c540d0a42301453278b204d7c96370134f024bc4358484af01253024a40493862b10e560186c4305b8649e0c162024860490856298123a136902114c41a8083400246c1ad2034a4064530226c12d2024a401c53054700a4e0141c0234303048040d8040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_76 : dagCheckRootsV4 m_76 g_76 ep_76 165 bds_76 (dagTraceF m_76 s_76 9 f_76) (cur_76 0) s_76 9 = true := by decide +kernel
abbrev check_76 := dagCheckNodeV4 m_76 g_76 ep_76 bds_76 165 (dagTraceF m_76 s_76 9 f_76) cur_76
set_option maxHeartbeats 0 in
theorem nb_76_0 : treeBlockF 0 128 check_76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_76_1 : treeBlockF 128 165 check_76 = true := by decide +kernel
theorem nc_76 : ∀ j, 0 ≤ j → j < 165 → check_76 j = true := (block_join (certRange nb_76_0) (certRange nb_76_1))
theorem lb_76 : LowerBin m_76 s_76 g_76 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_76 kn_76 sub_76 gl_76 rc_76 nc_76

def g_77 : Nat := 0x101011701171777
def ep_77 : Nat := 0x16166000000016000016600000001600160060010101060106060001010112011212220101011401141444
theorem epk_77 : ep_77 = edgePack fullMask g_77 := by decide +kernel
def bds_77 : List (Nat × List Nat × Nat × Nat) := [(m_72, s_72, 10, g_72), (m_73, s_73, 10, g_73), (m_74, s_74, 10, g_74), (m_75, s_75, 10, g_75), (m_76, s_76, 10, g_76)]
theorem kn_77 : KnownBin bds_77 := by
  intro b hb; simp only [bds_77, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_72
  · exact lb_73
  · exact lb_74
  · exact lb_75
  · exact lb_76
theorem sub_77 : ∀ b ∈ bds_77, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_77, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_77 : ∀ b ∈ bds_77, canon b.1 g_77 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_77, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_77 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x3f 2 3 1 1 6 63 7 127
def f_77 : Nat → Nat × Nat := unpackForestF 0x3f 1 6
set_option maxHeartbeats 0 in
theorem rc_77 : dagCheckRootsV4 fullMask g_77 ep_77 1 bds_77 (dagTraceF fullMask rootStock 11 f_77) (cur_77 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_77 : treeBlockF 0 1 (dagCheckNodeV4 fullMask g_77 ep_77 bds_77 1 (dagTraceF fullMask rootStock 11 f_77) cur_77) = true := by decide +kernel
theorem nc_77 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 fullMask g_77 ep_77 bds_77 1 (dagTraceF fullMask rootStock 11 f_77) cur_77) i = true := fun _ h1 h2 => treeBlockF_at nb_77 h1 h2
theorem lb_77 : LowerBin fullMask rootStock g_77 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_77 kn_77 sub_77 gl_77 rc_77 nc_77

def wg : List Gate := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [16, 17]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4278124264 * 2 ^ 32 + 4276676744) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4278124264 * 2 ^ 32 + 4276676744)) (13 - 1) := by
  rw [show canon fullMask (4278124264 * 2 ^ 32 + 4276676744) = g_77 by decide]
  exact lb_77

end PEqualNP.Outside.L_meta_92563

theorem PEqualNP.Outside.L_meta_92563 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4278124264 * 2 ^ 32 + 4276676744) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4278124264 * 2 ^ 32 + 4276676744) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92563.table2_from_lowerBin (4278124264 * 2 ^ 32 + 4276676744) 13 PEqualNP.Outside.L_meta_92563.root_lb PEqualNP.Outside.L_meta_92563.wg 18 rfl PEqualNP.Outside.L_meta_92563.wfits PEqualNP.Outside.L_meta_92563.weval
