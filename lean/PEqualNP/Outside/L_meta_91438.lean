import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91438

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

def m_185 : Nat := 0xf000f00000000000
def s_185 : List Nat := [0x5000500000000000, 0x3000300000000000, 0xf00000000000]
def g_185 : Nat := 0x1000700000000000
def bds_185 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_185 : KnownBin bds_185 := by intro b hb; simp [bds_185] at hb
theorem sub_185 : ∀ b ∈ bds_185, m_185 &&& b.1 = b.1 := by intro b hb; simp [bds_185] at hb
theorem gl_185 : ∀ b ∈ bds_185, canon b.1 g_185 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_185] at hb
def f_185 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_185 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_185 : dagCheckRootsF m_185 g_185 bds_185 (dagRefF 1 (dagTraceF m_185 s_185 3 f_185) l_185 0) s_185 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_185_0 : treeBlockF 0 1 (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 3 f_185) l_185) = true := by decide +kernel
theorem nc_185 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 3 f_185) l_185) k = true := fun _ h1 h2 => treeBlockF_at nb_185_0 h1 h2
theorem lb_185 : LowerBin m_185 s_185 g_185 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_185 sub_185 gl_185 rc_185 nc_185

def m_186 : Nat := 0xf0f0000000000000
def s_186 : List Nat := [0x5050000000000000, 0x3030000000000000, 0xf0000000000000]
def g_186 : Nat := 0x1070000000000000
def bds_186 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_186 : KnownBin bds_186 := by intro b hb; simp [bds_186] at hb
theorem sub_186 : ∀ b ∈ bds_186, m_186 &&& b.1 = b.1 := by intro b hb; simp [bds_186] at hb
theorem gl_186 : ∀ b ∈ bds_186, canon b.1 g_186 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_186] at hb
def f_186 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_186 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_186 : dagCheckRootsF m_186 g_186 bds_186 (dagRefF 1 (dagTraceF m_186 s_186 3 f_186) l_186 0) s_186 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_186_0 : treeBlockF 0 1 (dagCheckNodeF m_186 g_186 bds_186 1 (dagTraceF m_186 s_186 3 f_186) l_186) = true := by decide +kernel
theorem nc_186 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_186 g_186 bds_186 1 (dagTraceF m_186 s_186 3 f_186) l_186) k = true := fun _ h1 h2 => treeBlockF_at nb_186_0 h1 h2
theorem lb_186 : LowerBin m_186 s_186 g_186 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_186 sub_186 gl_186 rc_186 nc_186

def m_187 : Nat := 0xff00000000000000
def s_187 : List Nat := [0x5500000000000000, 0x3300000000000000, 0xf00000000000000]
def g_187 : Nat := 0x1700000000000000
def bds_187 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_187 : KnownBin bds_187 := by intro b hb; simp [bds_187] at hb
theorem sub_187 : ∀ b ∈ bds_187, m_187 &&& b.1 = b.1 := by intro b hb; simp [bds_187] at hb
theorem gl_187 : ∀ b ∈ bds_187, canon b.1 g_187 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_187] at hb
def f_187 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_187 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_187 : dagCheckRootsF m_187 g_187 bds_187 (dagRefF 1 (dagTraceF m_187 s_187 3 f_187) l_187 0) s_187 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_187_0 : treeBlockF 0 1 (dagCheckNodeF m_187 g_187 bds_187 1 (dagTraceF m_187 s_187 3 f_187) l_187) = true := by decide +kernel
theorem nc_187 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_187 g_187 bds_187 1 (dagTraceF m_187 s_187 3 f_187) l_187) k = true := fun _ h1 h2 => treeBlockF_at nb_187_0 h1 h2
theorem lb_187 : LowerBin m_187 s_187 g_187 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_187 sub_187 gl_187 rc_187 nc_187

def m_230 : Nat := 0xaaaaaaaa00000000
def s_230 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_230 : Nat := 0x222222a00000000
def bds_230 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_230 : KnownBin bds_230 := by intro b hb; simp [bds_230] at hb
theorem sub_230 : ∀ b ∈ bds_230, m_230 &&& b.1 = b.1 := by intro b hb; simp [bds_230] at hb
theorem gl_230 : ∀ b ∈ bds_230, canon b.1 g_230 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_230] at hb
def f_230 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x4170924, 0x1434041b, 0x41f143c, 0x213c2134, 0x2d340423, 0x42b0427, 0x382c3824, 0x4524042f, 0x4334528, 0x502c5024, 0x503c5034, 0x65400437, 0x6640654c, 0x43b664c, 0x523043f, 0x5278234, 0x8c14052b, 0x52f8c18, 0x98289824, 0xa4140533, 0xa534a418, 0x537a53c, 0xb84cb840, 0xba4cba40, 0x53f053b, 0xd4240633, 0xd524d428, 0x637d528, 0xe84ce840, 0xe94ce940, 0x63f063b]) 6 10
def l_230 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23413403, 0x3a03a036, 0xe03e03a2, 0x14003e13, 0x46042240, 0xa0462460, 0x4a44a04, 0x52052052, 0xa0524520, 0x5a05a05, 0x5a05a05a, 0xc15c05a1, 0x6205e25, 0x66062262, 0xe0664660, 0x6e06e06, 0x7606e46e, 0x60760760, 0x47607607, 0x7e07e076, 0xe47e07e0, 0x8608607, 0x86086086, 0x860]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x101b0c17, 0x28231c1f, 0x342b3027, 0x4c33402f, 0x743b6037, 0x7d23783f, 0x892b8527, 0xa133952f, 0xc93bb537, 0xd233cd3f, 0xfa3be637, 0x924fe3f, 0x14340810, 0x2134183c, 0x2d34253c, 0x38242c20, 0x45243c2c, 0x50244928, 0x5834542c, 0x65405c3c, 0x6e40694c, 0x8234724c, 0x8c148120, 0x98249018, 0xa4149c28, 0xad34a818, 0xb840b13c, 0xc240bc4c, 0xd424c64c, 0xdd24d828, 0xe840e128, 0xf140ec4c, 0xf54c]) 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_230 : dagCheckRootsF m_230 g_230 bds_230 (dagRefF 64 (dagTraceF m_230 s_230 5 f_230) l_230 0) s_230 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_230_0 : treeBlockF 0 16 (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_230_1 : treeBlockF 16 32 (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) = true := by decide +kernel
theorem nj_230_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_230_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_230_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_230_2 : treeBlockF 32 48 (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) = true := by decide +kernel
theorem nj_230_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) k = true := block_join nj_230_1 (fun _ h1 h2 => treeBlockF_at nb_230_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_230_3 : treeBlockF 48 64 (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) = true := by decide +kernel
theorem nj_230_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) k = true := block_join nj_230_2 (fun _ h1 h2 => treeBlockF_at nb_230_3 h1 h2)
theorem nc_230 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_230 g_230 bds_230 64 (dagTraceF m_230 s_230 5 f_230) l_230) k = true := nj_230_3
theorem lb_230 : LowerBin m_230 s_230 g_230 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_230 sub_230 gl_230 rc_230 nc_230

def m_234 : Nat := 0xcccccccc00000000
def s_234 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_234 : Nat := 0x444444c00000000
def bds_234 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_234 : KnownBin bds_234 := by intro b hb; simp [bds_234] at hb
theorem sub_234 : ∀ b ∈ bds_234, m_234 &&& b.1 = b.1 := by intro b hb; simp [bds_234] at hb
theorem gl_234 : ∀ b ∈ bds_234, canon b.1 g_234 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_234] at hb
def f_234 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x4170924, 0x1434041b, 0x41f143c, 0x213c2134, 0x2d340423, 0x42b0427, 0x382c3824, 0x4524042f, 0x4334528, 0x502c5024, 0x503c5034, 0x65400437, 0x6640654c, 0x43b664c, 0x523043f, 0x5278234, 0x8c14052b, 0x52f8c18, 0x98289824, 0xa4140533, 0xa534a418, 0x537a53c, 0xb84cb840, 0xba4cba40, 0x53f053b, 0xd4240633, 0xd524d428, 0x637d528, 0xe84ce840, 0xe94ce940, 0x63f063b]) 6 10
def l_234 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23413403, 0x3a03a036, 0xe03e03a2, 0x14003e13, 0x46042240, 0xa0462460, 0x4a44a04, 0x52052052, 0xa0524520, 0x5a05a05, 0x5a05a05a, 0xc15c05a1, 0x6205e25, 0x66062262, 0xe0664660, 0x6e06e06, 0x7606e46e, 0x60760760, 0x47607607, 0x7e07e076, 0xe47e07e0, 0x8608607, 0x86086086, 0x860]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x101b0c17, 0x28231c1f, 0x342b3027, 0x4c33402f, 0x743b6037, 0x7d23783f, 0x892b8527, 0xa133952f, 0xc93bb537, 0xd233cd3f, 0xfa3be637, 0x924fe3f, 0x14340810, 0x2134183c, 0x2d34253c, 0x38242c20, 0x45243c2c, 0x50244928, 0x5834542c, 0x65405c3c, 0x6e40694c, 0x8234724c, 0x8c148120, 0x98249018, 0xa4149c28, 0xad34a818, 0xb840b13c, 0xc240bc4c, 0xd424c64c, 0xdd24d828, 0xe840e128, 0xf140ec4c, 0xf54c]) 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_234 : dagCheckRootsF m_234 g_234 bds_234 (dagRefF 64 (dagTraceF m_234 s_234 5 f_234) l_234 0) s_234 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_234_0 : treeBlockF 0 16 (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_234_1 : treeBlockF 16 32 (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) = true := by decide +kernel
theorem nj_234_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_234_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_234_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_234_2 : treeBlockF 32 48 (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) = true := by decide +kernel
theorem nj_234_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) k = true := block_join nj_234_1 (fun _ h1 h2 => treeBlockF_at nb_234_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_234_3 : treeBlockF 48 64 (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) = true := by decide +kernel
theorem nj_234_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) k = true := block_join nj_234_2 (fun _ h1 h2 => treeBlockF_at nb_234_3 h1 h2)
theorem nc_234 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_234 g_234 bds_234 64 (dagTraceF m_234 s_234 5 f_234) l_234) k = true := nj_234_3
theorem lb_234 : LowerBin m_234 s_234 g_234 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_234 sub_234 gl_234 rc_234 nc_234

def m_237 : Nat := 0xf0f0f0f000000000
def s_237 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_237 : Nat := 0x1070707000000000
def bds_237 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185)]
theorem kn_237 : KnownBin bds_237 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_185

theorem sub_237 : ∀ b ∈ bds_237, m_237 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_237 : ∀ b ∈ bds_237, canon b.1 g_237 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_237 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_237 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_237 : dagCheckRootsF m_237 g_237 bds_237 (dagRefF 0 (dagTraceF m_237 s_237 4 f_237) l_237 0) s_237 4 = true := by decide +kernel
theorem nc_237 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_237 g_237 bds_237 0 (dagTraceF m_237 s_237 4 f_237) l_237) k = true := by omega
theorem lb_237 : LowerBin m_237 s_237 g_237 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_237 sub_237 gl_237 rc_237 nc_237

def m_239 : Nat := 0xff00ff0000000000
def s_239 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_239 : Nat := 0x1700770000000000
def bds_239 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185)]
theorem kn_239 : KnownBin bds_239 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_185

theorem sub_239 : ∀ b ∈ bds_239, m_239 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_239 : ∀ b ∈ bds_239, canon b.1 g_239 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_239 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_239 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_239 : dagCheckRootsF m_239 g_239 bds_239 (dagRefF 0 (dagTraceF m_239 s_239 4 f_239) l_239 0) s_239 4 = true := by decide +kernel
theorem nc_239 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_239 g_239 bds_239 0 (dagTraceF m_239 s_239 4 f_239) l_239) k = true := by omega
theorem lb_239 : LowerBin m_239 s_239 g_239 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_239 sub_239 gl_239 rc_239 nc_239

def m_240 : Nat := 0xffff000000000000
def s_240 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_240 : Nat := 0x1777000000000000
def bds_240 : List (Nat × List Nat × Nat × Nat) := [(m_186, s_186, 4, g_186)]
theorem kn_240 : KnownBin bds_240 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_186

theorem sub_240 : ∀ b ∈ bds_240, m_240 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_240 : ∀ b ∈ bds_240, canon b.1 g_240 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_240 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_240 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_240 : dagCheckRootsF m_240 g_240 bds_240 (dagRefF 0 (dagTraceF m_240 s_240 4 f_240) l_240 0) s_240 4 = true := by decide +kernel
theorem nc_240 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_240 g_240 bds_240 0 (dagTraceF m_240 s_240 4 f_240) l_240) k = true := by omega
theorem lb_240 : LowerBin m_240 s_240 g_240 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_240 sub_240 gl_240 rc_240 nc_240

def m_252 : Nat := 0xffffffff00000000
def s_252 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_252 : Nat := 0x1777777f00000000
def bds_252 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185), (m_186, s_186, 4, g_186), (m_187, s_187, 4, g_187), (m_230, s_230, 6, g_230), (m_234, s_234, 6, g_234), (m_237, s_237, 5, g_237), (m_239, s_239, 5, g_239), (m_240, s_240, 5, g_240)]
theorem kn_252 : KnownBin bds_252 := by
  intro b hb; simp only [bds_252, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_185
  · exact lb_186
  · exact lb_187
  · exact lb_230
  · exact lb_234
  · exact lb_237
  · exact lb_239
  · exact lb_240

theorem sub_252 : ∀ b ∈ bds_252, m_252 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_252, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_252 : ∀ b ∈ bds_252, canon b.1 g_252 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_252, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def f_252 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260001f, 0x411801, 0x24600c0a, 0x80468c02, 0xdab008d2, 0x801c5600, 0x7168094b, 0x40082b00, 0xd46a0601, 0x281a9340, 0x635d031a, 0x1c022480, 0x4cae024d, 0xd8014570, 0x2a5b0150, 0x6c05c2a0, 0x190a80aa, 0x2300205c, 0xe04e06c, 0x9101c0ac, 0x7d1803c, 0x24c0f350, 0x385581c, 0x35608d22, 0x81c8ac0e, 0xc2b03916, 0x81403606, 0x48c02948, 0xe0a5a805, 0x824c1405, 0x20504d82, 0x43450bd2, 0x18286ba1, 0xcc270365, 0xac199260, 0x6c910332, 0x560cdab0, 0x338b419c, 0x2f036558, 0x1d9260ec, 0x9103b26c, 0xeda287c, 0x46c1db5d, 0x849181b, 0x3461092b, 0x8458b021, 0x9ab084d2, 0x42435c10, 0x6918426b, 0xe12c2703, 0xb49a2594, 0xb096d584, 0x805c12e2, 0x70502b82, 0x2e2d0a09, 0xbc0da561, 0xaa578550, 0x451552e8, 0x556ba2ab, 0x2e036d1c, 0x2d95c16c, 0xd5c5b4b8, 0x17c36036, 0x4d82f96c, 0x3715c5f, 0x81b18d36, 0x86506800, 0xd230cc0d, 0x433b4619, 0xc1186769, 0xd1ad1a8c, 0x668e35a4, 0x38ca0f06, 0x815c1bda, 0x586508c3, 0xcd220e41, 0xac393561, 0xe5168728, 0x361942b0, 0x794883c0, 0xae8f0d14, 0x329461e1, 0xd587d09c, 0x1f62b0fa, 0x2ac3ec5a, 0x90417865, 0x35d209a2, 0x658ae41, 0x93610c1b, 0x80081f21, 0x44d88926, 0x622d2311, 0xb69445b4, 0xa9145188, 0x7a4d23d1, 0xf08a68e4, 0x4da39124, 0x8c4a05c2, 0x2c558892, 0x5625d221, 0x968ac4b3, 0xab12d168, 0x4e136224, 0xd149d488, 0x271ae938, 0x29c44a46, 0x142d58a1, 0xc5a2862b, 0x8894ac50, 0x9a294c57, 0xe5335d29, 0x41b0898a, 0x32a8b615, 0xd08c0082, 0x315c090a, 0x7b462bd2, 0x58af6945, 0xba2b15cd, 0xb45a15c2, 0x5a158ae8, 0x352dc121, 0xb849a5c2, 0xae96ed14, 0x569342dd, 0x970bd68e, 0x2b62b97c, 0x2d86006c, 0x184150c0, 0x54301b6, 0x80104e62, 0xca718c11, 0x86395631, 0x48c0c948, 0x6325a819, 0xd48863a5, 0xb18ed58c, 0x3c5a31e2, 0xd8c60ac6, 0x4d221a44, 0xa06a2303, 0xa4578d36, 0x443491b1, 0xd268a6c2, 0xa39a4d74, 0x6e05c318, 0xd70dc4b8, 0x318ab9b8, 0x4d87006c, 0x1c0db0e0, 0x4e31923, 0xe44ac72, 0x1ab1cc91, 0x47245639, 0xc958e48b, 0x63ac2f18, 0xd48875a3, 0xe9d6d14e, 0x33463ada, 0x34f109c6, 0xc5271e25, 0xac78b563, 0xec170f18, 0x5c3d8ae1, 0xf18b47b2, 0x2f18cd58, 0x7d95d3ec, 0xd14fb4bc, 0x3edae9f6, 0x6d863457, 0x20ad01, 0x3640c12, 0x90548c82, 0x5a520ad1, 0xa8204641, 0x29350946, 0xc411a3a1, 0xd68e8182, 0x321c9710, 0x805640c2, 0x59114888, 0x422b220d, 0xac8845a4, 0x2c0d9030, 0x4545d222, 0x166ba8b3, 0x27206519, 0x8db5646c, 0x1691b8ac, 0x40cab237, 0x68a9005e, 0xa40d7520, 0x6c40e2b, 0xd246d892, 0xc920020b, 0xc9413649, 0x2d192948, 0x64a5a525, 0xd46a9414, 0x3a5a9352, 0x39284a1a, 0x713168e9, 0x9d232641, 0x889a2564, 0x68d59354, 0x5a4d22b2, 0x274ac9a4, 0x222748d9, 0x9d3454ed, 0xd193a6ba, 0x4fd2724e, 0x8ac9fb56, 0x27f1693f, 0x25e49dab, 0x54468aa2, 0xe2ba88d7, 0x8a406c49, 0x20dd484d, 0xd52c2b00, 0xd688a603, 0xa2981754, 0x613d53d2, 0x7551688a, 0x4d2a2985, 0xbca62445, 0x98d254c4, 0x5452c2ba, 0x586d8ac3, 0x2d2b1161, 0xae04e52c, 0x5714b24e, 0x5792e2bc, 0x28eaf35c, 0xac41714b, 0x23552ca6, 0x9646acb2, 0x22b2c8d6, 0xea594f59, 0x4d514b2a, 0x5ada02d, 0xa8d8b546, 0xe29691d6, 0x5a4d5bc2, 0x597126aa, 0xc5ad2e2d, 0x9eb8c565, 0x9695d4b4, 0x405ddaa2, 0x778c0bc3, 0xab2ef1b1, 0xbe05252d, 0x917d028, 0x5f02f2fa, 0x8acbe349, 0x3041754b, 0x506082f, 0x9842a0c2, 0xd2e30454, 0xac115c61, 0x4579822b, 0xc62ca830, 0x24a4c595, 0xeb049718, 0x125e6092, 0x79826bcc, 0x2e2bb051, 0xd8ca06c5, 0x289b1942, 0x3552e2d3, 0x9846acc1, 0x1da9716d, 0xce056004, 0x1799c2ac, 0x423b3c, 0x2d8d0127, 0x3429b1a1, 0x137685b6, 0x1a56a8d0, 0x63034cd0, 0x8d2c6869, 0x55da58d, 0xd6ac3634, 0xd48ad015, 0xab5ad15a, 0x15f6b5a, 0x51a046ed, 0xcda0364d, 0xd0d94606, 0x651b1b28, 0x6c6812bb, 0xa04badc0, 0xa2b74515, 0xdd3556e9, 0xd15a04be, 0x6fc29340, 0x48e0014, 0x37e179c0, 0x3576fda7, 0x1c50d8d0, 0x53638a5b, 0xad035d71, 0x2915c928, 0xb681afb9, 0xd08c0084, 0x300248dc, 0x812473ca, 0x19d148ce, 0x45a53a2d, 0xace83567, 0xac171d08, 0x567422d3, 0xd9248e79, 0x26bb48d5, 0xecb45769, 0x8d1d96ba, 0x77da3b9e, 0x8aef025c, 0x3c45b1cf, 0x15478936, 0x1e26d8f2, 0x493bcc55, 0xcf414600, 0x2559e929, 0x7ad223d, 0xb6a0f623, 0x23d2959e, 0x4b567bd2, 0x69e98acf, 0xa0ab3d31, 0x88fa1367, 0xec8c1f54, 0x5e7d5a83, 0xf446cfa1, 0xa2bf4911, 0xfa35d7d1, 0x539e848c, 0x7f92b3fc, 0x6ad00244, 0x3fd159fe, 0x2567fa2d, 0xa052bcf4, 0xd2240a8d, 0xb02b4581, 0xd1a056b, 0xe82c26bd, 0xb49d0594, 0xb416d5a0, 0x805c82e2, 0x72102b90, 0x2e2d4209, 0xbaf43568, 0x2a57a150, 0x458552f4, 0x156bb0ab, 0xb63d115e, 0x92b86d, 0x4da1d028, 0x87d2343c, 0x6950fb46, 0xc3c51a1f, 0xa4d88d1a, 0x21e68f11, 0xda3c3a06, 0xd1425c89, 0x455a1d28, 0x68ad2245, 0xa8ad1535, 0xb45516a2, 0x8136874a, 0x16314891, 0xc1aec60d, 0x9d0ea468, 0x6ad5a352, 0x5a8d62b4, 0x1d4ad1ac, 0xa2c7457a, 0x1d35d8e9, 0x5b21d8af, 0x8f9b647c, 0x480092f, 0x4848da41, 0xb4690d23, 0xa4369521, 0xd1ac8491, 0xf23a4d91, 0x20a24268, 0xc92da3c8, 0x148d2615, 0x249c95a4, 0x735693d2, 0x6a4e8ad2, 0x52b49d1, 0x892a2369, 0xa8d16554, 0x46951aec, 0x5949d20b, 0x2b4b2d5a, 0x2cc5a966, 0x97a416ad, 0x979a2cbc, 0x8af2f35d, 0x4c45b241, 0x93798936, 0x26508e00, 0x426ccc57, 0x93415699, 0x9166948, 0x69a1ab4d, 0x509f3445, 0xecca55a6, 0x82449bc2, 0x126f27b3, 0xbcaece4d, 0x893a2549, 0xde97a6f4, 0x579bda4c, 0x796a9329, 0x2c4f2db2, 0x3295a9e6, 0x91e7d29d, 0x9fcae4ca, 0x6b32a4d, 0x502d5a81, 0xc56a05ad, 0xe6549f40, 0xdaa4ca95, 0x144340a1, 0xf1b2878c, 0x2995ab50, 0xd0294615, 0xf51a4928, 0x6349a30a, 0x4a658ad4, 0x4cae5241, 0xb949a5ca, 0x24176920, 0x50a482f5, 0x982b94c1, 0xaf524576, 0x4e150a48, 0x972924a5, 0xa492ed24, 0x6bd4925e, 0xd2517a92, 0x6c9962b, 0x2a42d952, 0x62d5489b, 0xb5403599, 0xb16ea846, 0x60049dcc, 0xc4ad5615, 0x3d5c57aa, 0x8057004a, 0x76b12d95, 0xcd2ad601, 0xab59b45a, 0x6017eb36, 0x54ac11bd, 0xb96815c3, 0x34571182, 0x5c46cae2, 0x5b2b04af, 0xac12ed7c, 0x68b60045, 0xd80d56c0, 0x345ac12f, 0x2c52a558, 0x89258c05, 0xd6295eb1, 0xd5ec569, 0xcb2c3656, 0xb4d96596, 0x2d60d76c, 0x7a45b3c2, 0x2eb06bf6, 0x4ca30025, 0x8e00a37b, 0xac972d50, 0x45b5426d, 0xd84ad6c1, 0xab5b4912, 0x6c456b61, 0x51ed509f, 0xb7d2e5aa, 0x8b6a94d, 0x5c295ae1, 0xb56b8d22, 0xee18ad70, 0x52b5aa53, 0x97405db5, 0x576e948, 0x4bad225d, 0x84bd7424, 0xbdd0d26e, 0x8354b552, 0x62f06d97, 0x552d5e11, 0xad7a24eb, 0xec94ad56, 0x24bdc125, 0xf64bd7b9, 0x2b5ecd26, 0x7e052b56, 0x972fd2b9, 0xbf02e5fa, 0xbd7e05d, 0x604142fc, 0x152c082e, 0x3054b97e, 0xaedf857, 0xb7e15ebf, 0x897afc4b, 0xebf1af5f, 0x58af7e45, 0x661c1b2d, 0x726cc38b, 0xd6d58b58, 0x489ae240, 0x776ac5bc, 0x2c958014, 0x5ec59ab6, 0x148f8c2, 0x3663415c, 0x8d05dc6d, 0xd171d2ab, 0xc75aae3a, 0x2af8d05f, 0xe449b31a, 0x55c68ae, 0x72468b92, 0x8afe48d5, 0x58d345c6, 0x4093294a, 0xeca89265, 0x969d94a5, 0x6634d5f2, 0x796ccbc3, 0x772f4d99, 0xcc22e34d, 0xbf99945c, 0x292f1a6, 0x47cdd230, 0x390a600b, 0x2a674093, 0x9d02ccec, 0x1533a069, 0xce81e67c, 0xb99d164, 0x67215f41, 0x96cd0cb0, 0x3434c1a1, 0xdb66869b, 0x7a1c6cd0, 0x4113390b, 0x4d282a69, 0xa2d9a506, 0xae721774, 0x825cd3ca, 0x734f4aba, 0xe42fea45, 0x299c953c, 0xac553550, 0x34d540c6, 0x592a9aa9, 0x326aa4f3, 0xae15cd55, 0x183392af, 0xd78366bc, 0x4d9af260, 0x6bcdb35e, 0x95bd7a36, 0x3652899c, 0x4b26ca55, 0xbb2a6cd9, 0x4157392b, 0x5dad2e6d, 0xd0b9b525, 0x9e7257f6, 0x8024ce52, 0xa3714a9b, 0xc0926e00, 0x51ba254d, 0xe0d93702, 0x57ddd2e6, 0x790c19ca, 0xb06f21b3, 0xbc96cde4, 0x1b3796d9, 0xce52def3, 0x4a9c0244, 0x70099380, 0xa5de01b6, 0x3850ab9c, 0x4aaf0c57, 0xfc405ce1, 0x3394b]) 10 11
def l_252 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb20001, 0x3c201a10, 0x28008830, 0xa0025001, 0x4094104, 0x8280013, 0x60a44050, 0x3000168, 0xc010600, 0x320c1882, 0xe4006a20, 0x1c8e0, 0x80080104, 0x210410, 0x70885844, 0x82b0013c, 0xb008560, 0x2c821640, 0xb4085a00, 0xd8416c00, 0xa005d002, 0x417470b, 0x660432, 0x19c10ce, 0x86800340, 0x1a400d00, 0x6b003484, 0xc800d638, 0x20439001, 0xc20e6007, 0x3a801c, 0xea3875, 0x43e001f0, 0xfa007c0, 0x3f801f42, 0x12007f28, 0x48222401, 0x4008a004, 0x80228111, 0x488b0045, 0x2500116, 0x94004a0, 0x25831281, 0x99004c80, 0x64013200, 0x2004c922, 0x8014400a, 0x510428, 0x14828a4, 0x54802a4, 0x15228a90, 0x57002b80, 0x5c58ae00, 0xd0e2e411, 0x818c10c5, 0x8031c018, 0x18c70063, 0x328018e, 0x8ca0c650, 0x338119a0, 0xcf106780, 0x5001a608, 0x5046a023, 0x841ac00d, 0x6d0235, 0x1b608db, 0x6e0c370, 0x1c410e20, 0x73023902, 0xda00e718, 0x7823b421, 0x400f0287, 0xe3e821f, 0x19030c7e, 0x424020c, 0x90900848, 0x43002121, 0xc0c8600, 0x40121e09, 0x11088804, 0x8022a091, 0x48b0245, 0x42300117, 0x8e02460, 0x23a091d0, 0x8f0c4780, 0x48112400, 0x40249822, 0xe0129189, 0x824bc225, 0x11322898, 0x84f80278, 0x942109f0, 0x524028c1, 0x4900a480, 0x28229209, 0xc04a6005, 0x4329a214, 0xaa0054, 0x12a80954, 0xab06554, 0x2ba01591, 0xb2005747, 0xcc016408, 0x40059822, 0x639682cb, 0x45e802e, 0x17c04bd, 0x25f412fa, 0x17f00bf0, 0x60402fe1, 0x811cc080, 0x28131011, 0xb04c5806, 0x1318018, 0x8c68063, 0x531e018d, 0xca0063c, 0x32801940, 0xcc806505, 0x32019900, 0x66473, 0x201a004d, 0x80684234, 0x39a300d1, 0x26a80346, 0x1ab00d50, 0x6b403561, 0xb600d692, 0xd8036c01, 0x80cdb046, 0xc037601b, 0xdd806e, 0x37649bb, 0xe200710, 0x38811c40, 0xe3167180, 0xa439d104, 0xe0676433, 0xe01df00e, 0x8677c03b, 0x1e200ef, 0x278833c4, 0x1e604f28, 0x79c43ce0, 0xec00f582, 0xb413d809, 0xe10f7007, 0xc03e409e, 0xf9827c, 0x3e831f4, 0x8fd047e8, 0x3fc09fc0, 0x2807fc6, 0xe0a0509, 0x900820a4, 0x83a12090, 0x686c342, 0x221010f, 0x68840442, 0x22401108, 0x89034480, 0x28051382, 0xa4445202, 0xe0116828, 0xc145c0a2, 0x1118008b, 0x4680a30, 0x11a828d4, 0x46c32360, 0x1e048f00, 0x800a3e09, 0x38090464, 0x20a47092, 0x4928a49, 0xba56012a, 0x29b4b4ac, 0xa79013c0, 0x9e804f20, 0x7b013d02, 0xf004f60a, 0x4013e109, 0x3508028, 0x14380a1, 0x150e0287, 0x54400a1c, 0x51a02881, 0x4680a340, 0x1e028d09, 0xb80a3c85, 0xe0297014, 0x4a5c152, 0x229a214c, 0x4a981544, 0x2a901538, 0xaac05521, 0xb3015590, 0xcc056602, 0x4095982a, 0x8456c42b, 0x96102af, 0xf58a02c3, 0x16a04b14, 0x5ac02d60, 0x6b00b580, 0xd002d649, 0x500ba025, 0x41aea017, 0x80bb405d, 0x12ed0176, 0xbbc05da, 0x2ef0d778, 0xbc805e40, 0xf4017904, 0xd055e802, 0x9017c80b, 0x4a5f202f, 0x18180be, 0x26061b03, 0x58400c18, 0x61203080, 0x900ac257, 0x4a032501, 0x290c9406, 0x20b2d119, 0xcc8266, 0x1334019a, 0xcd80668, 0x33e019b1, 0xcf8167c0, 0x41219f84, 0x34169223, 0x1a704d, 0x26a0035, 0x21a900d4, 0x6b40352, 0x9ad02d68, 0x6ba7b5b0, 0xb700db02, 0xdc036e01, 0x70adb806, 0x6037301b, 0x94dcc06e, 0x37d01b9, 0x4df436fa, 0x38201c00, 0xe1847042, 0x8d01c506, 0x34071a03, 0xe09c682e, 0x1720038, 0xdc888e4, 0x7300395, 0x5cc02e60, 0x7341b990, 0xd080e744, 0x5003a11d, 0x500ea027, 0x803aa09d, 0x8eeb0b75, 0x13be01db, 0xf00177c, 0xbc105e08, 0xf0c07840, 0xc501e184, 0x14778a03, 0xe05e604f, 0xc179e03c, 0x5e800f3, 0x27a203d0, 0xde980f44, 0x7b403d31, 0xed80f681, 0xba03db09, 0xe8ef7407, 0x80be401e, 0x84f9407c, 0x4be701f2, 0xfc007ce, 0x3f001f80, 0xfc837e01, 0xf501fa80, 0xd407ea03, 0xe01fa92f, 0x807fc03f, 0x1ff04ff, 0x18005c00, 0xe060f02c, 0x82c1c130, 0xc810640, 0x321c1902, 0xe0107008, 0xe0c1c0e0, 0x81080183, 0xc211210, 0x3098084a, 0x42706130, 0xa048500, 0x2d021603, 0xb8085a0c, 0x402170d0, 0x82868143, 0x1a1c030d, 0x287e0439, 0xa20830fc, 0x89804422, 0x270f1302, 0xb01c550e, 0xd8116c08, 0x61c5b022, 0x117808b, 0xc5e0e2f, 0x118818c2, 0xc6312318, 0x1a008ce0, 0x69063403, 0xa848d404, 0xf0237031, 0x8de0c6, 0x2380d1c, 0x28ec1476, 0xa3d031e0, 0x902047b1, 0x41832042, 0x1c14842a, 0x82f24009, 0x204a70a4, 0x832a4895, 0x4b20258, 0x12c81964, 0xcb30a598, 0x300196a5, 0xc1066081, 0x8198404, 0x32261813, 0xc099604c, 0x2658732, 0x99c04ce, 0x26703338, 0x99e14cf0, 0x68913440, 0xb204d902, 0xc8336409, 0x844da0a6, 0x339049b, 0x4e90a74, 0x53acf9d6, 0x4fc027d0, 0x3f009f80, 0xfc4a7e01, 0x440a1c1c, 0x10288814, 0x42a22051, 0x2898144, 0x2a260513, 0xe8a8144c, 0xa3005150, 0x8c054600, 0x34051a02, 0xf814685a, 0xe051f028, 0x8147caa3, 0x1d290294, 0x14b02a52, 0x52e06970, 0x4bd7a5e0, 0x4802a305, 0x400a9045, 0x102a8035, 0xc8aa2155, 0x6ad8954, 0xac0155f, 0xab101588, 0xac805620, 0xb6015908, 0xd80d6c02, 0x79f5b42a, 0x57e0ab, 0x16000b0, 0x2d8002c0, 0x16140b00, 0x58502c28, 0x63c0b0a5, 0x8f0ec781, 0x500b2415, 0xb0aca2f6, 0x48b5a05a, 0x6da816b, 0x1b6c05b5, 0xadb816d8, 0xb7215b70, 0xdd916ec0, 0x860dc302, 0x2037100b, 0xa15c502e, 0x371cbb8, 0xdd302e9, 0x17500ba6, 0x5dc02ea1, 0x7703bb80, 0xdf02ef81, 0x7c1bbe05, 0x3ef0017, 0x40bde15e, 0x2f8817c, 0x2be205f1, 0x301877c5, 0xc0c06060, 0x3018180, 0x1006060b, 0x4078200c, 0x6060b030, 0x8582c0c1, 0x160d0305, 0x183c0c1a, 0x60f17078, 0x8500c280, 0x142b0a01, 0x780c3c06, 0x10b0f078, 0xc1c46062, 0x5f120188, 0xc761624, 0x31e918f4, 0xc8a0e450, 0x23059180, 0x9406480b, 0x9019288c, 0x60652072, 0x9f94c2ca, 0x6640b2a, 0x19980ccc, 0xe6603330, 0x9ac0ccc2, 0x6b033581, 0xd40cd656, 0x50f3a819, 0x80cf0167, 0x233d499e, 0xd4c1e9e, 0xf5481aa4, 0xd5806a90, 0x5607ab00, 0x5e46af03, 0xc01adc1d, 0x206b8075, 0x81ae40d7, 0x6b9135c, 0x5af40d7a, 0x6bf075e8, 0xb282d805, 0xcc0b6601, 0x384d9c06, 0xa0f6911b, 0x40dba06d, 0x36e87b7, 0x3dc006e0, 0x37181b80, 0xdd60ee32, 0x7603bb00, 0xda06ed03, 0x689bb40d, 0x206f1037, 0x83bc42de, 0x16f42b79, 0x5c000dfc, 0x70203800, 0xc188e042, 0x11038707, 0x443e2207, 0x4038a01c, 0xc0e281f1, 0x78b91c5, 0x1e40071f, 0x39081c80, 0xe4207210, 0x9281c844, 0x4a172503, 0x415c9c1e, 0x807320b9, 0x1cd02e6, 0x736139b]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260001f, 0x83405c01, 0x1f1900d, 0xcac04644, 0x81598a09, 0xe9302f40, 0x60ed4a06, 0xb67c23b3, 0xe246e604, 0x5bce49dc, 0x12f8709, 0xee6426f2, 0xbca3d564, 0x6f6914ba, 0x2a8eed44, 0x4bc6523e, 0x3868f9b2, 0x2b00411b, 0x892402c, 0x50148ae, 0x1dab006, 0x8b404456, 0x89180a, 0x34a015a3, 0x402803, 0x52e00a05, 0x80301402, 0xed140c02, 0xd021aa81, 0xd46a0835, 0x680a9140, 0x68140392, 0xd80e0280, 0x30230060, 0x68093470, 0x1a110040, 0x5c0142a0, 0x7088099, 0x3201e150, 0xa86c020, 0x5b012248, 0x613602c, 0x2b80b854, 0x3215013, 0x81004cae, 0x81b08c08, 0x8a304e15, 0xc1d1560c, 0x49184146, 0x71512b09, 0xe6ae2d34, 0x70c515c5, 0xe8560702, 0x582124c0, 0x91ab0445, 0xb412c560, 0x3c910268, 0x30081a80, 0x1f6880fa, 0x22046910, 0x11944078, 0x1782806c, 0xb493058, 0x68a17136, 0x84ad5430, 0xa440c5ae, 0x2b6a014, 0x9a20548c, 0x817a440a, 0xe4d02906, 0x60cc2705, 0x424c1405, 0xb06a5583, 0xc4560dda, 0x10398b41, 0xa42206c9, 0x6c1b1440, 0x761781d0, 0x360f0930, 0x3f68a1e9, 0xae870d54, 0x1f244101, 0x4d01e068, 0x842307c, 0x28c16856, 0x7855834, 0xa5610923, 0x84468c21, 0xdab08cd2, 0x24b5a11, 0xd70458b, 0x612c2709, 0xc29c1705, 0x287a5584, 0x6a4d1112, 0x584e6ac2, 0x4e2d09f1, 0x88178441, 0xa01703e2, 0x5c144ae0, 0x2206c292, 0x9b0aa178, 0x2b15e0d4, 0x974474aa, 0x161a28ae, 0x6ba27b55, 0x460d059, 0x85c0d89a, 0x5c2b82d, 0x12a0848d, 0x82ea5c11, 0x5b05f0d, 0x410d1a0c, 0x14d823a6, 0x20240406, 0x80540902, 0x10250c81, 0xfcaa06e5, 0x881c1640, 0xb09504e4, 0x6c13d320, 0x1302031a, 0x1e0ca0d0, 0x388461b8, 0x518770ac, 0x204ab0f8, 0x6c42c57, 0x8d411866, 0xa461b5a3, 0x86868c33, 0xd1a8d2d2, 0xa342451a, 0xe0d06c49, 0x41ac220c, 0xf68e3405, 0xb0e05706, 0xa3561c82, 0x68758ac3, 0xcd220ed1, 0xb8398441, 0xf00d8512, 0x551e9a28, 0x7b6ba3ab, 0x1a0f2910, 0x330241e4, 0x1587d09c, 0x1f9ab0f0, 0x8b43fc56, 0xce09080, 0x241e422, 0x170b834, 0x8120d209, 0xc390361a, 0x6d14820b, 0xd1fdaa90, 0xb0484235, 0x20e60d06, 0x68341b01, 0x106f0783, 0xe82a0e81, 0xd83a8641, 0xfc510860, 0x6420caa0, 0x874d83f9, 0x2a0e00b0, 0x44934144, 0x51892278, 0x26cab12a, 0x4ac50246, 0x15315ca5, 0x1462289b, 0x89168e47, 0x1a311691, 0xa46b4a23, 0x89148f46, 0x42412691, 0xf2884593, 0x39185508, 0xa05c24da, 0x58962ac4, 0x662b130d, 0x884d45a2, 0x2e510974, 0x361402e1, 0x9e68a4e1, 0xae932d54, 0x4ea4427d, 0x4909d268, 0x284a7114, 0x6ac4e156, 0x147158a2, 0x9242922d, 0x9d28845, 0x4ae11849, 0x84692406, 0xc4d88e24, 0x5298af12, 0x36aa53b4, 0x2150d74a, 0xb93423c9, 0xb0902484, 0x449a1541, 0x884993c2, 0x3c550982, 0x6c264b21, 0xa2488559, 0x3214e950, 0x4a02c28d, 0x118500a8, 0x2d82b15a, 0x8ae5e134, 0x15c090bf, 0xc562c9ab, 0x8b58b459, 0x1a315e91, 0x858b4a2c, 0x90af04, 0x42d0ae16, 0x70485882, 0xa974d14b, 0xdb5d2cda, 0x14b846a5, 0xe5269609, 0x485c0242, 0x5c0d8b90, 0x472dc231, 0xaf0685eb, 0x2a170110, 0x5f25c2c0, 0x150b2088, 0x2cc32174, 0x2686006c, 0x1825b0bd, 0x5430db6, 0xbe4b861, 0x8ae18815, 0xc5e0202f, 0x2158c608, 0x71049a9a, 0xf2ae6d94, 0xb1c6918d, 0x83463a92, 0x5cfa6ac7, 0x8412a011, 0xac6394e0, 0x98958c82, 0x56339ab1, 0xd08b467c, 0xa8192910, 0x6523032d, 0x910ca688, 0x324a219a, 0x4a66a44, 0x1a44d82d, 0xa36358af, 0x4d968a6b, 0x9ae99ed5, 0x69a4436, 0x88c0d56a, 0x4351a21a, 0x32686c24, 0xe1b08d0d, 0xa1343702, 0x50dd4b81, 0x79ae088d, 0x687006c3, 0xc29b03c2, 0x6c11db21, 0xe409c713, 0x929a4158, 0x72a56108, 0x158e76ac, 0x3a62d1d1, 0x8873244, 0x1cc910d3, 0x85e3201b, 0x84324a75, 0x9a29d88d, 0xa743553b, 0xa910ef6b, 0x43241a1d, 0x109c76a3, 0x29ae158f, 0x914d110a, 0x58f349c7, 0xd1ab1d89, 0xb47ac563, 0xb0110f98, 0x5c3b5221, 0xf72b87b0, 0x1b1f0970, 0x7d85e330, 0x574472aa, 0x3951b1f8, 0x68a7ea5e, 0x9ead54fe, 0x8343fdae, 0xe646866, 0x82217a08, 0x86c85433, 0xe910cf0c, 0x43b92a1c, 0x46887426, 0x21fcd50f, 0xb6c3d5b, 0x90be0408, 0x30162060, 0xac878464, 0x34519150, 0x5747cab2, 0x406c91c, 0xa3a10119, 0x82a4642d, 0xd290668c, 0x4251aa0e, 0x49a83245, 0x20a0d10a, 0x5442422, 0x10d68e83, 0x2b21c97, 0xc8935644, 0x9169138a, 0x44452222, 0x84b88884, 0x2a2c0d8f, 0x9b55461a, 0x11196ba8, 0x5c1a22e9, 0x9c820144, 0x2c1591b0, 0x56471ab2, 0x1e8b48ec, 0x2220a051, 0x8301445c, 0x50c20b8, 0x4200a20e, 0xbc88036, 0xa42d1520, 0x35d475aa, 0x10902891, 0x80a2220d, 0x88582442, 0x41110d05, 0x44602a22, 0x40d88986, 0xa2385112, 0xe964484a, 0xb1256d88, 0xe02a21c0, 0x50939243, 0x66919302, 0x464e52b2, 0x436ac9f3, 0x9b28f15d, 0x961464a0, 0x9192f68e, 0x4a9a3252, 0x46a95b4a, 0xa549152d, 0x9344b926, 0x12d28894, 0x5a3a5455, 0xc9905c4c, 0xcd59344a, 0xa4de2b26, 0x54889c45, 0xe26a9113, 0xd2363d82, 0x553c68a9, 0xf5aea6ed, 0x689da444, 0x504913b4, 0x564fd272, 0x406ac9d2, 0x2d283159, 0x9492450a, 0x4913b488, 0x3112e254, 0x24895924, 0x2688d92c, 0xb455112f, 0x5416aaa2, 0x49228cd7, 0x89aa344b, 0x1b12e24, 0x84bc9229, 0x64889892, 0x22789513, 0x4a6c4dd3, 0x5140688a, 0x5b228ad, 0xa8990185, 0x36058f62, 0x261f00d0, 0x1a054630, 0x2ba96159, 0xad85a55c, 0x5155d24e, 0x584a3894, 0x29eb194d, 0xad255d68, 0x2473c122, 0xd7049ab7, 0x92baea93, 0xcbdb565d, 0x715d818a, 0xb65e2d32, 0xe06acd45, 0xaa980f42, 0x705d0882, 0xf4d726aa, 0x30aaaa04, 0x88a915d3, 0xaa979544, 0x44559a4a, 0x4f4a8a6b, 0x2a2a2d11, 0x1782554d, 0xd54d05a, 0x53c1e846, 0x25a6c125, 0x99a4d551, 0x35454c9e, 0x1596d8ac, 0x272b516, 0x81083457, 0xe9715e2b, 0xc111aa2b, 0x20b8b035, 0xb0985316, 0xf1265302, 0xd44c26ca, 0x811eac88, 0xb4b2b565, 0xcf159666, 0x14534222, 0x4c2a80e0, 0x3203a050, 0x1e944088, 0x1816a6a8, 0x13e322d9, 0x8d8b3468, 0x3c0516d, 0x13408c22, 0x16b6801f, 0xa03e05, 0x8b5c5408, 0x69316f0b, 0x55402b1e, 0x126aaf92, 0xb2c04f57, 0x93563cd1, 0x59736b4b, 0x44222e91, 0xa8638245, 0x90090f34, 0x44330321, 0x776a8762, 0x322f3181, 0xb9c683d6, 0x917a8d8, 0x33422192, 0x68076a34, 0x19409178, 0x45432c12, 0x82402cbc, 0x8130fc06, 0x88e02a33, 0x1155408, 0xe5f0292b, 0xe26abf85, 0x2ace4f44, 0xa2355a8a, 0x157447a7, 0x1a4aee9, 0x48be8146, 0x4a0597e0, 0x261fc0d0, 0x1d054678, 0x2f304175, 0xc315260c, 0x5704f2aa, 0x624aeb10, 0x4a4c515e, 0x1ea9558d, 0xa5d6392e, 0x9904bcc7, 0xa2f322d7, 0xc205064, 0x8171852a, 0xc144ae30, 0xb2a0c3a5, 0xe3185718, 0x595c6142, 0x40f84b8c, 0x30ae30e5, 0xd8ca06c6, 0x2c9b1952, 0x58565b63, 0x2602cc94, 0x13100068, 0x8f02a340, 0x4d55a0aa, 0x5989eb30, 0x47acca35, 0x324d5573, 0x46455832, 0x992ac8c0, 0x4ab33815, 0xccf05e67, 0x20682702, 0xa3441310, 0xb06c8f82, 0xd2ae0dd4, 0x1276741, 0x55a426ed, 0xa8ab8a85, 0xbed615d6, 0x628ddb02, 0x573e92ab, 0xb94badba, 0xa2b7a97d, 0xc0b556f9, 0xd75c46ae, 0x72dafb90, 0x2d816834, 0x3449b1a1, 0xb6c11db2, 0x28028d1, 0x4b205c11, 0xd2b540d, 0xf191a78c, 0xc6a23409, 0x9028d4c6, 0x205e0d02, 0x33400d8a, 0x502a028d, 0x9a2a0560, 0xb8d586c6, 0x9c0d8562, 0x46684932, 0xad48a2b1, 0xa2b46935, 0xd4b4d6b9, 0xd1af6aa, 0xb00a29e, 0x482b164, 0x1ae110d2, 0x35439532, 0x1b48c0d9, 0x6341eb19, 0x8db46c6d, 0xd0d304, 0x399221b, 0x4048d9b4, 0xa1aa090d, 0xc06c6ce2, 0xd8fd4b8d, 0x8892aa40, 0x9add1456, 0xfa919a32, 0x4d6eda29, 0xbc6aadb3, 0x122a60d1, 0x7ea64358, 0x683002c, 0x36413106, 0x689082a, 0x2b00d554, 0x5e6fc29, 0x5a526ae1, 0xca68b051, 0xad92356b, 0x8934fe48, 0x470da737, 0x1048e001, 0x638a1b1c, 0x3a6c718b, 0xb1916b8e, 0xc40b2b51, 0x4c4201a0, 0x440a8da0, 0x455641aa, 0xa929ae49, 0x26b94915, 0xc8b466d9, 0xd5155068, 0x645b2386, 0x28ce6846, 0x39e5195b, 0x234760ab, 0x1e18aeef, 0x1ab3a049, 0x4eac5675, 0x2919d78b, 0xa749a33a, 0x1248e9b4, 0x23ac171d, 0x99247489, 0x15d9248e, 0x55aabb8d, 0x6aeeb5d7, 0xa4915da4, 0x2476d26b, 0xdb248ed1, 0xa33a04d9, 0xefb47764, 0x511d1268, 0x748aa3b4, 0x288f025c, 0x3b8551d4, 0x16c754b2, 0x1df468f1, 0x5b63c69b, 0x8f215479, 0xc551e04b, 0x57812e3c, 0xd08e2083, 0x34015d5, 0x41467789, 0x19f32acf, 0x112b3fa9, 0xad053468, 0x3515e146, 0x4e0d012c, 0xea2acf49, 0xab3dc959, 0xf8c567c1, 0x911f28b4, 0x7b5a83d6, 0x688f6230, 0x3de911ec, 0xa447aca2, 0x83c04af7, 0xaf3e84d, 0xafca367e, 0x2d55fb68, 0x47f1aebe, 0x76a0faa4, 0x23ec8c1f, 0xd2447d9a, 0xd1f5268f, 0x812bf48, 0xacff14e1, 0xfe959f42, 0x56805ab3, 0x38b5014, 0xa2400912, 0x2447d4, 0x4d84304b, 0x814af3d4, 0x68b03236, 0xc04d5608, 0xa44825ae, 0x1eb26903, 0x22c0e8d, 0xd0584d11, 0x255a0c29, 0x6835273f, 0xe6ad0325, 0xd41f15a0, 0xd14484e2, 0x7207488f, 0x44ae4201, 0xab0925c8, 0x2a174470, 0x5e7b89b4, 0xff46d0b1, 0xa2c2e979, 0x7b55861, 0x4d2196bb, 0x8011a3de, 0x288ef920, 0x3f6551f0, 0xa447c4b2, 0x2084a900, 0x9a240499, 0x90c35483, 0x6db20f6c, 0x47809043, 0x60310e81, 0xb45251a2, 0xa2468bca, 0x5e394ad1, 0x789b47b1, 0x8f111468, 0x3e91a256, 0x4a881a34, 0x2346b10b, 0x26c40916, 0xf934891, 0x55223289, 0x89da3c40, 0x2ad1425c, 0x458d5a2a, 0x45a8b62b, 0x22b48917, 0x92e45651, 0xb1813684, 0xad563268, 0x48cdaec5, 0x126918a4, 0x743c0523, 0x81568d4a, 0x5a366ad1, 0xe22d46f1, 0x890f8148, 0x40052312, 0x14790ae4, 0x22029108, 0xaf4544da, 0x1db458e8, 0xd76376ab, 0x88c0a478, 0x2915934, 0x44a05224, 0x14489c0c, 0x2322a916, 0x8b645a59, 0x91b2448f, 0xe9923b4a, 0x88fdb646, 0x22a91401, 0x44820921, 0x6a469281, 0x1a534ad2, 0x75ab4b0d, 0x6d30c579, 0x8c91a424, 0x46925a3c, 0x4468d21a, 0x1ac8ad2a, 0x2224591d, 0x8d24849b, 0x91d22486, 0x68f22254, 0x4985724b, 0x3569392b, 0xa518ad28, 0xd224a516, 0x927a4493, 0x88da112b, 0x5959a2ca, 0x76bb28b5, 0xa4aa9125, 0x10249551, 0x5a5949d2, 0x69ab4a89, 0xb52dc569, 0x860925c8, 0x24955224, 0xe64b9220, 0x1248a091, 0x27236918, 0xd165e4bd, 0x96daacbe, 0x493035d, 0x49e8d247, 0x82492012, 0x24b05124, 0x1224c45b, 0x92b25494, 0x69b2514c, 0x4969a24c, 0xb6c92fb5, 0xa4980625, 0x9015844a, 0x9ca003a1, 0x28229b60, 0x9b328471, 0xda13e670, 0x266902bc, 0x34254f41, 0xabcdc55a, 0x3e15a9e0, 0x91e0a48b, 0xa0126cfc, 0x4af42a4f, 0x516d5a86, 0xc57a462b, 0xea78b551, 0xc2655516, 0xd3315c12, 0x6118dc04, 0x59a0ab09, 0xe49b3524, 0xb4d6d58d, 0x445a9b22, 0x1269488d, 0xcc0a4d25, 0x6a258540, 0xd00f43d0, 0x5d0d42ac, 0xf926b378, 0xaace24f5, 0x3995d7b8, 0x97a75489, 0x9dda4cec, 0x68938244, 0xce895272, 0x82d0f812, 0x43606b34, 0x892ce00f, 0xb3912d7e, 0x84f5ef26, 0xc9e5aa4e, 0xb8b13d36, 0xe4fa53a7, 0x6a4c9fca, 0xd4dd04b0, 0x781ed020, 0x6d389563, 0x4d5a0d4, 0x56a0dad5, 0x72289424, 0x2a3d2492, 0xf5124835, 0x911ee2c8, 0xa1daa40c, 0x8c944c60, 0x5071a20f, 0x924a2a36, 0x1ef288f5, 0x1a040e8d, 0x8f6124a2, 0x1151ed24, 0xd0dc0ad1, 0xe06a5101, 0x2cd60f44, 0x81266942, 0x1236254f, 0xe4a2cea5, 0xbd461529, 0x1c8d68f2, 0x45a111ec, 0x9069343a, 0x9251a052, 0x1c015a38, 0x148a303a, 0x13c2ad24, 0xbb4a85c, 0x52e17a96, 0x92a7c493, 0xa9a2bb1b, 0x52953657, 0x907a55a7, 0xe9769e4b, 0xea812f53, 0x28bd50b5, 0xe0a0172a, 0xa25ca4ca, 0x72982a14, 0x4c285325, 0xb94e150a, 0x38572980, 0x508492e5, 0x990b94a0, 0xb65481b2, 0x5326ca94, 0x1627a6d9, 0xe40ad45, 0x6a5201d, 0x3500f6a8, 0x12a7c893, 0x67b2ab1c, 0xd1ed528d, 0x951355a0, 0x1192772c, 0x6a8ab252, 0xd4ad5615, 0xad5c57aa, 0x281d0e80, 0xdcdf04e5, 0x502aad20, 0xbb580571, 0x6c17eb20, 0x2a7cc935, 0x6e26d1c9, 0x9d4f04de, 0x5ba37ab4, 0x95e144ab, 0xafd2ed7a, 0x68b61a5f, 0xd22d56c4, 0x35db29ab, 0x2d16bf67, 0x4b60aa17, 0xc70026ac, 0xe4d8550a, 0xdacd2acd, 0x468a7125, 0xed6ad56b, 0x81345b5a, 0x903b0293, 0xd0920aa1, 0xc8fc9447, 0x70d51ff4, 0x64aea305, 0xbb8d107c, 0x925791b2, 0xfd1347d4, 0xd0200488, 0x7d892572, 0x8a8fb924, 0x57c5b2b9, 0x82585d2e, 0x6c008a70, 0xc9b1c413, 0xb0ba469c, 0x8d36c168, 0x4b09aad7, 0x82493a13, 0xac2e991f, 0x381d0fc0, 0x156a06a5, 0xd0268b01, 0x54fd926a, 0xea4d23b2, 0x529e49ac, 0xc82bd629, 0x22d708d6, 0x6124d861, 0x52c969d, 0xb1c9258c, 0x2d96586c, 0x59a9b2cc, 0xc6ca85ae, 0x44002b3d, 0xc2295007, 0xcb684db3, 0x84a9fc24, 0x59e89ac7, 0xc49b6824, 0xa542d1ab, 0x4b549d89, 0x1aa16c96, 0xf1235a65, 0x4a2d0179, 0x7c0b4e30, 0x473c022a, 0xd709b6a8, 0x2bdba13e, 0xfe9256c4, 0x5165825a, 0xb78a3c14, 0x29f7014d, 0x56e55ee6, 0xa57b9d2b, 0xaf34b577, 0xe2b5ead5, 0x586c57be, 0x916f118b, 0xc3c42662, 0xb02d6b25, 0x29e21185, 0xe94db60a, 0x5ad94ac2, 0x722b5b6d, 0x88dac5ab, 0xb4912da4, 0x54390125, 0xc298788, 0xadbe972, 0x70845170, 0x5185d09b, 0xb892b418, 0x8ad72356, 0x57716ae5, 0xa44b8d22, 0x1fe24971, 0x1ac1855, 0xb6c83d3b, 0x174e50a, 0xd8189add, 0xf2ab7113, 0x25d4575f, 0x6a5ebb12, 0x12ee6937, 0xad225d29, 0x5a76825b, 0xcc0d6da0, 0x25ba41e9, 0xe325b039, 0x9ec004d6, 0x78354bac, 0x162f16d9, 0xbd1275e5, 0x5a73825, 0x9e80d540, 0x45b6c1e, 0x60124ad9, 0x89acb44b, 0xb7213d83, 0x8912b828, 0x2bc122dd, 0x94bd7b25, 0x25f4d26f, 0xc124bdc1, 0xb4e804b7, 0xf0292820, 0xb87a855b, 0x176ff0, 0x25c042f6, 0x5b25b011, 0xaae0854a, 0x8315c83c, 0x57b072bb, 0xc252ee10, 0x6bd8525e, 0x61917b0b, 0x95c3d82e, 0x2fe4b97e, 0xc2e60414, 0x98105cc0, 0xa972112b, 0xcbf42860, 0xe0a18185, 0x660a542f, 0x796cc383, 0xb3104d98, 0x322c5e2d, 0x5a74825c, 0x240d5420, 0x256d41ee, 0x5c25b019, 0x9ee264d6, 0x79255aec, 0x9930c6ab, 0xbea325dc, 0x4ad86564, 0x62ed5b16, 0x17c612f, 0x4ea04a2f, 0x81ba860b, 0xe7d0555d, 0x81771a0a, 0x5c802fe3, 0xd25b0212, 0xad0c4de5, 0x957850a, 0x7f232bb9, 0x9d1b64e5, 0x7577a37b, 0x50d17174, 0x57bedaae, 0x326bb973, 0x2e66ad7f, 0x8da6c3ec, 0x1585f02d, 0xc74aa9f6, 0x46c3095d, 0xe3cd16e8, 0x35dc7daa, 0x2e9468bd, 0xc321d609, 0x90b15c3e, 0x57224d, 0xdc902a8c, 0x62ac3085, 0x2dd48da1, 0x3355c95a, 0xd28a6bb9, 0x14925d68, 0x4b0b1648, 0x8a0b4ee0, 0x455dc1aa, 0x1e09a7f0, 0x96c10497, 0x4393597c, 0x5361828b, 0xbb11a64a, 0x4a578235, 0x65897b29, 0x24cb5a7, 0x32b24995, 0xb665e1b, 0x998a6ccc, 0x51b30b6b, 0xd3bc12de, 0x308aa302, 0x2af41373, 0x12d8249, 0x373428b3, 0xc51ad145, 0x6985b46b, 0x5ad52ed4, 0x46c2db26, 0xf368d9ba, 0xb82804e, 0x4281b188, 0x8ca903e, 0x4001397e, 0x5e9182b, 0xaf60d547, 0x8536f822, 0xd810ab9c, 0x42de8415, 0xfa705dd2, 0x248f530b, 0xb86893bc, 0x125f1e92, 0x2d164d66, 0xa153b10a, 0x5e912aba, 0x90adeba5, 0xbfb495dd, 0xea8d76e2, 0x53ca122d, 0xfb4abb7a, 0x2def095e, 0xc225ddfd, 0x93894bf, 0xcf016674, 0x799e834, 0x3041b33f, 0x9545f0a2, 0x3402c8df, 0x222fa0d, 0x99d85470, 0x21117e06, 0x4cf82a38, 0xe0499d81, 0x86821733, 0x185cd002, 0xb3432c0c, 0x15306885, 0xd9a326cd, 0x911b3476, 0x5c6102e6, 0x4a088c28, 0x32696153, 0xa696cd30, 0x970512b9, 0xd042a1f0, 0x3c0b012, 0x182088aa, 0x5552017, 0x5830ada6, 0xcaee9e55, 0xba8a5518, 0x171014b, 0xcd412e0a, 0x22b87b05, 0x22fe0d35, 0x18647082, 0x534d0d0c, 0x5c0c6aa0, 0x79ac134d, 0x345b35a2, 0x54a31225, 0x5b4c962a, 0xa251a4d3, 0xab154b18, 0x5128e269, 0xd64aa58e, 0x249ab014, 0x6b857359, 0x86cd7830, 0x35b2a1af, 0x13053657, 0x9b0a6cd8, 0x71b3626d, 0xca4cae6c, 0x52894e15, 0x26cc5536, 0x426cd9cb, 0x70500b9b, 0x70aa4249, 0x320c011d, 0xd4154870, 0x2218c2ee, 0x6225cf19, 0xab6ce556, 0xb6255a6c, 0x5721b4bb, 0xdad2e0a2, 0x2b9b685c, 0x51e4d211, 0x964b20a2, 0x3682d14d, 0x8146e009, 0x1b9924dc, 0x29b37525, 0x4bd9a261, 0x66c994b5, 0x25ee8d37, 0x8a54ca92, 0x12f8469b, 0xd12a6569, 0x49b8824d, 0xee973742, 0x6cde4306, 0x7b2c1bd0, 0x286f85b3, 0x8525cdd9, 0x1b37d6d9, 0xbf92e6fd, 0x48982a5c, 0x70295380, 0xb6ce0932, 0xf60b9c1, 0xd2a42257, 0x261821dd, 0xa1552505, 0x14042ef0, 0xf252f292, 0xef0e5563, 0x125586ca, 0x730a4adc, 0xe12e70c5, 0xb9c405c3, 0xf28d2124, 0x64cb1225, 0x834d1852, 0x3]) 17 6 11 10 7
set_option maxHeartbeats 0 in
theorem rc_252 : dagCheckRootsF m_252 g_252 bds_252 (dagRefF 906 (dagTraceF m_252 s_252 8 f_252) l_252 0) s_252 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_252_0 : treeBlockF 0 16 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_252_1 : treeBlockF 16 32 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_252_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_252_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_2 : treeBlockF 32 48 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_1 (fun _ h1 h2 => treeBlockF_at nb_252_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_3 : treeBlockF 48 64 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_2 (fun _ h1 h2 => treeBlockF_at nb_252_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_4 : treeBlockF 64 80 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_3 (fun _ h1 h2 => treeBlockF_at nb_252_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_5 : treeBlockF 80 96 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_4 (fun _ h1 h2 => treeBlockF_at nb_252_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_6 : treeBlockF 96 112 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_5 (fun _ h1 h2 => treeBlockF_at nb_252_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_7 : treeBlockF 112 128 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_6 (fun _ h1 h2 => treeBlockF_at nb_252_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_8 : treeBlockF 128 144 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_7 (fun _ h1 h2 => treeBlockF_at nb_252_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_9 : treeBlockF 144 160 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_8 (fun _ h1 h2 => treeBlockF_at nb_252_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_10 : treeBlockF 160 176 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_9 (fun _ h1 h2 => treeBlockF_at nb_252_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_11 : treeBlockF 176 192 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_10 (fun _ h1 h2 => treeBlockF_at nb_252_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_12 : treeBlockF 192 208 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_11 (fun _ h1 h2 => treeBlockF_at nb_252_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_13 : treeBlockF 208 224 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_12 (fun _ h1 h2 => treeBlockF_at nb_252_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_14 : treeBlockF 224 240 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_13 (fun _ h1 h2 => treeBlockF_at nb_252_14 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_15 : treeBlockF 240 256 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_14 (fun _ h1 h2 => treeBlockF_at nb_252_15 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_16 : treeBlockF 256 272 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_15 (fun _ h1 h2 => treeBlockF_at nb_252_16 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_17 : treeBlockF 272 288 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_16 (fun _ h1 h2 => treeBlockF_at nb_252_17 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_18 : treeBlockF 288 304 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_17 (fun _ h1 h2 => treeBlockF_at nb_252_18 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_19 : treeBlockF 304 320 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_18 (fun _ h1 h2 => treeBlockF_at nb_252_19 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_20 : treeBlockF 320 336 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_19 (fun _ h1 h2 => treeBlockF_at nb_252_20 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_21 : treeBlockF 336 352 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_20 (fun _ h1 h2 => treeBlockF_at nb_252_21 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_22 : treeBlockF 352 368 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_21 (fun _ h1 h2 => treeBlockF_at nb_252_22 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_23 : treeBlockF 368 384 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_22 (fun _ h1 h2 => treeBlockF_at nb_252_23 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_24 : treeBlockF 384 400 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_23 (fun _ h1 h2 => treeBlockF_at nb_252_24 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_25 : treeBlockF 400 416 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_24 (fun _ h1 h2 => treeBlockF_at nb_252_25 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_26 : treeBlockF 416 432 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_25 (fun _ h1 h2 => treeBlockF_at nb_252_26 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_27 : treeBlockF 432 448 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_26 (fun _ h1 h2 => treeBlockF_at nb_252_27 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_28 : treeBlockF 448 464 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_27 (fun _ h1 h2 => treeBlockF_at nb_252_28 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_29 : treeBlockF 464 480 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_28 (fun _ h1 h2 => treeBlockF_at nb_252_29 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_30 : treeBlockF 480 496 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_29 (fun _ h1 h2 => treeBlockF_at nb_252_30 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_31 : treeBlockF 496 512 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_30 (fun _ h1 h2 => treeBlockF_at nb_252_31 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_32 : treeBlockF 512 528 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_31 (fun _ h1 h2 => treeBlockF_at nb_252_32 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_33 : treeBlockF 528 544 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_32 (fun _ h1 h2 => treeBlockF_at nb_252_33 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_34 : treeBlockF 544 560 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_33 (fun _ h1 h2 => treeBlockF_at nb_252_34 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_35 : treeBlockF 560 576 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_34 (fun _ h1 h2 => treeBlockF_at nb_252_35 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_36 : treeBlockF 576 592 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_35 (fun _ h1 h2 => treeBlockF_at nb_252_36 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_37 : treeBlockF 592 608 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_36 (fun _ h1 h2 => treeBlockF_at nb_252_37 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_38 : treeBlockF 608 624 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_38 : ∀ k, 0 ≤ k → k < 624 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_37 (fun _ h1 h2 => treeBlockF_at nb_252_38 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_39 : treeBlockF 624 640 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_39 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_38 (fun _ h1 h2 => treeBlockF_at nb_252_39 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_40 : treeBlockF 640 656 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_40 : ∀ k, 0 ≤ k → k < 656 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_39 (fun _ h1 h2 => treeBlockF_at nb_252_40 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_41 : treeBlockF 656 672 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_41 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_40 (fun _ h1 h2 => treeBlockF_at nb_252_41 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_42 : treeBlockF 672 688 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_42 : ∀ k, 0 ≤ k → k < 688 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_41 (fun _ h1 h2 => treeBlockF_at nb_252_42 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_43 : treeBlockF 688 704 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_43 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_42 (fun _ h1 h2 => treeBlockF_at nb_252_43 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_44 : treeBlockF 704 720 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_44 : ∀ k, 0 ≤ k → k < 720 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_43 (fun _ h1 h2 => treeBlockF_at nb_252_44 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_45 : treeBlockF 720 736 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_45 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_44 (fun _ h1 h2 => treeBlockF_at nb_252_45 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_46 : treeBlockF 736 752 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_46 : ∀ k, 0 ≤ k → k < 752 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_45 (fun _ h1 h2 => treeBlockF_at nb_252_46 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_47 : treeBlockF 752 768 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_47 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_46 (fun _ h1 h2 => treeBlockF_at nb_252_47 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_48 : treeBlockF 768 784 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_48 : ∀ k, 0 ≤ k → k < 784 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_47 (fun _ h1 h2 => treeBlockF_at nb_252_48 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_49 : treeBlockF 784 800 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_49 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_48 (fun _ h1 h2 => treeBlockF_at nb_252_49 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_50 : treeBlockF 800 816 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_50 : ∀ k, 0 ≤ k → k < 816 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_49 (fun _ h1 h2 => treeBlockF_at nb_252_50 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_51 : treeBlockF 816 832 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_51 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_50 (fun _ h1 h2 => treeBlockF_at nb_252_51 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_52 : treeBlockF 832 848 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_52 : ∀ k, 0 ≤ k → k < 848 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_51 (fun _ h1 h2 => treeBlockF_at nb_252_52 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_53 : treeBlockF 848 864 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_53 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_52 (fun _ h1 h2 => treeBlockF_at nb_252_53 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_54 : treeBlockF 864 880 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_54 : ∀ k, 0 ≤ k → k < 880 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_53 (fun _ h1 h2 => treeBlockF_at nb_252_54 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_55 : treeBlockF 880 896 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_55 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_54 (fun _ h1 h2 => treeBlockF_at nb_252_55 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_252_56 : treeBlockF 896 906 (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) = true := by decide +kernel
theorem nj_252_56 : ∀ k, 0 ≤ k → k < 906 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := block_join nj_252_55 (fun _ h1 h2 => treeBlockF_at nb_252_56 h1 h2)
theorem nc_252 : ∀ k, 0 ≤ k → k < 906 → (dagCheckNodeF m_252 g_252 bds_252 906 (dagTraceF m_252 s_252 8 f_252) l_252) k = true := nj_252_56
theorem lb_252 : LowerBin m_252 s_252 g_252 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_252 sub_252 gl_252 rc_252 nc_252

def m_253 : Nat := 0xffffffffffffffff
def s_253 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_253 : Nat := 0x1777777f177f7f7f
def bds_253 : List (Nat × List Nat × Nat × Nat) := [(m_252, s_252, 9, g_252)]
theorem kn_253 : KnownBin bds_253 := by
  intro b hb; simp only [bds_253, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_252

theorem sub_253 : ∀ b ∈ bds_253, m_253 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_253, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_253 : ∀ b ∈ bds_253, canon b.1 g_253 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_253, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_253 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_253 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_253 : dagCheckRootsF m_253 g_253 bds_253 (dagRefF 0 (dagTraceF m_253 s_253 9 f_253) l_253 0) s_253 9 = true := by decide +kernel
theorem nc_253 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_253 g_253 bds_253 0 (dagTraceF m_253 s_253 9 f_253) l_253) k = true := by omega
theorem lb_253 : LowerBin m_253 s_253 g_253 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_253 sub_253 gl_253 rc_253 nc_253

theorem root_lb : LowerBin fullMask rootStock (canon fullMask 16755792500869857408) 10 := by
  exact lb_253

def wg : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [13, 15]⟩]
def witness : Circuit := ⟨wg, 16⟩
theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Nat.testBit 16755792500869857408 (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by decide +kernel
theorem root_for_witness : LowerBin fullMask rootStock (canon fullMask 16755792500869857408) (11 - 1) := by
  intro vs hb hv
  have h := root_lb vs hb hv
  omega
end PEqualNP.Outside.L_meta_91438
theorem PEqualNP.Outside.L_meta_91438 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901261952 * 2 ^ 32 + 3900735616) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901261952 * 2 ^ 32 + 3900735616) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_91438.table2_from_lowerBin 16755792500869857408 11 PEqualNP.Outside.L_meta_91438.root_for_witness PEqualNP.Outside.L_meta_91438.wg 16 rfl PEqualNP.Outside.L_meta_91438.witness_mono PEqualNP.Outside.L_meta_91438.witness_eval
