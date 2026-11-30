import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92696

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

def m_0 : Nat := 0x22002200220022
def s_0 : List Nat := [0x2000200020002, 0x2200000022, 0x220022]
def g_0 : Nat := 0x200020022
def ep_0 : Nat := 0x2002000000002000000200000000000000000000000020002000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22002200220022 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22002200220022 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa000a000a000a
def s_1 : List Nat := [0x2000200020002, 0xa0000000a, 0xa000a]
def g_1 : Nat := 0x20002000a
def ep_1 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa000a000a000a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa000a000a000a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0xa0a00000a0a
def s_3 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_3 : Nat := 0x20000020a
def ep_3 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_3 : ep_3 = edgePack 0xa0a00000a0a g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaa000000aa
def s_4 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_4 : Nat := 0x20000002a
def ep_4 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaa000000aa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x3300000033000000
def s_5 : List Nat := [0x1100000011000000, 0x300000003000000, 0x33000000]
def g_5 : Nat := 0x100000013000000
def ep_5 : Nat := 0x1200000000000000000000000000000000000000010000000200000000000000000000000100000010000000
theorem epk_5 : ep_5 = edgePack 0x3300000033000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x3300000033000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x44444444
def s_6 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_6 : Nat := 0x40444
def ep_6 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x44444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x4444444400000000
def s_7 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_7 : Nat := 0x4044400000000
def ep_7 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444400000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x5050505000000000
def s_8 : List Nat := [0x1010101000000000, 0x50005000000000, 0x505000000000]
def g_8 : Nat := 0x10105000000000
def ep_8 : Nat := 0x1040000000000010004000000000000000000000000000101000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x5050505000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x5050505000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xc0c0c0c
def s_9 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_9 : Nat := 0x4040c
def ep_9 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xaa00aa
def s_10 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_10 : Nat := 0x2002a
def ep_10 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_10 : ep_10 = edgePack 0xaa00aa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0x5500550000000000
def s_11 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_11 : Nat := 0x100150000000000
def ep_11 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x5500550000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0x5500550000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xcc00cc
def s_12 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_12 : Nat := 0x4004c
def ep_12 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_12 : ep_12 = edgePack 0xcc00cc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0xf000f0
def s_13 : List Nat := [0x500050, 0x300030, 0xf0]
def g_13 : Nat := 0x100070
def ep_13 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_13 : ep_13 = edgePack 0xf000f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xaaaa
def s_14 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_14 : Nat := 0x22a
def ep_14 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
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

def m_15 : Nat := 0x5555000000000000
def s_15 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_15 : Nat := 0x115000000000000
def ep_15 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x5555000000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0x5555000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xcccc
def s_16 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_16 : Nat := 0x44c
def ep_16 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_16 : ep_16 = edgePack 0xcccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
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

def m_17 : Nat := 0xf0f0
def s_17 : List Nat := [0x5050, 0x3030, 0xf0]
def g_17 : Nat := 0x1070
def ep_17 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_17 : ep_17 = edgePack 0xf0f0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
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

def m_18 : Nat := 0xff00
def s_18 : List Nat := [0x5500, 0x3300, 0xf00]
def g_18 : Nat := 0x1700
def ep_18 : Nat := 0x60000000000000012000000000000001400
theorem epk_18 : ep_18 = edgePack 0xff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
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

def m_19 : Nat := 0xff0000
def s_19 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_19 : Nat := 0x170000
def ep_19 : Nat := 0x6000000000000001200000000000000140000
theorem epk_19 : ep_19 = edgePack 0xff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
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

def m_20 : Nat := 0x2222222222222222
def s_20 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_20 : Nat := 0x202020222
def ep_20 : Nat := 0x202022000000002000000200000000200000020000000020202020000000000000000000000000000000000
theorem epk_20 : ep_20 = edgePack 0x2222222222222222 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xa0a0a0a0a0a0a0a
def s_21 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_21 : Nat := 0x20202020a
def ep_21 : Nat := 0x202020800000002000000080000000200000008000000000000000000000002020202000000000000000000
theorem epk_21 : ep_21 = edgePack 0xa0a0a0a0a0a0a0a g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x5050505050505050
def s_22 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_22 : Nat := 0x10105010101050
def ep_22 : Nat := 0x1000000000001040000000400010004000000040000000000000000000101000101010000000000000000000
theorem epk_22 : ep_22 = edgePack 0x5050505050505050 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_22 : ∀ b ∈ bds_22, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xc0c0c0c0c0c0c0c
def s_23 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_23 : Nat := 0x404040004040c
def ep_23 : Nat := 0x800000400000004080004000000040008000000000000000000000000000000000004040400040400
theorem epk_23 : ep_23 = edgePack 0xc0c0c0c0c0c0c0c g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_23 : ∀ b ∈ bds_23, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x3030303030303030
def s_24 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_24 : Nat := 0x10101010101030
def ep_24 : Nat := 0x1000002000001000000000200010000000000020000000000000000000000000000000000010101010101000
theorem epk_24 : ep_24 = edgePack 0x3030303030303030 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_24_2 (Nat.sub p 64)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 64 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 64 (dagTraceF m_24 s_24 5 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaa00aa00aa00aa
def s_25 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_25 : Nat := 0x20002002a
def ep_25 : Nat := 0x2002800000002000000280000000000000000000000020002000800000002000200200000000000000000
theorem epk_25 : ep_25 = edgePack 0xaa00aa00aa00aa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_10, s_10, 4, g_10)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_4
  · exact lb_10
theorem sub_25 : ∀ b ∈ bds_25, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 43 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 43 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x5500550055005500
def s_26 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_26 : Nat := 0x100150011001500
def ep_26 : Nat := 0x1000000000001400000004000000000000000000010004000000040001001000110010000000000000000000
theorem epk_26 : ep_26 = edgePack 0x5500550055005500 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_26 : ∀ b ∈ bds_26, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x33003300330033
def s_27 : List Nat := [0x11001100110011, 0x3000300030003, 0x3300000033, 0x330033]
def g_27 : Nat := 0x11001300130033
def ep_27 : Nat := 0x2002000000002000000200000000000000000000000020002000000000000000000000011001000100000
theorem epk_27 : ep_27 = edgePack 0x33003300330033 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_27 : ∀ b ∈ bds_27, 0x33003300330033 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcc00cc00cc00cc
def s_28 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_28 : Nat := 0x400440004004c
def ep_28 : Nat := 0x800000040000000480000000000000000000400000004000800000000000000000004004400040040
theorem epk_28 : ep_28 = edgePack 0xcc00cc00cc00cc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_28 : ∀ b ∈ bds_28, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3300330033003300
def s_29 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_29 : Nat := 0x100110013001300
def ep_29 : Nat := 0x1200020000001000000000000000000000000000010000000200020000000000000000000100110010001000
theorem epk_29 : ep_29 = edgePack 0x3300330033003300 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_29 : ∀ b ∈ bds_29, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf000f000f000f
def s_30 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_30 : Nat := 0x500070007000f
def ep_30 : Nat := 0x2000800000002000000080000000000000000000000000000000000000002000200000005000400040000
theorem epk_30 : ep_30 = edgePack 0xf000f000f000f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_30 : ∀ b ∈ bds_30, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf000f000f000f0
def s_31 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_31 : Nat := 0x10005000100070
def ep_31 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_31 : ep_31 = edgePack 0xf000f000f000f0 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_31 : ∀ b ∈ bds_31, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xaaaa0000aaaa
def s_32 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_32 : Nat := 0x20000022a
def ep_32 : Nat := 0x22800000000000000000000000200000028000000020000020800000002000002200000000000000000
theorem epk_32 : ep_32 = edgePack 0xaaaa0000aaaa g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_14, s_14, 4, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_14
theorem sub_32 : ∀ b ∈ bds_32, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_33 : Nat := 0x5555000055550000
def s_33 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_33 : Nat := 0x115000011150000
def ep_33 : Nat := 0x1000000000000000000000000014000000040000010400000004000001100000111000000000000000000000
theorem epk_33 : ep_33 = edgePack 0x5555000055550000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_33 : ∀ b ∈ bds_33, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x333300003333
def s_34 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_34 : Nat := 0x111300001333
def ep_34 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_34 : ep_34 = edgePack 0x333300003333 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_34 : ∀ b ∈ bds_34, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xcccc0000cccc
def s_35 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_35 : Nat := 0x4440000044c
def ep_35 : Nat := 0x800000000000000000000004000000048000004000000040800000000000000000000044400000440
theorem epk_35 : ep_35 = edgePack 0xcccc0000cccc g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_35 : ∀ b ∈ bds_35, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x3333000033330000
def s_36 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_36 : Nat := 0x111000013130000
def ep_36 : Nat := 0x1202000000000000000000000010000000000000010000000202000000000000000000000111000010100000
theorem epk_36 : ep_36 = edgePack 0x3333000033330000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_36 : ∀ b ∈ bds_36, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xf0f00000f0f
def s_37 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_37 : Nat := 0x5070000070f
def ep_37 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_37 : ep_37 = edgePack 0xf0f00000f0f g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_37 : ∀ b ∈ bds_37, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xf0f00000f0f0
def s_38 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_38 : Nat := 0x105000001070
def ep_38 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_38 : ep_38 = edgePack 0xf0f00000f0f0 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 4, g_17)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_38 : ∀ b ∈ bds_38, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xff000000ff
def s_39 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_39 : Nat := 0x570000007f
def ep_39 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000005400000040
theorem epk_39 : ep_39 = edgePack 0xff000000ff g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_39 : ∀ b ∈ bds_39, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := fun _ => []
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 4 f_39) (cur_39 0) s_39 4 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 4 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff000000ff00
def s_40 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_40 : Nat := 0x150000001700
def ep_40 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_40 : ep_40 = edgePack 0xff000000ff00 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 4, g_18)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_18
theorem sub_40 : ∀ b ∈ bds_40, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := fun _ => []
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xff000000ff0000
def s_41 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_41 : Nat := 0x15000000170000
def ep_41 : Nat := 0x2000000000000000000000000000000000000000400000006000000100000001200000015000000140000
theorem epk_41 : ep_41 = edgePack 0xff000000ff0000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 4, g_19)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_41 : ∀ b ∈ bds_41, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := fun _ => []
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 4 f_41) (cur_41 0) s_41 4 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 4 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xff000000ff000000
def s_42 : List Nat := [0x5500000055000000, 0x3300000033000000, 0xf0000000f000000, 0xff000000]
def g_42 : Nat := 0x100000013000000
def ep_42 : Nat := 0x1200000000000000000000000000000000000000010000000200000001000000130000000100000010000000
theorem epk_42 : ep_42 = edgePack 0xff000000ff000000 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_42 : ∀ b ∈ bds_42, 0xff000000ff000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := fun _ => []
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 4 f_42) (cur_42 0) s_42 4 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 4 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0x55555555
def s_43 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_43 : Nat := 0x11151555
def ep_43 : Nat := 0x4400000000000040040000000000004040000000000111010000000000000000000
theorem epk_43 : ep_43 = edgePack 0x55555555 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_43 : ∀ b ∈ bds_43, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := fun _ => []
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 4 f_43) (cur_43 0) s_43 4 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 4 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xaaaaaaaa
def s_44 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_44 : Nat := 0x202022a
def ep_44 : Nat := 0x280000000000000028000000000202020800000000020202200000000000000000
theorem epk_44 : ep_44 = edgePack 0xaaaaaaaa g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_14, s_14, 4, g_14)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_14
theorem sub_44 : ∀ b ∈ bds_44, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := fun _ => []
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 4 f_44) (cur_44 0) s_44 4 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 4 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0x5555555500000000
def s_45 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_45 : Nat := 0x115155500000000
def ep_45 : Nat := 0x1440000000000014004000000000010404000000000001101000000000000000000000000000
theorem epk_45 : ep_45 = edgePack 0x5555555500000000 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_11, s_11, 4, g_11), (m_15, s_15, 4, g_15)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_8
  · exact lb_11
  · exact lb_15
theorem sub_45 : ∀ b ∈ bds_45, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_45_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_45_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_45 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_45_1 (Nat.sub p 32)) (cc_45_0 p) (Nat.blt p 32)
def f_45 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 43 bds_45 (dagTraceF m_45 s_45 6 f_45) (cur_45 0) s_45 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_0 : treeBlockF 0 32 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_1 : treeBlockF 32 43 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) = true := by decide +kernel
theorem nj_45_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_45_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_45_1 h1 h2)
theorem nc_45 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) i = true := nj_45_1
theorem lb_45 : LowerBin m_45 s_45 g_45 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0xcccccccc
def s_46 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_46 : Nat := 0x4044c
def ep_46 : Nat := 0x4480000000000040048000000000004040800000000000000000000000000040440
theorem epk_46 : ep_46 = edgePack 0xcccccccc g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_12, s_12, 4, g_12), (m_16, s_16, 4, g_16)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_9
  · exact lb_12
  · exact lb_16
theorem sub_46 : ∀ b ∈ bds_46, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_46_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_46_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_46 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_46_1 (Nat.sub p 32)) (cc_46_0 p) (Nat.blt p 32)
def f_46 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 43 bds_46 (dagTraceF m_46 s_46 6 f_46) (cur_46 0) s_46 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_0 : treeBlockF 0 32 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 43 (dagTraceF m_46 s_46 6 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_1 : treeBlockF 32 43 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 43 (dagTraceF m_46 s_46 6 f_46) cur_46) = true := by decide +kernel
theorem nj_46_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 43 (dagTraceF m_46 s_46 6 f_46) cur_46) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_46_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_46_1 h1 h2)
theorem nc_46 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 43 (dagTraceF m_46 s_46 6 f_46) cur_46) i = true := nj_46_1
theorem lb_46 : LowerBin m_46 s_46 g_46 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0x3333333300000000
def s_47 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_47 : Nat := 0x111111300000000
def ep_47 : Nat := 0x1002000000000010000200000000010000020000000000000000000000000111111000000000
theorem epk_47 : ep_47 = edgePack 0x3333333300000000 g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_47 : KnownBin bds_47 := by intro b hb; simp [bds_47] at hb
theorem sub_47 : ∀ b ∈ bds_47, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp [bds_47] at hb
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_47] at hb
def cc_47_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_47_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_47_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_47 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_47_2 (Nat.sub p 64)) (cc_47_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_47_0 p) (Nat.blt p 32)
def f_47 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 64 bds_47 (dagTraceF m_47 s_47 5 f_47) (cur_47 0) s_47 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47_0 : treeBlockF 0 32 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 64 (dagTraceF m_47 s_47 5 f_47) cur_47) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47_1 : treeBlockF 32 64 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 64 (dagTraceF m_47 s_47 5 f_47) cur_47) = true := by decide +kernel
theorem nj_47_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 64 (dagTraceF m_47 s_47 5 f_47) cur_47) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_47_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_47_1 h1 h2)
theorem nc_47 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 64 (dagTraceF m_47 s_47 5 f_47) cur_47) i = true := nj_47_1
theorem lb_47 : LowerBin m_47 s_47 g_47 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xcccccccc00000000
def s_48 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_48 : Nat := 0x4044400000000
def ep_48 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_48 : ep_48 = edgePack 0xcccccccc00000000 g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_48 : ∀ b ∈ bds_48, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 4 f_48) (cur_48 0) s_48 4 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 4 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xf0f0f0f
def s_49 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_49 : Nat := 0x307070f
def ep_49 : Nat := 0x4080000000000040008000000000000000000000000030202000000000000040400
theorem epk_49 : ep_49 = edgePack 0xf0f0f0f g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_49 : ∀ b ∈ bds_49, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := fun _ => []
def f_49 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 0 bds_49 (dagTraceF m_49 s_49 4 f_49) (cur_49 0) s_49 4 = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_49 g_49 ep_49 bds_49 0 (dagTraceF m_49 s_49 4 f_49) cur_49 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_49 : LowerBin m_49 s_49 g_49 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xf0f0f0f0
def s_50 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_50 : Nat := 0x10101070
def ep_50 : Nat := 0x600000000000000060000000000000000000000000101010200000000010101040
theorem epk_50 : ep_50 = edgePack 0xf0f0f0f0 g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13), (m_17, s_17, 4, g_17)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_13
  · exact lb_17
theorem sub_50 : ∀ b ∈ bds_50, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := fun _ => []
def f_50 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 0 bds_50 (dagTraceF m_50 s_50 4 f_50) (cur_50 0) s_50 4 = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_50 g_50 ep_50 bds_50 0 (dagTraceF m_50 s_50 4 f_50) cur_50 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_50 : LowerBin m_50 s_50 g_50 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xf0f0f0f00000000
def s_51 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_51 : Nat := 0x105050700000000
def ep_51 : Nat := 0x402000000000004000200000000000000000000000001000002000000000105050400000000
theorem epk_51 : ep_51 = edgePack 0xf0f0f0f00000000 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_51 : KnownBin bds_51 := by intro b hb; simp [bds_51] at hb
theorem sub_51 : ∀ b ∈ bds_51, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_51] at hb
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_51] at hb
def cc_51_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_51_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_51_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_51 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_51_2 (Nat.sub p 64)) (cc_51_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_51_0 p) (Nat.blt p 32)
def f_51 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 64 bds_51 (dagTraceF m_51 s_51 5 f_51) (cur_51 0) s_51 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_0 : treeBlockF 0 32 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 64 (dagTraceF m_51 s_51 5 f_51) cur_51) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_51_1 : treeBlockF 32 64 (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 64 (dagTraceF m_51 s_51 5 f_51) cur_51) = true := by decide +kernel
theorem nj_51_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 64 (dagTraceF m_51 s_51 5 f_51) cur_51) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_51_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_51_1 h1 h2)
theorem nc_51 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_51 g_51 ep_51 bds_51 64 (dagTraceF m_51 s_51 5 f_51) cur_51) i = true := nj_51_1
theorem lb_51 : LowerBin m_51 s_51 g_51 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0xf0f0f0f000000000
def s_52 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_52 : Nat := 0x10105000000000
def ep_52 : Nat := 0x1040000000000010004000000000000000000000000000101000000000000010105000000000
theorem epk_52 : ep_52 = edgePack 0xf0f0f0f000000000 g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_52 : ∀ b ∈ bds_52, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_52 : Nat → List (Nat × Nat) := fun _ => []
def f_52 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 0 bds_52 (dagTraceF m_52 s_52 4 f_52) (cur_52 0) s_52 4 = true := by decide +kernel
theorem nc_52 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_52 g_52 ep_52 bds_52 0 (dagTraceF m_52 s_52 4 f_52) cur_52 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_52 : LowerBin m_52 s_52 g_52 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xff00ff
def s_53 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_53 : Nat := 0x17007f
def ep_53 : Nat := 0x680000000000000000000000000006000800000000001200200000000000140040
theorem epk_53 : ep_53 = edgePack 0xff00ff g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_13, s_13, 4, g_13), (m_19, s_19, 4, g_19)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_13
  · exact lb_19
theorem sub_53 : ∀ b ∈ bds_53, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_53_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_53_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_53 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_53_1 (Nat.sub p 32)) (cc_53_0 p) (Nat.blt p 32)
def f_53 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 43 bds_53 (dagTraceF m_53 s_53 6 f_53) (cur_53 0) s_53 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_0 : treeBlockF 0 32 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 43 (dagTraceF m_53 s_53 6 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_1 : treeBlockF 32 43 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 43 (dagTraceF m_53 s_53 6 f_53) cur_53) = true := by decide +kernel
theorem nj_53_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 43 (dagTraceF m_53 s_53 6 f_53) cur_53) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_53_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_53_1 h1 h2)
theorem nc_53 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 43 (dagTraceF m_53 s_53 6 f_53) cur_53) i = true := nj_53_1
theorem lb_53 : LowerBin m_53 s_53 g_53 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0xff00ff00
def s_54 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_54 : Nat := 0x13001700
def ep_54 : Nat := 0x4000000000000000000000000000200060000000000130012000000000010001400
theorem epk_54 : ep_54 = edgePack 0xff00ff00 g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 4, g_18)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_18
theorem sub_54 : ∀ b ∈ bds_54, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_54 : Nat → List (Nat × Nat) := fun _ => []
def f_54 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 m_54 g_54 ep_54 0 bds_54 (dagTraceF m_54 s_54 4 f_54) (cur_54 0) s_54 4 = true := by decide +kernel
theorem nc_54 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_54 g_54 ep_54 bds_54 0 (dagTraceF m_54 s_54 4 f_54) cur_54 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_54 : LowerBin m_54 s_54 g_54 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def m_55 : Nat := 0xff00ff00000000
def s_55 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_55 : Nat := 0x15005700000000
def ep_55 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400000000
theorem epk_55 : ep_55 = edgePack 0xff00ff00000000 g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_55 : KnownBin bds_55 := by intro b hb; simp [bds_55] at hb
theorem sub_55 : ∀ b ∈ bds_55, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_55] at hb
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_55] at hb
def cc_55_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_55_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_55_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_55 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_55_2 (Nat.sub p 64)) (cc_55_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_55_0 p) (Nat.blt p 32)
def f_55 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 64 bds_55 (dagTraceF m_55 s_55 5 f_55) (cur_55 0) s_55 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_0 : treeBlockF 0 32 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 64 (dagTraceF m_55 s_55 5 f_55) cur_55) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55_1 : treeBlockF 32 64 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 64 (dagTraceF m_55 s_55 5 f_55) cur_55) = true := by decide +kernel
theorem nj_55_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 64 (dagTraceF m_55 s_55 5 f_55) cur_55) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_55_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_55_1 h1 h2)
theorem nc_55 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 64 (dagTraceF m_55 s_55 5 f_55) cur_55) i = true := nj_55_1
theorem lb_55 : LowerBin m_55 s_55 g_55 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0xff00ff0000000000
def s_56 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_56 : Nat := 0x100150000000000
def ep_56 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000100150000000000
theorem epk_56 : ep_56 = edgePack 0xff00ff0000000000 g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_56 : ∀ b ∈ bds_56, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_56 : Nat → List (Nat × Nat) := fun _ => []
def f_56 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 0 bds_56 (dagTraceF m_56 s_56 4 f_56) (cur_56 0) s_56 4 = true := by decide +kernel
theorem nc_56 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_56 g_56 ep_56 bds_56 0 (dagTraceF m_56 s_56 4 f_56) cur_56 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_56 : LowerBin m_56 s_56 g_56 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0xffff
def s_57 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_57 : Nat := 0x177f
def ep_57 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_57 : ep_57 = edgePack 0xffff g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14), (m_16, s_16, 4, g_16), (m_17, s_17, 4, g_17), (m_18, s_18, 4, g_18)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_16
  · exact lb_17
  · exact lb_18
theorem sub_57 : ∀ b ∈ bds_57, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_57_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_57_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_57 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_57_1 (Nat.sub p 32)) (cc_57_0 p) (Nat.blt p 32)
def f_57 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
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

def m_58 : Nat := 0xffff0000
def s_58 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_58 : Nat := 0x13170000
def ep_58 : Nat := 0x40000000000000206000000000000131200000000000010140000
theorem epk_58 : ep_58 = edgePack 0xffff0000 g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 4, g_19)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_58 : ∀ b ∈ bds_58, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_58 : Nat → List (Nat × Nat) := fun _ => []
def f_58 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 m_58 g_58 ep_58 0 bds_58 (dagTraceF m_58 s_58 4 f_58) (cur_58 0) s_58 4 = true := by decide +kernel
theorem nc_58 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_58 g_58 ep_58 bds_58 0 (dagTraceF m_58 s_58 4 f_58) cur_58 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_58 : LowerBin m_58 s_58 g_58 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def m_59 : Nat := 0xffff00000000
def s_59 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_59 : Nat := 0x155700000000
def ep_59 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_59 : ep_59 = edgePack 0xffff00000000 g_59 := by decide +kernel
def bds_59 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_59 : KnownBin bds_59 := by intro b hb; simp [bds_59] at hb
theorem sub_59 : ∀ b ∈ bds_59, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_59] at hb
theorem gl_59 : ∀ b ∈ bds_59, canon b.1 g_59 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_59] at hb
def cc_59_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_59_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_59_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_59 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_59_2 (Nat.sub p 64)) (cc_59_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_59_0 p) (Nat.blt p 32)
def f_59 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_59 : dagCheckRootsV4 m_59 g_59 ep_59 64 bds_59 (dagTraceF m_59 s_59 5 f_59) (cur_59 0) s_59 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_0 : treeBlockF 0 32 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 64 (dagTraceF m_59 s_59 5 f_59) cur_59) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_1 : treeBlockF 32 64 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 64 (dagTraceF m_59 s_59 5 f_59) cur_59) = true := by decide +kernel
theorem nj_59_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 64 (dagTraceF m_59 s_59 5 f_59) cur_59) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_59_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_59_1 h1 h2)
theorem nc_59 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 64 (dagTraceF m_59 s_59 5 f_59) cur_59) i = true := nj_59_1
theorem lb_59 : LowerBin m_59 s_59 g_59 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_59 kn_59 sub_59 gl_59 rc_59 nc_59

def m_60 : Nat := 0xffff000000000000
def s_60 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_60 : Nat := 0x115000000000000
def ep_60 : Nat := 0x14000000000000010400000000000001100000000000000115000000000000
theorem epk_60 : ep_60 = edgePack 0xffff000000000000 g_60 := by decide +kernel
def bds_60 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_60 : KnownBin bds_60 := by
  intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_60 : ∀ b ∈ bds_60, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_60 : ∀ b ∈ bds_60, canon b.1 g_60 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_60 : Nat → List (Nat × Nat) := fun _ => []
def f_60 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_60 : dagCheckRootsV4 m_60 g_60 ep_60 0 bds_60 (dagTraceF m_60 s_60 4 f_60) (cur_60 0) s_60 4 = true := by decide +kernel
theorem nc_60 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_60 g_60 ep_60 bds_60 0 (dagTraceF m_60 s_60 4 f_60) cur_60 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_60 : LowerBin m_60 s_60 g_60 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_60 kn_60 sub_60 gl_60 rc_60 nc_60

def m_61 : Nat := 0x5555555555555555
def s_61 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_61 : Nat := 0x115155511151555
def ep_61 : Nat := 0x1000000000001440000004400014004000040040010404000004040001101000111010000000000000000000
theorem epk_61 : ep_61 = edgePack 0x5555555555555555 g_61 := by decide +kernel
def bds_61 : List (Nat × List Nat × Nat × Nat) := [(m_45, s_45, 7, g_45), (m_26, s_26, 5, g_26), (m_33, s_33, 5, g_33)]
theorem kn_61 : KnownBin bds_61 := by
  intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_45
  · exact lb_26
  · exact lb_33
theorem sub_61 : ∀ b ∈ bds_61, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_61 : ∀ b ∈ bds_61, canon b.1 g_61 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_61 : Nat → List (Nat × Nat) := fun _ => []
def f_61 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_61 : dagCheckRootsV4 m_61 g_61 ep_61 0 bds_61 (dagTraceF m_61 s_61 7 f_61) (cur_61 0) s_61 7 = true := by decide +kernel
theorem nc_61 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_61 g_61 ep_61 bds_61 0 (dagTraceF m_61 s_61 7 f_61) cur_61 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_61 : LowerBin m_61 s_61 g_61 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_61 kn_61 sub_61 gl_61 rc_61 nc_61

def m_62 : Nat := 0xaaaaaaaaaaaaaaaa
def s_62 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_62 : Nat := 0x20202022a
def ep_62 : Nat := 0x202022800000002000000280000000200000028000000020202020800000002020202200000000000000000
theorem epk_62 : ep_62 = edgePack 0xaaaaaaaaaaaaaaaa g_62 := by decide +kernel
def bds_62 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 7, g_25), (m_32, s_32, 7, g_32), (m_20, s_20, 5, g_20)]
theorem kn_62 : KnownBin bds_62 := by
  intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_32
  · exact lb_20
theorem sub_62 : ∀ b ∈ bds_62, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_62 : ∀ b ∈ bds_62, canon b.1 g_62 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_62 : Nat → List (Nat × Nat) := fun _ => []
def f_62 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_62 : dagCheckRootsV4 m_62 g_62 ep_62 0 bds_62 (dagTraceF m_62 s_62 7 f_62) (cur_62 0) s_62 7 = true := by decide +kernel
theorem nc_62 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_62 g_62 ep_62 bds_62 0 (dagTraceF m_62 s_62 7 f_62) cur_62 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_62 : LowerBin m_62 s_62 g_62 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_62 kn_62 sub_62 gl_62 rc_62 nc_62

def m_63 : Nat := 0x3333333333333333
def s_63 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_63 : Nat := 0x111111313131333
def ep_63 : Nat := 0x1202022000001002000000200010000200000020010000020202020000000000000000000111111010101000
theorem epk_63 : ep_63 = edgePack 0x3333333333333333 g_63 := by decide +kernel
def bds_63 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 6, g_24), (m_47, s_47, 6, g_47), (m_27, s_27, 5, g_27), (m_29, s_29, 5, g_29), (m_34, s_34, 5, g_34), (m_36, s_36, 5, g_36), (m_20, s_20, 5, g_20), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_63 : KnownBin bds_63 := by
  intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_47
  · exact lb_27
  · exact lb_29
  · exact lb_34
  · exact lb_36
  · exact lb_20
  · exact lb_2
  · exact lb_0
  · exact lb_5
theorem sub_63 : ∀ b ∈ bds_63, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_63 : ∀ b ∈ bds_63, canon b.1 g_63 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_63_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x89810635ea8bd407a02eb25d6036d0671ace0184630806082c0057e0ac4e42d885010809f083d046b3cbc697802e045c00b6096c023a81ab402c8001 0x1ad484469408a5e02d290169283e48c04a3d01cad022558072941e14601c9e822158118be08c57045ad01ad485069408a5a1392502257c112b608957044a982652c4628e0493d02c98874484110ac0485402d340129900f4881b16c02cb40485900b2c0111440d0360131780b8ba1835d025aa812978074b204a5201d28826940092bc0595d034a70165080b274101360240b01f168098ac07b56025a700e924074820595a03cab0125380b29a0392e01c910120580b8bc05c5d0a9ae848d54074b203a51024ae8165240b2820593a03c9b012058090b805b5004ca801b178268b41245603629044d580b69c03a4901d208268e40b2b41015602c9c8264b80b24407c5f0ca2b81ed7c136b609b5703da9826d2c1368e04a5f02d2d816968094ae1725602d2981692c0b49404a470b1230128fc1347c05a3b0251b8168cc0b4640595f034af01656c0b2b4059570a0ab01654c0b2a40594b02ca501651c1e28c0593f01c9f0164ec0b26e0593301c990120980902c070200252e0349401449003a30024ae0165400c2600c05c0291800e5300f8bc0a34503d2d0129580948a04a3e0211901a5780f2b407956034a90125140727c0393203c2b01e968094ac03a3e01d190165680f2ac0494501c9f00e4c80925c0592d03c2b0120b80a4700704c029a201ed78076a403b4a031a30129780d4a40424a0252300e8f40946a0395a03cab00e5280628c0393e01c9e8124b80725a078560241701f17c0f8ae07b5f03dad81ed5c0f6a609b4b059a381297c094bc04a5b03d2d01295c094ac04a530352901292c1249404a47025230128fc0747c04a3b0251b8128cc074640495f024ad81e568092ae04956024a981252c1029404947024a30124fc0927c0493b0249b8124cc04264078560241701207ab269f4c347a3927d1892e7e48f322439511dca08de4629f2214b8d8a3c3850e0c277041377f897be84adf224ee21236f027ae411c6e06e2902f0e01383807c0202e0001f 15 32767 6 63 11 2047 21 2097151
def cc_63_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb72adc0b702dc0b606c84a82a12484021007c21f00712da48690174c5d017405c056c14b4092717343c80f003810c0810802080800200002 0x3b5805a5804a54442344215c039584115403950401443f01406a3c06a4e06a3e0482d0482506b5e06b4e3d34906b423c3413b25e3a246392440483d04835b645f06c5eb445bb245aab4579c4569445306c52903568b25f8a25b852577e2537b24f7424b03a49712476e24303a416915f6815b631575c1535914f0494d5214b059494f147049454c143059414912f4612b451273e1233805603b6808b443626c03a682d26403a602c2443506c03c5d3335d03a5d06a4e03a4203a3a2b23605951099500392d0492508c5a08b5603a5a08a5603a4d05941059290392103c5e03c5d3035d2d35503a4903a4103a3a08a360495d05959049550595103b500995006c5e2e45a2d45606c522c35603b4e03a5a2b25603a390494d05949049450594109939099290392108c5f3445703b5b03b5a3235603b5303b4b03b4a3134603a5f06a5e03a5b03a5a03a572f25603a5303a5203a4b03a4a03a472a2460895f0995b09957089530994b099470393f0993903933039310392f0392d0392b059290392704925039230392108c5e08b5a06a5e08a5a08a5606a5225145221310492d0592904925059210885608b5a03a5a08a5603a3d059310592903921088562113003a482001004b58263502534803a500493c059301f1202405c2124404a34212382004c 14 16383 6 63 11 2047 20 1048575
def cc_63_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a50c9cd3726e0c9579ae15c0b45592a146e8c1181e53c0744d19a032249c9011118a1981982100400000000 0x125302ca00494c0b280129702d286215c0b2b1845502ca860144be279784d2e80a099480928816d72d91c5a234b02b0125504d1c4e134aa248164c04c945514c0b28016502c12e05a50092a95c512b09e54134a60281717289ae0494c9a2814017270a605a589a4a8125701d2003b50964b80e962512a03a500b2b0125501ca003b58094b81694240ae47154136b026d401d280495c0b2a1104804d244314c07280264a01d1c43124 11 2047 4 15 11 2047 19 524287
def cc_63_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2771dc334c0ef1bc2e1b0ab195a509421484201789e0709c070148398e0344d02c8380c02100800 0x3b508425c03a588325403a508224481128801247f02409a4803b5c7a2587d1387c13470234099387712403a30099287724c03a4003a407a35c03b507924478128761247502403c5c7335c6f2407205c7024c03b586f35403a500495c04c5c6d4586c45404c506b3540494c059406a05405a5804a540795c0595807954059500493405948049446746c04c6804c64664606526c642600594804944059400493c05930 10 1023 4 15 11 2047 20 1048575
def cc_63_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8aa8d40a4348290520a4148204c00801001652c0504a01401e528a500a01402422144006108210010801 0x9f1509e050aa45e9945da935ea825e03a59a625203a5103a50a315e0495d0495c0595904955a015205951059509d05e9b35c06d6c9a564924649935c982389723496138951343c06406b5e06b4e9334906b42923410493d049359105e3a046390440495c059508f4588e4548d35403a408c05403b5808a5c03a5808a5403a5003a488946c8846003a488716c8616003a4003a3003a4003a40 11 2047 5 31 11 2047 20 1048575
def cc_63_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe006e0b587a03b66b0ad800c00562aa0528a8833441a00d006803401a00d004492200f0860630010208004001430a0050000a000 0xbe35c03a5007924088240781403a50059500385003b6004a6c05a6007a34bf16c03968bd164039600695cbc1540883407824bb014dd35fdc35dd83579c35506b4fd634dd3347d034508a5fce25b03a5908a57cd25303a5106a4f08a4b08a4706a43c823b08a370795f0495dc615b059590795704955c5153059510694f0794b0794706943c013b079370792f0892b07927ba1230685e0684e380360882607816b546806c60b3454b8354b70549b354b556caa5649346406b5c3d06403a500495c05950b3356aa35503a3903a310493d05939049350593106c6caa4589a450b136cb026caf260ae16cad160ac06ca7250a215003c5ca515ca1150a735ca415c099509f05c05c5ca515ca4150a235ca125c09a500495c9e05c 13 8191 6 63 11 2047 20 1048575
def cc_63_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xab451123951c08c0c505f0ef806e3b701b80c85620b0053929c04621f10f807c03e01e04b105802228c145822c01408904012000 0x6b5f06b5d06b57e035506b4f06b4d06b47df34506a5f06a5b06a5706a5306a4f06a4b03a4906a4706a4303a4108a3b08a370695f0695b06957069530694f0494d0694b05949069470494506943059410793b079370792f0792b07927079230685606846a9364d23540684c3b034d5356a934603a4903a41cc2390494d059490494505941c4139a735ca235cdb46ca935c08a6cda2600796cd9160d406cd745e06c5d06b460685e0684e0882607816d535c06b4cd406c0684c3a0340683c06a4c06b5ed234e08a3507935d105e0684e39034088260781608b6c03b60cf2540882403b6808b64088340682403950cc46c03b68cb26c03a68ca26403a6008834c902407a6c05a6004964c71540781405a6807a640496c07824068140494404b5c05850c446c05a6804a64c316c05968c21640596007824c1014 13 8191 6 63 11 2047 20 1048575
def cc_63_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f81133226041cc77b0d85db0032cd6484bc35760a9d44a269401221a44035cc6b00d601a4233066600ac815802b005600ac0119009681200163800b 0x6c5e08c5a08c5606c5208b560595a089560394905939fe04d470450982d09b4a05a5a08a560695e0895a0895606952fc14a471460392e088560582e07c5f08c5707b5209b4a04a5f05a5b05a5a04a5708a5605a5305a4b04a4704a3d0695e08956fd1460392e0785f08857460470983d0582f04827fb01507c5f07c5707b5a06b5209b4a07a5a0495f0495b0795a0495704956049530494b049470393d04921f21200785f07857450470983d0481f0481703b6008b4404a6c05a6007a4407a34f816c03968eb164039600695cf0154ea14404a440702406c5208b5608a5e05a5204a4d0395a089560394df604d0582d060250381de70152002404c5e06c5207b5604b4e07a5e03a5203a4a04a460395a079560494e0394d0392e0392df404d048450382d1f0250381de601507b4f07b4706a4209a3a0394f0394b0394a0394707946039430393b039370392d0784f07847440370982d0381f0381708a34079340792403c5e03c5df135deb35507b4df034506a5e03a5903a5203a5103a5006a4e03a4903a4203a4103a3a08a360695e0495d04955059520694e0594905942059410593a079360392d0492507924ef05dbd0550784dbc0450382d088250581d0781503a50ec05c03b5003a500595006c5eed45aeb45606c52ea35603b4e03a4903a3905939e904d41045400350382d1e0250581d0301503b4ae734605a4ae62460695ee515abd15606952e414a411460393ebb0563f0460383e0582e0381e07c5ff745707b5e03b5b03b5303b5203b4b03b4af534604a5f08a5e05a5b04a5705a5305a5205a4b05a4a04a47f324603a3f03a3d04a35f22340395f0695e0395b0395a03957ee15603953039520394b0394a03947e81460393f0393e0393d0785fba0573e0470383f0383d1d0350582f0582d04827020250381f0381d03817e3015e145e06c5d06b5e06b4e08a35079350684606b5e06b4e03a5903a5108a350495d0595904955059510793506846 15 32767 6 63 11 2047 20 1048575
def cc_63_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcc3f903dc5ed3ada01a24b4406802bf456566ac7d580a225440284148227278e401a8835006418c7058e02e4e46d87e3ca369440202240005e8802f 0xd69e07b4701d2780e92c0748e03a4301d1d80e8dc0929e0494e024a581251c09286069420249d8264e80926e0493601c9780e4ac072540392701c9300e48c0d09e078473201b80e0bc0704e0481f04c0e81205c0902a05c5d339aec74d54074b203a51024aec344e80926c0485603c23012058098be04c5e02e2e812d7e406ba04b57025aa81ad3c0f68e04a5f0252f47c970094b603a590252b81294c094a403a518f12801a93c0f49607a47035218268ec1146e0495f024af0125740929e0494e024a58125240928606942024a08124ee18274049370249b0124bc092560892a02493812498092460485f8e02e81215c090aa0684f03c2398c0dc1305e088270240f85c0740902e048150262f01ad780d6ac05b4e01d2480e9041147208a3502cad01a5580b292059390249a81e4b80b2451a04d308229800d40929805940025a781ad1c0d68606a4f0352581a91c0d48608a3f0451d8228dc114660494f02ca58165280928e0694602ca18164ec0926e059330249781e4b80b2560492702c918164880d09e068478c01fc5c0dc1105e0882702c0f81205c0d69e06b4701d2780e92c0748e03a4301d1d80e8dc0929e0594b024a381650c0b2760493701c9780e4ac0724e039230342781a11cbe06e0382f01c1381607c0902e06b4f035a381253c0b2960594a024a381a5180b2860593b0249b81a13c0d08e5e03702c0f81205c0b4b406a5603d1f0168c8092bd1314a308a300e4f8072640592e0342f01a158ba08c0883e0441b0160b80904c0581e024a60165000d69e06b470352781a92c0d48e06a430451d8228dc0929e0594b02ca501251c0d28c0594302c9d8124dc0925e0792e02c9581249c0b246059220242781a11c0d0871103b8801b8220bc11056088270441181607c0902e058130362f81b15c0d6be06b5b035ab81ad4c1169608b470252f8129740b4b605a5a0252b81a958094aa05a4b025238128fc0f47c05a3b0251b8168cc0b4640495f024af0125740b29a0594b02ca501651e3228c059458b0a20164fc0727c0593d8a89e0164ec0b26e059358a09a0164cc072640592f02c970164b40d0be068572e0238220fc1106e0582f0241381607c0b03a0581a02c0b81605a2402b0f0140262f017174094bc03a590252900e944134a00495e02cae81a5380b284049358682e8121540b03b0901502e2f017174074b203a51024ae8165240b282049358582eb081540b03a0781504d2801696a124ac09a3e02d1901a57a102b4c2156034a900e4f807264c105604c1f0160b80b03c07b5f04dad826d5c0f6a604a5f02d2d816968094af0c25602d298129140947e09a3e02d1d8128dc0b46605a3202caf81a5780b2b60595a02cabc285580b2a605952024a28164fc0727c0593b02c9b8164cc072640785f6002b8260fc1306e0582f02c1681209c1004a0581f02c0e81605e0e02a06c5e03e2d01f1580d8a407b5601d2480e9040f2b404956024973d04880f0bc0484612013012058098be04c5e0262d81f168098ae04c560262981b1480f6ac04b4e03d2f81e96c0f4ae07a530252781292c0749204a470252180e904092be0495b03cad01255c092ac049530249c8124bc0925c0492b0249381248de62440785f03c2b81213e0a09a04847024228260bc4604e0481f0b00e81205c0902a06c5e03e2d01f1580d8a407b5601da700e9680f4ac03a4901d1c8124d40925203921818269281141303a0481501dad01ed580d4bc07a5a03d2b01a94a024944a24601d1f0265280928c0493901c9881e1580707c0382e0240b01f17c0f8ae03b5b01dad01ed58076a603b4b01d2f81a978074b603a5a01d2b81e958074a603a5201d2580e9280748f0224601d1f80e8f80747a0495f024af01256c092ae0495303ca901252c1329404947024a30124e4072660393103c2f81e15c9208e0383f01c1780e0b40704f000250240f8260740902e04815 15 32767 6 63 11 2047 21 2097151
def cc_63_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe101b04b6006bc1ca37824ad8b5b00ad255a02b20cf9b85e70b02005c0007a18f305e6038d05e4eaf353c8a780479e8f0100793b20c6c18001a5800d 0xd6bc06b5601da700e9680d4ac03a4901d1c8125340b2920494502ca081e4e40f26a0792901c90cf81350608a8203501d2001ad1c0d68603a4b01d2501a9180748603a3b01d1981a53c0d29606947034a181e4fc0f2760793703c9980e4bc0f2520392301c9081a13c0d08f3c03f9d81b80e0bc0f03e07817035a781ad1c0749603a4301d1d81653c0b2960594702c9d8164dc0725e039230342781a11d0206e0382f02c0f81605c0d69e06b4701d2580e9280d48c03a4301d1d81252c0928e049430249d8124dc0725e0492901c9180e4840d09e068474001b80e0bc0903e0481701dad01ad5a6e4948324601d1f01e4e4072620492d02c948124940b2420685e0342b1fc1180707c0382e03c0f01e0580748006b4f035a380e92c0749406a4601d2180e8ec0d28e069439a89dcd04dc0725e039230342781a12c0d08e0684303c1d81e0dc0705e0782901c1180e0840f03e0781b03c0b81e04c0d8be06c5701dad80ed680d6ac03b4b01d2680e92c0749403a479e92300e9167448803a3f01d1f00e8f40d2be0695b034ab81a54c0f2960794701c9f81e4e4072660393101c9780e4b4072560392a02c94ce44a00724e0392602492ce049007246039210342f81a15cfc08e0383f01c1780e0b4070540382701c134d8096660480781f03c0b80f174074ba06a4e01d21016544132a00392d02492cc41740705b2d02501e2f00f1740749203a41024ae816564092aa059519782eb281540705a0882504ca800ed6a5a6ac06a5e9612d3289580d4a40993901c988124b40b2520492502c90b241580707c0382e04c0f00ed6c076b53035601da980e97c0d4bc03a5b01d2d00e95e5c4ac03a5301d2902257c132b609957044a980e4fc132720393301c9880e4bc0725a0392b02c9480e49c0924a0392301c9082217d900ae0383f01c1e89c0d40705e0382d01c13cac0941303e098170362f023168118ac06c52045ab0229680929a05949024a2816505ec2420885e0600b0231680d8a408b560452d02257c112b608957044a98125340b282f51210442f82215e5209a3102d04c0f82c05c0b8b204b5e035a700e964074a208a35024aa81a5280928c049350249702248a4e0ba6c0553581a81717a4a69a6c34501d2480e9040d2b404956024a28124b8112440685e024271a80d81104c048160262f817178098ba06b5f035ab812d3c0969a04b47931a281a97c0d4b606a570352981293c0949603a490252381290c0748208a3b0451b81256c0d2b404959024ab812558092a604951024a38125180928a0493b0249b8124bc0925c0492b0249381248c112440685f0342b81213c0909a04847920229a40dc1105e088270240f81205c0d8be07c57035af81ed6c0f6ae06b5304da5822d1c094be06a5e0252e81295c094aa05a5302d2901692c0b49404a4703d230128fc0b47605a3a0251b81e8d80b46604957024ab0125540b2960594a02ca381e5180b27e0393e02c9d8164dc0b2660393202c978164b80b25a0685f03c2b9a011c1307e0883702c178160b40904e0782502c0f8160740b02e0781502e2d01ed580968c03a4901d208125340926a6704d908228600740902a06a4f03d2381253c0929604947024a18124ac0924e0684f03c2399409c0903e04817 15 32767 6 63 11 2047 21 2097151
def cc_63_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e96f5a1ea03c447688ed01d02b8c56f88d529aa035016982cc1d435a8404a9895011261d54245a48007e48c8d10a221003048018 0x35ab00e924074820494d02ca48125140b2820685e034270220980f02c06b56035a301a97c0d4b606a570352981a93c0d49603a490352381a90c074820695f034ad81a55c0d2a60694f024a681a52c0b29206947024a281a50c0b2820792f03c9581e49c0f2460685f0342e81a15dac0aa0684f0342681a11eb408a0882f0441381e07c0f02e08b6c01db05609501148803b68045b2022d100d48807a6c02d30012592aa2a80794402d3401e9900f4880496c034a201ad713a0c8d10444881a00e964074a20495d02cac8125540b2a29d0566a0230d40b83403c9f05c4f02e5411b1aa6d808a6ca793001e5b29c2c09d05c035af01ad38114bf5725b01d2c82295eac4a603a510352782292c1148e06a430451a81e57c092bb5415b02cac81e55c092ab5315302ca881a53c0f29607947034a181e4d40f25e0892b03c93bdc48ea40bf5105da682ba701540d09ee004d69823b401152006a3402f0441386407c0f02e03c59035a701a928092ba05959024aa8165440f26a07921a582ea381551a06a03c5ea49a6a38d140d4b40494d02ca48125140b282079210342f2300d80f02c03c5e035af81ad5e9468a06a5a034af81a56c0d2ae0695302ca48125140f2760793703c9081a17c0d0af480454581b81e07c0f02e06c5f0462b81ad78076a603b5201da580ed281168c03a4b01d2500e91c1148c03a3f01d1f00e8f40d2be0795b03cab81a54c132960794701c9f80e4f40f26a0393301c9780e4b4072560592901c9381249407246039210342f82215d1408e0383f01c1e8220d40705e0382d01c138220941303e0781701e2d022d580929a05949024a28165051209b450451981680ed3c0969604b47025a181293c0948e06a3f03d1b81213c0908e0683f03c1ba1c09c0d69e08b47035210268e80b29e0394b02ca381650c0b2760593702c9681a13c1108e8603704c1681607c0b02e03c5d449aed04d56624740495d02cac8125540b2a20884601e2ed10d740d69e08b47035214c08e8092bb4315c02ca8d085400d29e0794b03ca381a50c132760793703c96d001740d09e088474281b8c80b41303e07817 15 32767 6 63 11 2047 21 2097151
def cur_63 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_63_10 (Nat.sub p 320)) (cc_63_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_63_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_63_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_63_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_63_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_63_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_63_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_63_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_63_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_63_0 p) (Nat.blt p 32)
def f_63 : Nat → Nat × Nat := unpackForestF 0xad04500b4fac254a6a5ba6a53aa954a695ba6953a685fa685da746ca7260a7160a685700b47a585da4345a4b4da404500a4f00a4ba2845a035da015ca0150a0b55a005d00a479f04d99a469d83f9d83799a4499928999249ba4a998259a13b9a1379982400a439885d95b569785d95a56963569625a9582500a3b9484d00a379385d9234592b4d920450094f0094b908458e35d8e25c8e2508eb558e05d009478d04d879468b83f8b837879448793c879348994a878158803b8803787814009438685d83a568585d83956842568415a838150093b8284d009378184d8024680a4a800250092f7f04d7d9467e14a7d8150092b009277c16c71c577b04d71b467a04d71a4671a3477b5d77b457785d7195674c5a7605c74c5674b567484d7194672346722467215a7214a718150092370c5e6fb556fb450084f5d35f5d35d6cc6c6ca606c9605d3576bc5e5d34d6a35c6a06c5d34768b4e6885e5d34567a545d25b5d25364c6c64a6c64a64648245d23b639545d15b5d15360c6c6096c60964608145d13b5d96c5f35c5d9645d9545d8145d123008475bb545b8541c45f5ad6c1c45b59b561c45a5636c5626c562605616c561605606c1c4574ec5e4eb5e4ea5e53b5c4ea525215c521504e95e50b5c50a5c4e9524f1504f0504e85e1c4564db5c4ad644ab5c4aa384aa344a9384a9341c45348b4948b414885e1c356464584645446354460541c25f1c25b4346c434604316c431601c2573fa5c3fa543fa443f9283f9243f8241c2533e1383e1341c24f3ab5c3aa443a9283ba4c3a9243a8241c24b3935c3905c1c2473824c37b541c243354583545435354350541c15f1c15b3246c324603226c322601c1572e95c2e9542e9442e93c2e9342e8141c1532d2382d2341c14f29a5c299442993c2a94c29934298141c14b2835c2805c1c1472714c26a541c1432525c252541c12f2395c239541c12b1c1271fa34219241f95c1f9541f9441f8141c1231cb491cb411ca5e1ca461ca441c056008371aa6c1a86c1545719b5d15356153461835d1525615c5a15c5615b5615a56152460082f0eb4a0ea4a12350123481205c0e9470f34a102381004c0f2460f1460e921008270d16c0d06c07c570c35d07a5607a460ab5d079560845a084560835608156079460081f062500605c01347053450124a0114a0384c01b4602b4401a4a0194601132008170001f 9 11
set_option maxHeartbeats 0 in
theorem rc_63 : dagCheckRootsV4 m_63 g_63 ep_63 347 bds_63 (dagTraceF m_63 s_63 8 f_63) (cur_63 0) s_63 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_0 : treeBlockF 0 32 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_1 : treeBlockF 32 64 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_2 : treeBlockF 64 96 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_3 : treeBlockF 96 128 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_4 : treeBlockF 128 160 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_5 : treeBlockF 160 192 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_6 : treeBlockF 192 224 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_7 : treeBlockF 224 256 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_8 : treeBlockF 256 288 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_9 : treeBlockF 288 320 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_10 : treeBlockF 320 347 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
theorem nj_63_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_63_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_63_1 h1 h2)
theorem nj_63_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_1 (fun _ h1 h2 => treeBlockF_at nb_63_2 h1 h2)
theorem nj_63_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_2 (fun _ h1 h2 => treeBlockF_at nb_63_3 h1 h2)
theorem nj_63_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_3 (fun _ h1 h2 => treeBlockF_at nb_63_4 h1 h2)
theorem nj_63_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_4 (fun _ h1 h2 => treeBlockF_at nb_63_5 h1 h2)
theorem nj_63_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_5 (fun _ h1 h2 => treeBlockF_at nb_63_6 h1 h2)
theorem nj_63_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_6 (fun _ h1 h2 => treeBlockF_at nb_63_7 h1 h2)
theorem nj_63_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_7 (fun _ h1 h2 => treeBlockF_at nb_63_8 h1 h2)
theorem nj_63_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_8 (fun _ h1 h2 => treeBlockF_at nb_63_9 h1 h2)
theorem nj_63_10 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := block_join nj_63_9 (fun _ h1 h2 => treeBlockF_at nb_63_10 h1 h2)
theorem nc_63 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 347 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := nj_63_10
theorem lb_63 : LowerBin m_63 s_63 g_63 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_63 kn_63 sub_63 gl_63 rc_63 nc_63

def m_64 : Nat := 0xcccccccccccccccc
def s_64 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_64 : Nat := 0x404440004044c
def ep_64 : Nat := 0x800000440000004480004004000040048000404000004040800000000000000000004044400040440
theorem epk_64 : ep_64 = edgePack 0xcccccccccccccccc g_64 := by decide +kernel
def bds_64 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 7, g_46), (m_28, s_28, 5, g_28), (m_35, s_35, 5, g_35)]
theorem kn_64 : KnownBin bds_64 := by
  intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_46
  · exact lb_28
  · exact lb_35
theorem sub_64 : ∀ b ∈ bds_64, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_64 : ∀ b ∈ bds_64, canon b.1 g_64 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_64 : Nat → List (Nat × Nat) := fun _ => []
def f_64 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_64 : dagCheckRootsV4 m_64 g_64 ep_64 0 bds_64 (dagTraceF m_64 s_64 7 f_64) (cur_64 0) s_64 7 = true := by decide +kernel
theorem nc_64 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_64 g_64 ep_64 bds_64 0 (dagTraceF m_64 s_64 7 f_64) cur_64 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_64 : LowerBin m_64 s_64 g_64 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_64 kn_64 sub_64 gl_64 rc_64 nc_64

def m_65 : Nat := 0xf0f0f0f0f0f0f0f
def s_65 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_65 : Nat := 0x10505070307070f
def ep_65 : Nat := 0x202020800000402000004080004000200040008000000000000000001000002030202000105050400040400
theorem epk_65 : ep_65 = edgePack 0xf0f0f0f0f0f0f0f g_65 := by decide +kernel
def bds_65 : List (Nat × List Nat × Nat × Nat) := [(m_51, s_51, 6, g_51), (m_23, s_23, 5, g_23), (m_30, s_30, 5, g_30), (m_37, s_37, 5, g_37), (m_21, s_21, 5, g_21), (m_1, s_1, 4, g_1), (m_49, s_49, 5, g_49), (m_3, s_3, 4, g_3), (m_9, s_9, 4, g_9)]
theorem kn_65 : KnownBin bds_65 := by
  intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_51
  · exact lb_23
  · exact lb_30
  · exact lb_37
  · exact lb_21
  · exact lb_1
  · exact lb_49
  · exact lb_3
  · exact lb_9
theorem sub_65 : ∀ b ∈ bds_65, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_65 : ∀ b ∈ bds_65, canon b.1 g_65 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_65_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x96832d02580cb0095832b02560465276d8e1319c9b2456402c801862b0035e86bc055882ac15580aa055402a805500a9052e919722a2223c40310001 0x124901d25001a05008b4a022d181e25a07095808a4e0229081b23e0688c80495e064568181560125480894a0225180692e01a4b40685601a13805c5f02316c08c5701714c05b5b016d4c08b4b022d2808b46022d0c05a5f01297806a5b01a96806a5709495805a5301294806a4f01a92c06a4a01a91c08a4601a90c0595f09056c2115701654c0894f02252c0894702250c2013f07c4cc0692f00e4b40692b05c4a40692700e4940692301a4840685601a13808b4a01697805a5202292808a460125780595a016558049520225280894601615805c5f01716c05c5701714c05b5a012d4808b4a0229280595f01656c0595701654c0894f02252c0894702250c0393d0544c40585602c5300813c0164e00593401a4c00a23c00e9b0122600445b0069600244f00624c01a4b00681400ed100524c01a0500392401b17806c5d022d7408b550209640d25100e5740794901e5040893a01e4d80385601a1180684401a0f8038160128d00a15001a0500b35a024d5808b4e022d0804a5e0209680725601294808a4a02291806a3e01a8f40894a022518061390144c40685601a13807c5f02316c08c5701f14c07b5f04cd6c1035701ed4c08b4f022d2c08b47022d0c03a5f01e96c03a5701e94c03a4f02292c08a4a00e91c08a4602290c03a3f03c8ec03a370388cc0695f0125780695b01a56806957030558069530125480694f01a52c0694a01a51c0894601a50c0693f0104f80693b01a4dc0693301a4c80685601a1380382600e05807b5e01ed4808b4a022d1808a4a00e91803a3d00e8d40495e01e568079560125480894a0225180393e00e4f40685601f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4300e97c03a5e00e96c07a5a00e95c03a5600e94c04a5200e93c03a4b02292803a4700e91803a4300e8fc03a3e00e8ec03a3700e8cc0223200e57c0395b00e55c0395300e53c0394b0225280394700e5180394300e4fc0393b00e4dc0393301a1580382e00e07a5034f928d2e413478ecd0e3824f8dc92e2424786890e1623f7e48edf62377c08cded14f79852dc61476f050db813f6304ed831375cc4cd6912f5784ad5c1273a848ce904f35c128cb0472901186a03f09c0dc1602f05009c0301f00405c0001f 15 32767 6 63 11 2047 22 4194303
def cc_65_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020428005c4f7005c006b15a816a01984660194164057865c097005b056815a01641560d5804f1c9a926005cf11183c20f002070410004 0xf894034a806928864bd00948452508a466e474c88d824af3f15a7a2ac12549e09f2a1320d25c1a4b4342b06a34746a0e49701d2c06a54074a01a4901d2e372506c2b81a55168902d1200d6b0d0d4199280395c642a0c048178a62d1405e248b051160922d234092b8ac551811a2e15c0d2b01a55150a8291440d0281b17c262f06c5bca8b41b15c362b06c53098a422d7c45abe325fc44b77895ec92986a4f0d4961a924352386a43a0482228ec451bce15f9a2b72455e20a98694f0729a1a52c34a4869470728a1a50dd8a08893b1126ee04bda895b1127502461a158362f05c5d116ba22d542d2485a4111474168d81cae99159072aa985442c23068440d07c788e01d1a0693c322701e4d034981d138072688cd81113603a68074c81a980e094039240d4786c4e01c9a06824344700e8d01c9e06814 14 16383 6 63 11 2047 19 524287
def cc_65_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e48e08c18c08a17897617607607037007006a36814714603873043003003002462402022001c208a061060060003000 0x1b1b30a306016cbe2c15c8c2b12055350ba4b812960352a04a50b84896c4a2d092068240d0895cd10351a561340d4a00e57298a80693cb06bd54d4845a508b46094bd5096a912b04a520d47c1a8f5d09eb31350725b444a41c92aa1210d0ac0f1727a2c06c54078a00e53218a0068540f2b81a56034aa3f1500d8d80f1a01e324c460964d9289801c9e4213007299045001d2e40250902b81256034aa049508e289184f2289a068140d08908912091a06924 12 4095 5 31 11 2047 19 524287
def cc_65_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a084b8408407a57a07a07437216c36a16a06a06816806806615682f42e02a22a028110c100084004000000000 0x8125a7f2567923e712320495e7e15a7d156049527c13e6d1320685603a487a24479148039440682477348761440681470130743486f1200683c03a34702380684c723487124803a446f2346e1546d1486c1440681c04b5ea13569f25f9e25b9a257952538e2398c15f8b15b87157821537b139039357812f7512b731276b123068560682e0681e69128039246713c08c5d08c5506b5606b5568239542310393d66139039353f13106856068546445806c54582400685405a5c06a5805a5454250 12 4095 5 31 11 2047 20 1048575
def cc_65_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9320c8311b16c0b02c0b02669826094650942506358054d0540100388771c0701c0700581004001 0x251a448a4805c880d0b24d1c4eb6c92471385b26cb00346c994a80992261224b928962480d0924ca84a35a926ac0997a452d4825604ca4ee4e5c89881d2d8f25207495b4908345603eb91ad501a2a40a4803c88fc5201ea20341c80270074d229b601f64894d910981fc9c01d34068d90c55012a44294484279064d01a0a40250 10 1023 4 15 10 1023 19 524287
def cc_65_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d6274085621407f19ec47909dc27605d417501cc2700dc006f05b816e01b805d457405b096c05b016c05614d610f983810d0408b0200002 0x375908ea20fd3423a281d5d06ab40d5580eaa83d4a07a8c0f4f8229903d2eb7244071780e2e81c4e04884110e8221b5f82eb30440d0781a0e8475e08ea40fd3423a28355a06aac0f5281ea301d3d03a6a0f4bad8910445e068b40d15822290244e078940f118122101c360386b7a0baa81102e3407a680b492ec2e54054a7068074901a2a580440384807492bc2203454ae0895a11013a00244cb40680b490122e01c2c0382807052c526d424504a9c0f508169f58132af2540b498122702c420787d5c0cab41503c260383a07054160a0244cab0880dd62a5a80274ca86894e91017a6dd34505cbd72948132702642b84740b8d81eaf5b95204a9c0950ad89d03d3603a5a0749416925a85e068b40d15acc290244e0589a09130162502c46b208b5811012215503aa606c070b80e168464f06c960d91c23218263fca47a118ef251be223504c660b53c1aa582d47c2286094fc169d82d3704a660b4bf009582d2708a460f13c1a2583447be086090fc1e1d83c37048660f0bef01583c27088460f07c160d82c17a50260991012a248a59a34a207575f8ac81d55a22a20d1581a23034440685c0d07a81aa03454 14 16383 6 63 10 1023 19 524287
def cc_65_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa835502aa05540aa03405235340598080ef49de037526d06d905b00b6006b04d50592624f639c0586cae095032982500c5728ac00b2a160000b0000 0x3a34db04c04b5e04b52de34a05b4604a5e04a52dd24a07a4603a3d03a3505a340495e0595a0595604952dc14ada1460393e0393d0585606a4f06a4b06a4706a4304a3f04a3d04a3b04a3708a3504a330594f0594b05947059430493f0493b04937049330592f0592b05927059230684f0684b06847068430483f0483b04837048330782f0782b07827078230581f0581b058170581304b4fe834be734704b4304a4f05a4b05a4704a4305a3fe523b05a37e32330494f0794b07947049430793fe113b07937df1330792f0592b05927d9123d804605b5a05b5605b4e08b4208a4a08a4605a3e06a3d05939d21310392dd612903925ce121058560684e058260482407a5a07a5607a4e08a4207a3ed12320395e0894a08946d413ece1320692e0692d068560684e03826068160481403a3403934068140681404844cf1440481405924d236003a6cd126005a34d016c0696806964ce1600495ccd1540681c0681406b5f08b5d06b5b06b5706b5506b5304b4f08b4d08b4b08b4708b4504b4305a5f06a5b06a5905a5706a53d525104a4f05a4b05a4704a4305a3f08a3b05a3708a330695f0395d0695b06959069570395506953d31510494f0794b07947049430793f0893b07937089330792f0592b05927cc1230485e0484e0683e068360682e058260681e0681604b4f08b4e04b4d08a4f06a4704a3704a3608a350594f0594b05947059430493f0493b04937049330592b059270784f0684b06847078430483f0483b04837048330782b078270581f0581b058170581306c5504a5e04a5d08a4e08a4204a3e04a3d04a3c04a3205959059510493d0593905935049310592d059250385d0785903855078510483d0783907835048310782d078250593405a5405a34049340783407954079340483406b4708b4304a4f04a4e04a4d08a3f08a3e06a3708a320594fc814b05947c71430593f0693b05937089330592d0892b05927059250784fc604b07847c50430783f0683b06837088330782d0882b07827078250781f0581b05817ba01306b5908b5105b4d08b4506a5a05a5605a4a05a4605a3e08a32049420893a089360592e0692d05829b90210381dc301903815b301108b5e08b5205b4d08b4506a5a05a5605a4a05a460895e0695a06956089520494e0594a059460494205829b80210381dc101903815aa011 15 32767 6 63 11 2047 20 1048575
def cc_65_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b180c213041c103001be0af80be02f80bd06f40bc06e82b222c80b106b44ad02ac271e90313820a1028006cd1b00546150018f0600006 0x7d0a23cc051fc468f91547e8a63c8051f4268fa1247d91a3e4511e6268f31247a11a3c8511fe688fc25402cb63e0591ee298f613c7a8963c4051de278ee344028a60684f00d048ec3440340e01717eae8b75245702e2981ed780b6b605b5303da9544d2e9c6954c346a51a180e97c0b4bc07a5b01d2b81694c0b4a403a4fa4925d109280748f402469f12180e8fc0747a03a359d11a01657c092bd3915b9a8ad4d055e5c2ac05953024a94a053e442971a14a890a3c04519e02860393f01c9f00e4f40b0bed905a6602ba94158d609e280470f81f8380bc0704eed01f0340ebac05c0d02a04b5f025ae812d6c096ae08b55025a9812d3c0969a04b4b025a3822d140968604a5f0252d81295c094a604a4f025258169240948e04a43025208168fc0b47605a3702d1981257c092b604957024a981253c0729a0494b03ca481251c0728a04943024a081e4fc0f2760793703c998164bc0b2560592702c918121580908cd80440262f012d580b48a05a3903ca281e4e40726a04856025af012d740969c04b4202d2c8169440b47a05a3501cae81e564072aa0795103c9e81e4d40908c0884402dad016d58094bc05a5a02d2b0129480b272de13101c96b984a40724adc12102c2b0129780b4ac05a3e7209480e4940b0ac07a5a03d2b00e9340748a07a3e6e9190125780f2b407956024a900e5180728ae213e6e09901e1580748a0495e03cab3804f80f25c07856 14 16383 6 63 11 2047 21 2097151
def cc_65_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a16ee6e06e06e06e06646606415485214c34c04c04c04444024003e13e03e03c13c03c03c03820b70a0005 0x41c512142880495e908ad480558092a51f146858a2c784fa3a27b1c12e8d896b70169540ac0681d0340ac5c9222c470fe1308a026450490076b11934801d2a4609222a4690b1487e0a044c1700d07803a500342e2a0110096a10e250868a829c1120e2790a12c8509441c4f2060a80684c0262f44516a208ac04c52879ad430d5a1669cf534d01d2480e90612473082318309cc144c5b40b4a60568202701a1340d09806845810211b80f45206afe24402cae3ec55200278f4014 12 4095 5 31 11 2047 21 2097151
def cc_65_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95162ca8b021466c659476405900630531742290414004f433b08e421494500140050014004820b1c2c00a0424108041c102140800104001 0x7688f724c9f91e414551ea25004a4e025210165280b28d2b13d8b09ac5c4b65424a0584a02c23012938094851723a9e11b0161280b08c05b4f02da5816d1c0b68604a429e91d01653c0b2960594a02ca38165180b2872913f9309dc544ddfe2673b12d02c278161280b08e058463781f8c00dddc03eec01702da20169b2664c803a4c03ca60164f00925803a3403426012d78096a53834a02da3012978094a53724a03d2300e8f40746a05a3402cab4cc556422953614602c9f01e4f40b25c0592d02c2d0161580d03a0681501db001ed40074d805a5002d1a0125b2662b00595001c9e2c81500b468b105402d1a01e4d00b248039245782200e9415a0893345e02e2ecc8d76206aa05b4d989a2812978074b207a5201d2880e9400949c05a49025210169066047405a36024af00e574072aa05952024a701e52409284059419789d01e4d80725a0392502c9201a1740d0aa0584d02c250161199a08aac044959244a88e25a6b003b489612c00e91252469251588f8a249c4f1fa28907144850a2498d124a4b90b254920a648c4f1560880684c 14 16383 6 63 11 2047 21 2097151
def cc_65_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5f52461bd0a18504282102f697723a89d02e426472f95782bc049aa480e607013231618b005802c016006283001800c00030000 0x1717c0b8b605c5702e29816d4ace69403a5f02d2d816968074ae05a5602d2980e93eca49603a47b192180e8f4092bc05956b00a357c4b80b0be0585a02c2b816158ea09e350470781780e09c0d02a05b5a0252f0169680b4ac04a5202cad00e5580729a0394501c98cf44c00725a0392502c2d0161580d05a0682502e2f81716c0b8ae05c5302dad012d4aba69405a5a01caf80e56c0b2b40395701cab00e54c0729e0394b01ca380e50c0727a039219d09001617c0b0b40585702c2b1cc13c6208e0683d01c0f80e05c074680683c02daa56cd200f4a95a24801d220168d21e2a959148ac0a2012d10074690e14401c9a0129121a288bb044024a201a052ac6c005b4401d365549800f48805a34aa0b64845a2202c953160024ae4c455218288ba0549191c00e8d2122a80393c7a89800e8d0096bc04b5202d2f01694a904954324601d1ed408ea9e46c03a3501d1a4e056a602ad2d14d8c8a280e4f40726ade05a5c02b01a0740d02a04c5202dad016d5a9669a05a5e02d2900e9368e4754223602cad01655a9a29a0585a02c2b01a0740d02a03a34a59a63d88e007469081547a89c00e4d0076a803b4c01da24909320c2a8f512003daf01ed4a90695473460252f0129480748c03a45a311ed148d66e2b52f156960a6c605140727c0393d6e82d2d81580d03a0681501e2f0131480f6b407b5601da74fcd340f4bc07a5201d2500e91a864754223603cad01e5580729d4114d01c9700e4b40f0b40785601c2700e1080d03a06815 13 8191 5 31 11 2047 21 2097151
def cc_65_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf11bb83ee03712dc03700db076c0db032d0b94a7da9f02646990250594025007e59f416d40db73600a8c2a00984260088422008801240012 0xe9b3004c17f16c024ae5f0552f027804a4401c9201a092ee4b37d25103d26df0914072ba0795901caa81e5440f2920794101c9a81a1740d0aa0784d03c2501e1181108a08844bc8a85e8d6af06ac04a5ebb92d5d8958094a5641397b898c704a5ea242e005a0442b0220f41106a0682d0341281e968074ac03a4501d1f4fc8c8092bc0795a03cab0125480728b1e13e7a89901e1680f0ac0882d01c1281a0740d02a07b5fc11addf8d5c0f6a603a5f03d2d80e95c0f4a603a4501d1fd8c8ec0746f3e233024af5ec55aea27d7412e03c2fb7c168110ae088560441f8220dc1105e038270340adb8d5296698f523801d185c84a0072496d35401d1e4788d2e0250039240262f01f1680f8ac04c5203dad01ed580769c03b4d03d2d01e959ea4931e241b711cdb48c40727a0393501c9480e4840f0b4078560342681a1140728807b5a03dab00e9680f4ad3f23e01d1e812578092a40394601ca280e49ad624a0785a03c2b00e0b40d04a05c5f03e2d81f15c0b8a605b5b03dad01ed580b6a77134bb79a180e97c094bc03a5b01d2d00e95c0f4ac03a5301d2900e93c0749603a4a01d23db09180748603a3faf91f00e8f4072be0395e01cad80e55c072a60595201ca780e52ed42940394701ca300e50c072720393301c9881617c0f0b40785703c2b1e013c7008e2003f01c1780e0b40704e0682501c0f80e05c096bc04b5202d2d0169580747a03a3502cab5a04da9625c0585a02c2b01a056c44a93f23cb30a63d44a0076a961254b20a6470490098bc05c5a02e2b0131480b6b405b5602cad016559ea2931c141b109cd844c40b0b4058560342681a1140b6a54b34a01d2f01694a7e49403a4601d1e8125780b2b405956024a93d452a3e28c0393d02c2d0161580d03a06815 14 16383 6 63 11 2047 21 2097151
def cc_65_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe24b784dd07740dc07700dc03700dc03292c907240c417004c002fc1bf02ec484ddc927105c406a1da806a0188842801bc030c0c0000c000 0xd0a2f01f174076ba03b5503da6e80d172e4b39f25101cae80e5540f2920794101c9e80e4d40d0ba0685503c2501e11a8c48003a3cca0a4474500094699b150ce1ad668d5b32695983460252f65c96b2c4ac04a5201d2500e919ea47d1d23db309cc904c5c40b4bd0560341681a097202699424cb10aa64c4f1ea2580881401d265148c23c2998f130c809e4749331e48906154c709e01f17f6e8ae07b5fdb1adec8d5c0f6a7b134bd81a380e97c0f4b7af25a01d2bea49580f4a603a4d01d2380e9140747f6a23eb291d80e8de924674423203caf81257b4e2b7a415ad10abe785580f2a60495201ca380e5180728b9d13fca89f6484ef2226f8d1338d09901e17dc20b4088575e02b02211c1107e08837044178220b40704e088250440f81a0741102e0681503daf01ed4b14695873460252f01e9680f4ac04a527a92547c9180747c03a3d01c9e80e4d40f0b4078560341681a094072698a35001d2c3d4942862618912801c92022170078b91f450c392000e5730c2a1421200442e0221300d69e06b4b035a501ad1c0f68c06b4303d2781e91c0d47e06a3703ca781e52c0f28e079430349f81a4ec0d26e069330449582249c0709e0384b01c2380e10c0706e0383301c1580e09c0703e0381b01c0b80e04c078be03c5e01e2d81f168078ae03c5601e298131480f6be07b5a03dab81ed580769e03b4eba1a681e97c0f4b607a5703d2980e93c0749603a4901d2380e90f164838823bc291b80e57c072b60795a01cab80e558072a60393b01c9c80e4c40725e0392e01c9580e49c072474012203c2f81e1680f0ae0785601c2780e1380d09b8404c01c2380e11407084088370441782209c0703e0881d01c0b80e056f42997713c02c9a604910092b97913c 14 16383 6 63 11 2047 21 2097151
def cc_65_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x969683a65fc855944b94460b379d328a2e882e012e002e002b06280624871b921b011b001b00168916800e110e000b060b000b00040e03810086008000800001 0x12d3c0969604b47025a180e53c092960494a01ca3812518092860393f03c9d80e4dc0f2660484f0242501211c0908c8303f2281b81e07c0702e04b4f025a5812d1c0968604a4f0252581291c0948605a3f02d1d8168dc0b4660394f024a580e51c092860393f03c9d80e4dc0f2660392f02c9580e49c0b2460384f0242381210c0d07e0683b0341b81a0cc0b05e0582b02c1381608c0d03e038170340981317c098b604c5702629812d7c096b604b57025a9816d3c0b69605b4702da180e97c074ba04a5b0252d00e95c094ac03a5501d2781e92c0748e07a4301d1f8168f80b47603a3702d198168c8072be0395e01cae81253c0929bc514c024a58125280928fc4146024a2f00510092860493f02c9f0124f77e2780493b0249b8124d77c26804933024990124bc0f25c0492d0242f812168090ae048564102791011c0b07e0583703c1780e09c0903e0481d0240d01205c0902c06815de80a01ed780f6b407b5603da90129780f4b407a560252900e4f4072720393501c9880e4b40724a0785a03c2b0220f41106a0682d0341281e93c0f49607a4703d2180e53c072960394701ca180e4bc072560392701c9181e13c0f0940784703c230220bc1104e0381f01c0b8169180729e0394b01ca380e50c0b09e0584a02c238161180703e0381703e2b012d780f6ac07a5f03d2d81e95c0f4a7bb239dd11c6e48d0072be0395b01cab80e54c072920393501c9780e4ac0724e0392303c2f81e1680f0ae078560341a8220bc1104e0381f01c0b80e9b3504c00396c03cb400e590092c00495cd00aa00e510110a807a4c01d1e4dc8c3382999713c02c9c0164d2422619b23c01d366d49800f479b416cd98b06684f2904818e23801d1a66453007278f513001d2e64c9428e4600395c7a8a86604f0110b804a5e03d2ee8c954094a403a4601d2280e558072aa0794d03ca281e4fa6e2640492d0249281e1680f0ac0681d0340a8164935a47bac235024a70125080726c0393502c9301e1280f08c03c5e03e2e80e978074b203a52d7128eac940072bdaa15d024a70125080726c039350342e80e1540f0940784603d36684990074a807954d409e0124b00749a03a4503cab6845540f28c07945d309f4844c80f25da512d03c2d01e1580d03a0681501d2200e993464b00496cd08ac01e5400728803924 16 65535 7 127 11 2047 21 2097151
def cc_65_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88008604850285008481848084018106800280006c286b026b006a816a806a0166086600638563806380638063015f873e433414251e25002500240211260022 0xee11800e51358271de04ced922764093b6469d9234ee1a2012973b44a9c912801c927600903a25003924025a781ed2c0f68e04b430252781e92c0f48e04a43f011ff7c8efba46fd723301ca780e538072960394701ca18125080727e0393bd589d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c0909e0784a03c2381e1191007e4a037eb017f5409c0703e03817e809c00e4d007249d0250e99b07489b0074d003a64e89300164e39e25003924e69a201297007469c912801c92724943986c1cb26c01d32012973944a9c812801c9200f17c078bc07c5d01daff90d74076b603b5701daa80ed4c0969e07b4b03da3812d0c074be03a5ef192e00e96c074b203a5701d2980e94bc24a3d42500252781692c0b48e04a4302d1ff388ec0b46fc723301caf80e578072ba0394f01ca700e52c0729203943024a100e5040727e0393bd489d00e4dc0726c0393301c9780e4ac0b2540392701c9300e48c070be0685d01c2b80e1540909e0784a03c2381e1190e07e490371081781609c0703e038170252781292c0948e04a4301ca781252c0728e0494301c978164ac0724e05923024278121280908e0484602c1781609c0f03e0381701e2f00f148096bc04b5a025ab012d480969c04b4d02d248169040b47a05a3902d1a8168c4092b40495603ca481e5040727a0793901c9a81e4c40b25c059220242d0121580d09a068454301e91c0d407299c214001da7812d2c0968e04b430252781292c0948e04a4302d1f8168ec0b46e05a3301ca781252c0929403947024a301250c0727e0793b01c9b81e4cc0725e0592e02c9580e49c0b24605922024278121280908e04846e181ff040dc0b05e0582703c0f80e05c0969e04b4b025a3812d0c0949e04a4b0252380e90c0b47e05a3b02d1b8168cc0729e0494b01ca381250c0727e0793b01c9b81e4cc0725e0592b01c9381648c0909e0484a024238121190807e4603702c1781609c0f03e03817 16 65535 7 127 11 2047 21 2097151
def cc_65_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe910e704e700e681e405cd2ec60ebc14ae9bad82a5119d8f9d8095908b1580166d264d404c814c804888488048804684273f27001f101514138302a201030002 0x7b0969cf256638929892465c88f923232012579eb15a7fc558049523d44b91b12d398168c105601a074068154708f14f14000e4b1fb1207f04b11b2387ec8d1091546645300393c01717e15457016d6e1435a838d5805b5301697c04a5e83096e0925a81c95e0325601694c04a5201657dea15b73855c059536c452d881475c44fd671395444cd4e1318084bc0392d8004adfe1297f449c039257e848d1a12101617ce505a02215cc005602211c0883f0220f4088350220bc0682d02209c0682502207c0881701697805a5264c929862460125780595a016558049523d45291f1460161680585601a07406815016d3c05b4b016d2805b47016d1805b4301693c05a4701a8fc06a3701613c0584b01611c0584301a0fc0683b01a0dc068330220ac0882701716804c52016d7c05b5a016d5c05b567ccd3405a5a01657c0595b01655c0595300e535f81416c04ed851375304840585f016168058570161580684d7dc130088370220b40881f02205c0494401a05005a5901694405a490169040395d7a0564039557d45440594d7285140685d01a1540584d0161280584602211408844016d6804a5e01696805a560129494b13100e4b51c12900e494f5121016168058560220f40682d01a095e925a7209597023e3d88c80495e7a0569f21560125491e13e3d44c8e405a0221580882d0220940681d01a05405b5b016d4c04a5e7d0959f323e01657de715b71c55c059535bc4fd4a1337c44a40392501617ce305a02215c088560220fc0682502207c0881701316404c5100ed7803b5d012d3804b4201696405a510168f405a3500e574039550125280394600e4f40393500e4b80592201a1740685501212804846012d3c04b47012d0c04a4f01292c04a4701290c06a3f01a8ec06a3701a8cc0494f01252c0494701250c0593f0164ec059370164cc0592f0164ac0592701648c0384f00e12c0384700e10c0383f00e0ec0383700e0bc0382b00e09c0382300e07c0381b00e05c0381300f17c04c5e00f17404b5f012d6c04b57012d4c03b4f00ed3403b4b00ed1def34500ed0c04a5f01296c04a5701294c03a4f00e92c05a4900e91c03a4300e90405a3f0168ec05a370168cc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393f00e4ec0393700e4cc0392f00e4b80392b00e49c039230164880485f012168048570121580384f00e1340384a00e11c0384601a115ee0442300fc4e0370160bc0582700e07c0381701249005a487b08e003a344e05000793c7ac4e0079344844c1e923800e8d1e813801e4d004c5f01f16c07c5701314c04b5f016d6c05b57012d4c05b4f7a8d2c05b4779cd0c03a5f01297803a5d00e95c03a5501294c04a5200e93c07a4b6bc92803a4701e91807a4300e8fc05a3b0168e803a370168d807a3300e55c0395600e5540794f01e52da414a01e51c0794601e50c0793f01e4f80593b0164dc079334d44c80492f0124b80492d01217c0785a01e15c0785622c13c4d0470900fc0583701e0bc0382701e07c0681d01e05c0681501f16807c5601ed6807b5600ed1803b45794925d124100e5340394500e4f40393501e1680785601a1340684501293c05a4b01691c04a4300e53c0394b00e51c0394300e4bc0392b00e49c0392301213c0584a01611c058462240bc4b02700e07c0381700e901cd23001a13004b5e016d6805b56012d4805b4e74cd2805b46730d0805a5a016959d124a78891803a3e00e8f40395e012549ae14a00e5180393d00e4e40593800e4d40393400e4c40392d00e4980392500e4900585a0161582303d0160d40682d01a095ad1480164e0039347404a003924 16 65535 7 127 11 2047 22 4194303
def cc_65_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x92bd0b69daf33de48fc8338f251b8b2e2456188c81180218643008600ec8181630005628ac015801d383a006440c80190032002ce028c04040020000 0x4b4b012d1c04b4301292c04a4a01291804a430168ec05a3301253c0494b01251c0494301e4fc0793b01e4dc079330164bc0592901648c0792101213c0484a01211c048468840fe1f0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494f01252c0494701e4fc0793b01e4dc079330164bc0592301213c0484a01211c0484625c0fc5b0370160bc0781f01e05c04b4f012d2c04b47012d0c04a4b01292804a4601290c05a3b0168cc0394b00e51c0394300e4fc0393b00e4dc0393300e4bc0392900e48c0392101213c0484a01211c048462580fc5a0370160bc0381f00e05c04b4f012d2c04b47012d0c04a4b01290c05a3b0168cc0494701250c0693f01a4ec0693701a4cc0592f01648c0484f01212c0484701210c0783f01e0ec0783701e0cc0582f01608c0681f01a06c0681701a04c04c5f01316c04c5701314c04b5b012d6804b56016d2c05b4301293c04a4d88c93004a4b01292804a4788891804a4587891004a430128fc05a3e0128f40495f01256c0495701254c0794f01e52c0794701e50c0593f0164e40593301e4c40492f00e4b40492b0124a8079298744a00492701249803925870490049230124840485f012168048570121589504f16411c0583f0120bc0482d0120a8048270120980682586c0900781f01e05c05a5e01696805a560169480495e016568059560125480585a0161580882d0220940681d01a0540594f01652c0594701650c0584f016128058470161180881f02205c05b4600e93c03a4b00e91c03a4301613c0584a01611c0584600e0bc0382701715804b5e016d580595f01656c0595701654e191398604e00393585c4d00585f016168058570161580683502207c08817834d8005a6801298004a5c81495008854012d7805b5d820d5404b5201693405a450128f404a3500e4f4039350164a5381210161680585601a0b40582500e8f003a3401e4d004a4e01290a1113d8404d40392d01e4940584a01611805c5d84c97404a4e01290a1215183c5400392d00e4940685d01612805846016db2063640169520d24c0128f005a5681895405a4601691405a3e82c8f40392d8284a4039254844840585a0161580682d01a096083580129b2062580169420645e01717405b4d814d1405a490169040395d7ac564039558105440685d01a1540584a0161196e254628930f523c8044e003934022091fc1245409020123c46c8c003934 15 32767 6 63 11 2047 22 4194303
def cc_65_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8295b5688bc95f8aa0fe5dc4e2b755680a1311aa22c239327008de09bc035886908d201a0134006704c42984130804a5c58f074f00b801000200001 0x1293c04a4b01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484a01211c048460160bc0582701e07c07817012d1803a4f00e92c03a4700e90c0494f01252c0494701250c0392f00e4ac0392700e48c0484f012128048470121180382f00e09c0581f01605c04a4f01291c04a4301253c0494b01251c049430164bc0592b01649c0592301213c0484b01211c0484301a0bc0682b01a09c0682301607c0581b01605c0581301315804b5e01297c04a5b01295c04a530168e6402388fc8d00495f01256c0495701254c079398f84e0039358f44d00592f0164ac0592701648c0485f01216804857012158068358f00d00582f01609c0781f01e05c04c5901314404b4e012d0804a4a00e5740795900e5540795101e4f40793501e4840685d01a1540484a01211804b4f012d1c04b4301293c04a4b01291c04a4301a8fc06a3b01a8dc06a3301213c0484b01211c0484301a0fc0683b01a0dc0683301e0bc0782b01e09c0782301317804b5f012d6c04b57012d4e3a3450129680495f01256c0495701254c0794900e5140793f01e4ec0793701e4cc0792101217c0485a01215c0485601a1163904427c0fc6303701e07c0781701317c05c5b01715c04c53012d7804b53012d4805b4b850d2805b46016d0c05a4f01692e0924a01691c05a4601690c04a3f0128f804a3d01257c0595b01655c0495301e53db614b01e51d821430164fc0793d0164d4059330164bc0392d0164ac0592901649c0392501648d3512101217c0585a01615c0585627813c620470160fc0582f01a0b4058270160941301f01e05c05c5a01715805b5a016d580394d8d8524039456cc5040585a0161580684d01a11403b4f00ed2c03b4700ed0c03a4f00e92c03a4700e90c04a3f0168ec05a370128cc0384f00e11c0483f0160e8058370160d89c02f18009d8113001a13004b52848d2804a5e01696805a5601294807a4e6d492807a4660090803a3d01e8f00395e0165680595600e549b314a8cc5180393d016168058560480b40782501a0740681584492007a3866c4f003a488408e22d1308bc1322c1448a80522c1348a84d22d2440125722b1545e44f2290140284f004b4f016d2c05b47012d0c04a4283c8e80494f01652c0594701250e3113f8c04ee2e1378a04cc0792d01213c0584a01611c0584626c0fc5f03789c07e260170171763535d012d3c05b4b016d1c04b4301290a0e23a00e5763415c8c85462515001253c0594b01651c0494301e4fdb213b01e4dd7e13301e4b40685d01213c0584a01611c058462680fc5e03704007c0781701292c04a4301253c0494b01251c049430164bc0592301213c0484a01211c048460160bc0781f01e05c04b5e012d6804b56012d4804b4e012d3404a5a01295805a4901690405a390168c40394d01e5240394501e5040793d01e4e40793501e4c40592901e4840485a0121580684d01a1149903d1700d620240 15 32767 6 63 11 2047 22 4194303
def cc_65_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x11e79cfbb5916b00c6418c02d124c3893151c2a3803d287418dc31b802bae1fe016a000b 0x12d1c04b4301293c04a4701a8fc06a3701253c0494b01251c049430164fc0593b0164dc059330164ac0592701213c0484b01211c0484301a0fc0683b01a0dc0683301e0ac0782701607c0581b01605c05813012d6804b57012d5804b47012d1a4f34501297c04a5b01295c04a5301293c04a4b01692404a4701290c04a410168ec05a3701257c0495b01255c0495301253c0394d01252c0794901251c0394501250c0494101e4ec079370164bc0592b01649c0592301217c0485d01216804857012158088553281500484f0121340484a01211c0484601a116510440220dc0582f01609c0781f01e05c04b5e012d3805a5901694405a3500e5740795900e5540795101e4d40685d01a1540484d0121280484602211408844016d6805b5601696805a560164e55b13100e4b64e12900e49559121016168058560220f40583501a0b40682501e96807a5600e91407a3e5688c80395e01e5680795600e548039459304f95913201e168078560220b40782501a0740681501317a4f35601297c05a5b01695c04a530169164d23901257c0795b01e55c0495301e5164b13900e4d40792f0164ac0592755c48c0485f3a016808857022158068350220bc0582702207c07817016db20b36081495005a443201520b368016d9005b44012910c7054016d6805b56834d2805b4601292804a4601691404a440168fa0b23d0164e55613100e4b64712900e495531210161680585601a0b40682501e9b1a526000e591a015401e510c60546949a007a6401e9100396c012510c505401e96807a5600e935a824a01e91803a4501e8f95523200e5780395200e5340494a012518079450125124313e54c4c80792e6944b40785a01e1580681d01a05404b5f012d7804b5d012d3c04b4e012d0805a5f92496e0925901695e4825391894404a4f01692c05a4701290c05a3d8548ec05a370168d40795f00e5764515b6905640795700e556441539085440494f01e52c0794701250c0793d6dc4ec0793701e4d40792f0164ac0592754848c0885f01a1740885701a1540484f022134e704a02211cc9046022114c40440220dc0882f01609c0881f01e05c04a4f01292c04a4701290c0494f01252c0494701250c0592f0164ac0592701648c0484f012128048470121180582f01609c0781f01e05c04b4601253c0494b01251c0494301213c0484a01211c0484601e07c07817 15 32767 6 63 11 2047 22 4194303
def cur_65 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_65_18 (Nat.sub p 576)) (cc_65_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_65_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_65_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_65_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_65_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_65_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_65_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_65_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_65_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_65_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_65_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_65_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_65_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_65_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_65_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_65_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_65_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_65_0 p) (Nat.blt p 32)
def f_65 : Nat → Nat × Nat := unpackForestF 0x25108800b4f92dab49c4a64b4732613e92c9c802d2e424b72125391c94c84946422b72115390c9f4845440168f1e2388f11a4784e23c2691e034005a1c72d163908800a4f00525c6c526256bb1295c8cca344a5462627f1313b8bc2644c4de29489161348a4aa4544d229029131338980fc4c05e252a000a4786d2643691a1f07f1024087c1bc369121b2510d92486c1200290e172730b93885c9a0028fdfa8aefd35a83d2ec1e5461027b0813583ca83f4d5a0d498fd25b8291ec144a5fa4b5043587e92bc0917a0468b021517e92b3f44be01478fd12b7fcab3f44a5fa24efe12c7ed1a3f448c01476fb9417dc260028ddf52a2f8a567c51f3e4559f125200a337b9a2bdc1100129ef5a387ac9c3ced2de8470f413879da180252de5492e3b5d71d2e3c4919c74a2eaa3f7551dbbc131d546eec34476d1a3b0951d9468ec02475519baa0bdd504ee3a5073db039e9b1cf4c0e825073c9438e8edcd688e436072136390951c94a0e412871d1980251dbd298de9467041fb84501c106ede9446f49e37a4d1bd028009436e51cb728e1b94680093f6362bb1ad6db34c0d996c6ccb031ad5d8d696c6b476352d354945ac47ad62356a9283545758d4acd413c634adb4a4f9a525ac695a68d2c31a55d9f8bccfb4567d28b1a5598d27ecb35a66ca832cd5996694cb3466592d32c9598d27cc9a4c64c9e31a4ed8d26ec813c6392231c4f18d2660093b61120b12d4189250c223b6192030c5418446ec204c0049bae8d6d81488bfa605fcb62e8d5d7c4a2be2455d0ab2ecd69792a0bb3565d92d2ec9597427cba12e00499ae44a16a696b81285a9a1ada8e56d462b52465ac92ad45280125eb413657da52cc5315f496b214c57d21ac24e561262af94657c970024ad5d69400927561a42b092158290ac1443ae2daa6d81534c0a996c54cb01d715ceb696a7a3a53d1b1d6d294d29a75b4652da61d6d0ceb496a2b4a515a328a8f54546a75a4a5051d2828d94129a75a464fd1e1d690d3b4749e2364ec969d68d0eb2b69b34a4d92526c518eb2b4759574be2f25ed752f68a97a3a4bc9d1d6559296b094a584a9242548e1294687594f49c9e246d11234b89194c48c9e1d652d1b2b48d95646ca32364f91b27a8d92e46c969d65291369089a484592422c8e1134688a12444c2e1d651d028b481456409ad21a9410d2a081356409a72144a1024728123141c9e2044e5022628104e40c2a204108eb28c8013c3c5a21fa8d0fd29878a543e51a1f4490f9288789643c4a61e24f0f1258792343cc921e4510f1028759433bc9e1dcd10eb03e763443ac0b80248c0109e6c34b361a39cc4a4d847672129361199c44f8d82767013e360999b4d28da4946d14a36c261b4518d82466c046004251ac4a4cc4a26a13e330a899ad80cd4c06696c33ca219a580cd2a8661230042394a8f4a546e6294b314a198a12cc508652a3530c0c94a50cc10325292b2fc1714a10cbd05c5282b2ec2e14cd14a64a45323a298a914c4e8a60bc5a0342982914c114ad49a569322b49515a0c8ad054530442ac2214c0e8a76a053b4429d2214c0d8a502600846289289445446b6ac503541ad2f8d696c9b6d84d96c26cb00d695c964a84b2442589412c4906b4a647b5a24ca811ed588f4b447a5623c948d68e48d6a83595f1acad910db0884d8442601acab906550832884193c20c9a0d654c7c4b4402501f12b0f85687c2ac3e13e1ac9c8f2910792903592f1d9a40ec5106b2563a3481ac938d8d206c490382381b11a0d85506c290361441ac918020fc692503323919c9e0cc4e4288b4324580a12f85096c5f8c02f96c17cb005095c5a4b82d244168940b4490284a628b5e159a20ac4d0516a428a5a14ca80a2958512521424113e2c05057c282b62546012936094980282ae2295c114a208a4f045268141530f12f082910414681e2520f0ad07c9403c2ac1e13e0a0a0872d40394b81412f0d92806c57028256193500c9280645402824e14a340bc920525702b468161240acaa05254029288141230041b84c544174ac0b95b089b00449b0172ae0b93f05c998309681d4a00c2560611f0308c8182b40c15605c948020bc1526200827011ad822980112d8023570111d8088cc0d4a202156015ad014540056ac02a5a0152b00a4e4052620213e0040f8048c80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_65 : dagCheckRootsV4 m_65 g_65 ep_65 594 bds_65 (dagTraceF m_65 s_65 8 f_65) (cur_65 0) s_65 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_0 : treeBlockF 0 32 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_1 : treeBlockF 32 64 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_2 : treeBlockF 64 96 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_3 : treeBlockF 96 128 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_4 : treeBlockF 128 160 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_5 : treeBlockF 160 192 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_6 : treeBlockF 192 224 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_7 : treeBlockF 224 256 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_8 : treeBlockF 256 288 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_9 : treeBlockF 288 320 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_10 : treeBlockF 320 352 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_11 : treeBlockF 352 384 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_12 : treeBlockF 384 416 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_13 : treeBlockF 416 448 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_14 : treeBlockF 448 480 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_15 : treeBlockF 480 512 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_16 : treeBlockF 512 544 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_17 : treeBlockF 544 576 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_18 : treeBlockF 576 594 (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) = true := by decide +kernel
theorem nj_65_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_65_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_65_1 h1 h2)
theorem nj_65_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_1 (fun _ h1 h2 => treeBlockF_at nb_65_2 h1 h2)
theorem nj_65_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_2 (fun _ h1 h2 => treeBlockF_at nb_65_3 h1 h2)
theorem nj_65_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_3 (fun _ h1 h2 => treeBlockF_at nb_65_4 h1 h2)
theorem nj_65_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_4 (fun _ h1 h2 => treeBlockF_at nb_65_5 h1 h2)
theorem nj_65_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_5 (fun _ h1 h2 => treeBlockF_at nb_65_6 h1 h2)
theorem nj_65_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_6 (fun _ h1 h2 => treeBlockF_at nb_65_7 h1 h2)
theorem nj_65_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_7 (fun _ h1 h2 => treeBlockF_at nb_65_8 h1 h2)
theorem nj_65_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_8 (fun _ h1 h2 => treeBlockF_at nb_65_9 h1 h2)
theorem nj_65_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_9 (fun _ h1 h2 => treeBlockF_at nb_65_10 h1 h2)
theorem nj_65_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_10 (fun _ h1 h2 => treeBlockF_at nb_65_11 h1 h2)
theorem nj_65_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_11 (fun _ h1 h2 => treeBlockF_at nb_65_12 h1 h2)
theorem nj_65_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_12 (fun _ h1 h2 => treeBlockF_at nb_65_13 h1 h2)
theorem nj_65_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_13 (fun _ h1 h2 => treeBlockF_at nb_65_14 h1 h2)
theorem nj_65_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_14 (fun _ h1 h2 => treeBlockF_at nb_65_15 h1 h2)
theorem nj_65_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_15 (fun _ h1 h2 => treeBlockF_at nb_65_16 h1 h2)
theorem nj_65_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_16 (fun _ h1 h2 => treeBlockF_at nb_65_17 h1 h2)
theorem nj_65_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := block_join nj_65_17 (fun _ h1 h2 => treeBlockF_at nb_65_18 h1 h2)
theorem nc_65 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_65 g_65 ep_65 bds_65 594 (dagTraceF m_65 s_65 8 f_65) cur_65) i = true := nj_65_18
theorem lb_65 : LowerBin m_65 s_65 g_65 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_65 kn_65 sub_65 gl_65 rc_65 nc_65

def m_66 : Nat := 0xf0f0f0f0f0f0f0f0
def s_66 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_66 : Nat := 0x10105010101070
def ep_66 : Nat := 0x1000002000001040000000600010004000000060000000000000000000101000101010200010105010101040
theorem epk_66 : ep_66 = edgePack 0xf0f0f0f0f0f0f0f0 g_66 := by decide +kernel
def bds_66 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 6, g_24), (m_22, s_22, 5, g_22), (m_31, s_31, 5, g_31), (m_50, s_50, 5, g_50), (m_38, s_38, 5, g_38), (m_52, s_52, 5, g_52), (m_8, s_8, 4, g_8), (m_13, s_13, 4, g_13), (m_17, s_17, 4, g_17)]
theorem kn_66 : KnownBin bds_66 := by
  intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_22
  · exact lb_31
  · exact lb_50
  · exact lb_38
  · exact lb_52
  · exact lb_8
  · exact lb_13
  · exact lb_17
theorem sub_66 : ∀ b ∈ bds_66, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_66 : ∀ b ∈ bds_66, canon b.1 g_66 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504023e13e03e03831ce02d001 0x626294b6894a5252242b0c4e16b42a5852b0a1e131c253848b08532ea63e5464957609f11324852b084e0eb41a5832b06220b1c153828b04531a1c343848653160c1c1466a49979529263d42bc454929e9c3d385a7094e0eac19382ab046521a54f728694bc4919c4f588670bd6119c1f4836705d609801f 12 4095 5 31 10 1023 15 32767
def f_66 : Nat → Nat × Nat := unpackForestF 0x2929190e13e150cb52294895e3530952148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_66 : dagCheckRootsV4 m_66 g_66 ep_66 11 bds_66 (dagTraceF m_66 s_66 7 f_66) (cur_66 0) s_66 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66 : treeBlockF 0 11 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 11 (dagTraceF m_66 s_66 7 f_66) cur_66) = true := by decide +kernel
theorem nc_66 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 11 (dagTraceF m_66 s_66 7 f_66) cur_66) i = true := fun _ h1 h2 => treeBlockF_at nb_66 h1 h2
theorem lb_66 : LowerBin m_66 s_66 g_66 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_66 kn_66 sub_66 gl_66 rc_66 nc_66

def m_67 : Nat := 0xff00ff00ff00ff
def s_67 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_67 : Nat := 0x1500570017007f
def ep_67 : Nat := 0x2002800000042000000680000000000000000000400020006000800100002001200200015005400140040
theorem epk_67 : ep_67 = edgePack 0xff00ff00ff00ff g_67 := by decide +kernel
def bds_67 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 7, g_25), (m_53, s_53, 7, g_53), (m_30, s_30, 5, g_30), (m_39, s_39, 5, g_39), (m_31, s_31, 5, g_31), (m_41, s_41, 5, g_41), (m_27, s_27, 5, g_27), (m_28, s_28, 5, g_28), (m_55, s_55, 6, g_55)]
theorem kn_67 : KnownBin bds_67 := by
  intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_53
  · exact lb_30
  · exact lb_39
  · exact lb_31
  · exact lb_41
  · exact lb_27
  · exact lb_28
  · exact lb_55
theorem sub_67 : ∀ b ∈ bds_67, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_67 : ∀ b ∈ bds_67, canon b.1 g_67 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x202876d1c6a6f15935576d27b3af8d2c26f073418a04ea11141b500b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb533888098f5297a52b4a4e948d3a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d2909f4f5e9c7d35f27b64b6c8ef90cf1f9e3b4c7278dcf199e313a96d528ea49d473a8c750cea09d373a6c74d4e979d2b3a4e748dba7b74b6e8edd0cf27b64e3c9a791cf22ae435c8478fd71d9e375c66751cea31d455a7e94f969dad375a6694c9697ad2e5a5a7d3cfa72f4d3c9e792cf249e473c869905b1fb63b6c6ed8ccea79d4e3a9a74fce9f1d3b3a7274cda991d31726074bce959d273a46710a2201e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48ce193f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696a74b4e86793df271e4b3c94791db231e433c8478fd31f1e3d3a9e752cea39d433a7274cce989e4f5c96791d7219e3d7a9cd519297374a7e84753cea59d473a8674f4e909120886094fd29da5374a6694b53a5a7433c9eb92cf23ae433c7e78f4f1a92344a9ef5392a5a54a4a8ed5192a1a5423a7e74f8e9efa3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_67 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_67 : dagCheckRootsV4 m_67 g_67 ep_67 16 bds_67 (dagTraceF m_67 s_67 8 f_67) (cur_67 0) s_67 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67 : treeBlockF 0 16 (dagCheckNodeV4 m_67 g_67 ep_67 bds_67 16 (dagTraceF m_67 s_67 8 f_67) cur_67) = true := by decide +kernel
theorem nc_67 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_67 g_67 ep_67 bds_67 16 (dagTraceF m_67 s_67 8 f_67) cur_67) i = true := fun _ h1 h2 => treeBlockF_at nb_67 h1 h2
theorem lb_67 : LowerBin m_67 s_67 g_67 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_67 kn_67 sub_67 gl_67 rc_67 nc_67

def m_68 : Nat := 0xff00ff00ff00ff00
def s_68 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_68 : Nat := 0x100150013001700
def ep_68 : Nat := 0x1200020000001400000004000000000000000000010004000200060001001000130012000100150010001400
theorem epk_68 : ep_68 = edgePack 0xff00ff00ff00ff00 g_68 := by decide +kernel
def bds_68 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 5, g_26), (m_29, s_29, 5, g_29), (m_42, s_42, 5, g_42), (m_40, s_40, 5, g_40), (m_56, s_56, 5, g_56), (m_54, s_54, 5, g_54), (m_5, s_5, 4, g_5), (m_11, s_11, 4, g_11), (m_18, s_18, 4, g_18)]
theorem kn_68 : KnownBin bds_68 := by
  intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_29
  · exact lb_42
  · exact lb_40
  · exact lb_56
  · exact lb_54
  · exact lb_5
  · exact lb_11
  · exact lb_18
theorem sub_68 : ∀ b ∈ bds_68, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_68 : ∀ b ∈ bds_68, canon b.1 g_68 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_68, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_68_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa184f8a7c13a29c0c3d61450a08504281ddcea27503a81d02e61701b801c00bd25e02f017049143d59e80f407622b80c4c06e001 0x1c45d7cd25734170945623e488c8394d0e514584d12124584512104503e1e0c848291208513501e140583c120c0492c75145c35d54d39034270975b24e38908392d0e494304e1e1084839120c4582d1e0a84829120a1a02616094582412084484816111835e5cd48d34d58979525234904a15e1a548393d0e4d4583d120e45835120c513501a54114500e5303924120a058244d149235e40d48d34d3c978e25234934815e1a548392d1a4a8c1260e4943924160b448291609448210e53091440e8ec3a330e4fc393b0e4dc3933284bc81230e0fc383b0e0dc3833160bc882e1208c78221607c481b1605c48131ad046a3f1a8cc583f1a0f848331a0c8582f120ac58271208c593c104d05a4f1690c4a3d1453c3143164bc592b1649c59230e13c884e1a108382f0e09c381f0e05c7b421e93c7a430e53c794e1a508392f0e49c484f1210c483d120bc482b1209c482312074381b0e05c481580d0de24f6490d423f2c8cc394f1c53861420e4fc392f0e49c584f1210c583f080f84833040c8582f120ac58271208c381b0e05c001f 13 8191 5 31 11 2047 18 262143
def cc_68_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9840c3e01 0x74f0587824307528a6905747b1239851a9c8c46aa01d3d0e9a8910478802c3d121c8b0d448621d34 9 511 4 15 10 1023 17 131071
def cur_68 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_68_1 (Nat.sub p 32)) (cc_68_0 p) (Nat.blt p 32)
def f_68 : Nat → Nat × Nat := unpackForestF 0x428e6146a0b437da48293da8a2d25d6927340981486ab5e55a92a97954a40a3f322918d7918a06352312f18948c49a61260519904bc9288412304a702508329e21340ca1820f81064001f 6 11
set_option maxHeartbeats 0 in
theorem rc_68 : dagCheckRootsV4 m_68 g_68 ep_68 35 bds_68 (dagTraceF m_68 s_68 7 f_68) (cur_68 0) s_68 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_0 : treeBlockF 0 32 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 35 (dagTraceF m_68 s_68 7 f_68) cur_68) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_68_1 : treeBlockF 32 35 (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 35 (dagTraceF m_68 s_68 7 f_68) cur_68) = true := by decide +kernel
theorem nj_68_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 35 (dagTraceF m_68 s_68 7 f_68) cur_68) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_68_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_68_1 h1 h2)
theorem nc_68 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_68 g_68 ep_68 bds_68 35 (dagTraceF m_68 s_68 7 f_68) cur_68) i = true := nj_68_1
theorem lb_68 : LowerBin m_68 s_68 g_68 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_68 kn_68 sub_68 gl_68 rc_68 nc_68

def m_69 : Nat := 0xffff0000ffff
def s_69 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_69 : Nat := 0x15570000177f
def ep_69 : Nat := 0x22800000000000000000000004200000068000004020000060800001002000012200000155400001440
theorem epk_69 : ep_69 = edgePack 0xffff0000ffff g_69 := by decide +kernel
def bds_69 : List (Nat × List Nat × Nat × Nat) := [(m_32, s_32, 7, g_32), (m_57, s_57, 7, g_57), (m_37, s_37, 5, g_37), (m_39, s_39, 5, g_39), (m_38, s_38, 5, g_38), (m_40, s_40, 5, g_40), (m_34, s_34, 5, g_34), (m_35, s_35, 5, g_35), (m_59, s_59, 6, g_59)]
theorem kn_69 : KnownBin bds_69 := by
  intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_32
  · exact lb_57
  · exact lb_37
  · exact lb_39
  · exact lb_38
  · exact lb_40
  · exact lb_34
  · exact lb_35
  · exact lb_59
theorem sub_69 : ∀ b ∈ bds_69, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_69 : ∀ b ∈ bds_69, canon b.1 g_69 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_69, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_69 : Nat → List (Nat × Nat) := unpackCursorV4 0x202876d1c6a6f15935576d27b3af8d2c26f073418a04ea11141b500b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb533888098f5297a52b4a4e948d3a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d2909f4f5e9c7d35f27b64b6c8ef90cf1f9e3b4c7278dcf199e313a96d528ea49d473a8c750cea09d373a6c74d4e979d2b3a4e748dba7b74b6e8edd0cf27b64e3c9a791cf22ae435c8478fd71d9e375c66751cea31d455a7e94f969dad375a6694c9697ad2e5a5a7d3cfa72f4d3c9e792cf249e473c869905b1fb63b6c6ed8ccea79d4e3a9a74fce9f1d3b3a7274cda991d31726074bce959d273a46710a2201e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48ce193f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696a74b4e86793df271e4b3c94791db231e433c8478fd31f1e3d3a9e752cea39d433a7274cce989e4f5c96791d7219e3d7a9cd519297374a7e84753cea59d473a8674f4e909120886094fd29da5374a6694b53a5a7433c9eb92cf23ae433c7e78f4f1a92344a9ef5392a5a54a4a8ed5192a1a5423a7e74f8e9efa3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_69 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_69 : dagCheckRootsV4 m_69 g_69 ep_69 16 bds_69 (dagTraceF m_69 s_69 8 f_69) (cur_69 0) s_69 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_69 : treeBlockF 0 16 (dagCheckNodeV4 m_69 g_69 ep_69 bds_69 16 (dagTraceF m_69 s_69 8 f_69) cur_69) = true := by decide +kernel
theorem nc_69 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_69 g_69 ep_69 bds_69 16 (dagTraceF m_69 s_69 8 f_69) cur_69) i = true := fun _ h1 h2 => treeBlockF_at nb_69 h1 h2
theorem lb_69 : LowerBin m_69 s_69 g_69 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_69 kn_69 sub_69 gl_69 rc_69 nc_69

def m_70 : Nat := 0xffff0000ffff0000
def s_70 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_70 : Nat := 0x115000013170000
def ep_70 : Nat := 0x1202000000000000000000000014000000040000010400000206000001100000131200000115000010140000
theorem epk_70 : ep_70 = edgePack 0xffff0000ffff0000 g_70 := by decide +kernel
def bds_70 : List (Nat × List Nat × Nat × Nat) := [(m_33, s_33, 5, g_33), (m_36, s_36, 5, g_36), (m_42, s_42, 5, g_42), (m_41, s_41, 5, g_41), (m_60, s_60, 5, g_60), (m_58, s_58, 5, g_58), (m_5, s_5, 4, g_5), (m_15, s_15, 4, g_15), (m_19, s_19, 4, g_19)]
theorem kn_70 : KnownBin bds_70 := by
  intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_33
  · exact lb_36
  · exact lb_42
  · exact lb_41
  · exact lb_60
  · exact lb_58
  · exact lb_5
  · exact lb_15
  · exact lb_19
theorem sub_70 : ∀ b ∈ bds_70, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_70 : ∀ b ∈ bds_70, canon b.1 g_70 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_70, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_70_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa184f8a7c13a29c0c3d61450a08504281ddcea27503a81d02e61701b801c00bd25e02f017049143d59e80f407622b80c4c06e001 0x1c45d7cd25734170945623e488c8394d0e514584d12124584512104503e1e0c848291208513501e140583c120c0492c75145c35d54d39034270975b24e38908392d0e494304e1e1084839120c4582d1e0a84829120a1a02616094582412084484816111835e5cd48d34d58979525234904a15e1a548393d0e4d4583d120e45835120c513501a54114500e5303924120a058244d149235e40d48d34d3c978e25234934815e1a548392d1a4a8c1260e4943924160b448291609448210e53091440e8ec3a330e4fc393b0e4dc3933284bc81230e0fc383b0e0dc3833160bc882e1208c78221607c481b1605c48131ad046a3f1a8cc583f1a0f848331a0c8582f120ac58271208c593c104d05a4f1690c4a3d1453c3143164bc592b1649c59230e13c884e1a108382f0e09c381f0e05c7b421e93c7a430e53c794e1a508392f0e49c484f1210c483d120bc482b1209c482312074381b0e05c481580d0de24f6490d423f2c8cc394f1c53861420e4fc392f0e49c584f1210c583f080f84833040c8582f120ac58271208c381b0e05c001f 13 8191 5 31 11 2047 18 262143
def cc_70_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9840c3e01 0x74f0587824307528a6905747b1239851a9c8c46aa01d3d0e9a8910478802c3d121c8b0d448621d34 9 511 4 15 10 1023 17 131071
def cur_70 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_70_1 (Nat.sub p 32)) (cc_70_0 p) (Nat.blt p 32)
def f_70 : Nat → Nat × Nat := unpackForestF 0x428e6146a0b437da48293da8a2d25d6927340981486ab5e55a92a97954a40a3f322918d7918a06352312f18948c49a61260519904bc9288412304a702508329e21340ca1820f81064001f 6 11
set_option maxHeartbeats 0 in
theorem rc_70 : dagCheckRootsV4 m_70 g_70 ep_70 35 bds_70 (dagTraceF m_70 s_70 7 f_70) (cur_70 0) s_70 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_0 : treeBlockF 0 32 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 35 (dagTraceF m_70 s_70 7 f_70) cur_70) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_70_1 : treeBlockF 32 35 (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 35 (dagTraceF m_70 s_70 7 f_70) cur_70) = true := by decide +kernel
theorem nj_70_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 35 (dagTraceF m_70 s_70 7 f_70) cur_70) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_70_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_70_1 h1 h2)
theorem nc_70 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_70 g_70 ep_70 bds_70 35 (dagTraceF m_70 s_70 7 f_70) cur_70) i = true := nj_70_1
theorem lb_70 : LowerBin m_70 s_70 g_70 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_70 kn_70 sub_70 gl_70 rc_70 nc_70

def m_71 : Nat := 0xffffffff
def s_71 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_71 : Nat := 0x1317177f
def ep_71 : Nat := 0x4680000000000040068000000000206060800000000131212200000000010141440
theorem epk_71 : ep_71 = edgePack 0xffffffff g_71 := by decide +kernel
def bds_71 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 7, g_46), (m_53, s_53, 7, g_53), (m_57, s_57, 7, g_57), (m_49, s_49, 5, g_49), (m_50, s_50, 5, g_50), (m_44, s_44, 5, g_44), (m_54, s_54, 5, g_54), (m_43, s_43, 5, g_43), (m_58, s_58, 5, g_58), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_19, s_19, 4, g_19), (m_10, s_10, 4, g_10), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14), (m_17, s_17, 4, g_17), (m_18, s_18, 4, g_18), (m_12, s_12, 4, g_12), (m_16, s_16, 4, g_16)]
theorem kn_71 : KnownBin bds_71 := by
  intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_46
  · exact lb_53
  · exact lb_57
  · exact lb_49
  · exact lb_50
  · exact lb_44
  · exact lb_54
  · exact lb_43
  · exact lb_58
  · exact lb_6
  · exact lb_9
  · exact lb_19
  · exact lb_10
  · exact lb_13
  · exact lb_14
  · exact lb_17
  · exact lb_18
  · exact lb_12
  · exact lb_16
theorem sub_71 : ∀ b ∈ bds_71, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_71 : ∀ b ∈ bds_71, canon b.1 g_71 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_71, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_71_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d89302e5a1c80d90011f062c4bca47318d2517ca27614b0e9601261a4c044168020f041dc1390a6828d001a0034006410c21958b1b4014880298001 0x5a50012900069500221401f368016d8003b5c036d6003b54012d401e26403696003a5401a4800882001b14006a5003290003b6c012da003b64032d8007b58032d4003a6c0369801c25401a540069200221400882001ad0004b58068d2003a5c0369401924401a52006920022120088200331b82b46a0a11980cc6209d1682445608cda822366084d682035601ad3806b4d01a98806a5a01a8c806a300225880895a0224c8089300741b80686a06c1980686201a168180560361380684d0121300d83e00e0e80683900e0e00683201a0c40683000ed7805b5202ad2803b4600e95803a5502a9280aa4600e8f80da3d02a5280a84a02ad3c0ab4700e93c03a4b00e91c03a4300e8ec03a3701a53c0494b01a51c049430124ec0693a01a4dc0a93600e4bc0392e01a4b40a83a02ad3c0ab4700e93c03a4b00e91c03a4300e8ec03a3702a4e80884f01212c0884701210c0483b0220e80883702a0d80382f00e0b80882d02b17c0ac5700ed7c03b5e00ed6c07b5a00ed5c03b5600ed4c05b5200ed2c0ab4a00ed1c03b4600e97c03a5b05896803a5700e95803a5300e92c0aa4a00e91c03a4600e8fc03a3e00e8f40a94a00e4881512002a128038220500800586c01e1900585c012160098540121400b044044150078440180d01036c012d8006a600225800f06c0121a0078640121800585c01e1500a044016d3c05b4701293c04a4b01291c04a430128ec04a3701ed3c07b4701293c04a4b01291c04a430128ec04a37012d2004b5001897004a5001a5400885001717807c5a01f15805c5202cd780a356012d3804a490128e404a3501897004a5001a540088500128e0069380220e00834f01cd2c05347010d0c04a4f01292c04a4701290c04a3b0128dc04a3304917c0e457012d7c04b5b012d5c04b53012d2c04b4701217c0585e0121740d05c01216c0485a01215c078560121540c05401214c048520121340484b012128048470241180484500c1100483f0120f80483d0120b40481d62517d7e4575d8d7d7035b580d5d4935350cd2d303474989491b24a4448c8ff1523c8528e013236c17ccb05e01a16cca05a30c15cbf05601a14cae05201a12ca204a25411c4d0460f40fc2d03e01a0ec2c03a05c0dc1303601a0cc02032fb8d3fd5347f2093fbe24beb891f85243dec8ef53237d1c52f00143bac4eedb12ba3848e7904b88810e0303b7a80ad8d02300404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_71_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2167a49e02549940624b89022018706181773ddc0740dd006c21ac162251db2a74888220088020087041c00700190c5050b241850018000 0x104d7025a840344074a8fc9106e354c4661b8b52d15865b70db6a946cc32d886dad493560d69c1ad34353106a5a094841a90044b10895a092842250228370686a840cc1a188342d3e0560d0941a12434240d846090841a10424200d8360d06a0e0d1b9b204b58786a8169b03d3205a5c094b026950252804a58096d0c8d91b1aa3a26c094d01e990253005a5c0f4a81a580443004a40094a012d30262f04c5d706bac8d55b9a6b63456a4bc129742d2704a490948412904252004a3a5e46c4497034a808850668b4c915825a704a5a0f4acc4938252684a390b680171783e2d07c560b8a412d38252d2f25609492128e5da2fb9457096be12d6c25ad04b57686ac12d4c25a584b4a0968ec0d18252f85a5e094b612968252b87a56094a612948252584a4a0948eb8918251f84a3e0947a2b17c562b83b5f076b60ed5c1da983b4b0768e1a9281d190894a072640e17c2c2f0385b070b40e15c3c2b03853070a40e12c1c25038471508c0e0dc1c1b038350705a0e074351c089383e0d81e190241e058381b0681a0c152362906c0d460224c0d02a0483c4cad033581282e06a381127012130341c068300d6c032d40353008960070d01a180f02e1c054090781a8c044980484c0d0701a0c0352808950070b01a140c8220483c 14 16383 6 63 11 2047 19 524287
def cc_71_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80e80e61e03ce9ce0c83c80c80c61c60c60c41c21c20c019f17176085464483c43a13a03a02892802040ab0a0043002 0x5d34004a485c2445323404b585f354523445e26c5b26403a5c06a44069280882806b500695008850562505325450040501405945a5845604b4e06b4904b4206b4104b405725a552565423e04a395223204a3151142069404f042088409345f05c5e9145b07c5a8d45707c568645305c527e35606b4e7925f7525b70257682536724f03a4d6524b04a496224703a455a24304a414e2350cb5006a600896006868068604805c430540383406a50089500685806850400440383406a60089602906c0686803864058604605c0785406a5008950038543f04404a404836404b584735405a6c4626403a5c04a582925404a5004c5004a4006950088504436c04b60433540ca6c04a6803a6404a600ca5c07a54069500885004b4006940088400694008840 12 4095 5 31 11 2047 20 1048575
def cc_71_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf1bc1ba1ba0b81a0c9e19c19a182c8207667607415cc5a15055004e14834804042ca225201184180142086061060003 0x5b5e06b5905b5206b5105b5005b4e8534905b42833418225d582557b24d7124581152069507f0520885004b5c03a5c03b5005c6c07c6403c5c7d4587c45403c507b3647a35403a4c04a40069580885804a3803c5804b4007d6805d6004b5803b54573447825c04a587725404a507624406928088287245404b5406b446f2505624403a34723407446c03c6803c647346005c5c07c5458364713546e25004a4803a44552345d23403c586f45004a486c2446a2345d34003c506c25404a4004b406a254069400884007d6805d606e36403b5c04b506d25c04a586b25404a506924404b5c06b486625803a5454244602346635c04b5003a543f24403a5c61250645686356004c5c1a35c03a4c5f2405d234614505c2546024c 12 4095 5 31 11 2047 20 1048575
def cc_71_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03c27b85aa7aa0a439a598186951b4c24444213853803803422862802612032001e1183069060060041040021020001 0xa036c0db609f06c06c6006a600896006868068609905c9705406a4808948048484103c0383406c5006a500895006858068504003c1903405b5006950088509a46805c6007c54993649435406b5005c6c07c580cc509036c97354069500693808850088380cd6ea156a9e5660cd629d46606c5e9c35d0db59243550db519b34506a6206a4806a320896208948089329806e0686a960660686206849068483e03e0683a180360683206950088509246805c6007c54943548c3549256c07d648546405b5c06b4807c588b45005c6c07c588a4509036c8f26c8e2605d2348c35c8b250882345d24005c5c884548435405d6c8a5648346407b5c06b4489238872340693808838842348005080150 12 4095 5 31 11 2047 20 1048575
def cc_71_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f1e7c09c0e700912e4018b1604a81020408101f447a0dbcb67217c83f80fc03720dc02f20b812e0090a22088802104705055c0050000000 0xb90540484c038440483c058380a83404830b4054bd04403834bc56805d6006a5008950bb05c038580385405850b80440483c0383403a4cb445805c5004b40069400884005c5e05b5e05b5605b4e03a4d04a4903a4504a41b9239b8235b445805c50069400884005a5c069280882805b4f05b4705b4305a4f05a4b05a4705a43b623fb523bb3237b223305b4f05b4704a4f04a4b04a4704a4304a3b04a3705b4f05b4703a4f03a4b03a4703a4303a3b03a3705c5f05c5705b5f05b5b05b5705b53be34bba3470585f0585e0585d0584d0584b0584a05847b704605845b10440583f0483e0583db003c0583b0383a058370383605835af03405833048320582d0581d06a58089580586c078640385c06858ad0540385006a38089380484c038440483c06838ab0340483003844a946ca6350a806c0386803864068600585c078540483c038340483ca5034a5354a64640483c06838a403404830ac35faa35ba7357a33530685f0585e0685b0685a06857078560685305852068450683f0483e0683b0383a068370383606833048320682d0681d06a48089489a06c0786405848 14 16383 6 63 11 2047 20 1048575
def cc_71_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3093e226c444a489011202144404980030001fe0bc0f7782ef01cc4b8c37102e105ac5aedb4f3a9a112a2a3c643908214f2495642498355042a0021 0x6a600896007864940440cb5006a60089600686806860078544803c1e03406a60089602906c0386803864048604703c0383406d6e06d6d0cc6ddf4650cc5dde4550cb6ddd3650cb5d0db59dc3550cb5105a6206a6006a4a06a3205962089600894a089320686a06869068680c8660586206861058600c85606855078540684a980464503e0683a1d03606832da45e05c5d05b5e05b4ed925dcf25503a4d03a4505c5905b5e05b4e03a5d04a5903a5504a5105a4dd424504a3c04a50d645e05c5dd535dcf35505b4dd434505a5e05a5d05a4e04a4905a4204a4104a40d223acd23604a40d236404b5803b5405a6cd126405a5c04a580aa5404a50bd45c069500885005b5c05b4005c6ccf46403c5cce45803c5405c50cd26404a5803a54069400884005c5f05c5e05c5d05b5f05b5d05b57d835505b4f05b4d05b47d734505a5f05a5d05a5b05a57d325505a5305a4f03a4d05a4b04a4905a4703a4505a4304a41d023bcc23707c5f07c5707b5f07b5b07b5707b5309b4b09b4706a5206a4a079520894a0685707856068550684b0684a06847098460683f0483e0683b0383a068370383606833048320682d0681d06a50089500585c9004406a50089500586c068580685006a600896006868068600585c9704406a58089580385c048580c854038504403c0383406a58089580586c068580685006d600db5006a600896006868068600585c4303c1c03406d6e06d6dc946d9e465c845dc7455c636d0db69283650db61c535dc435506a5206a5006a4a06a3208952089500894a089320c86e0686d0586c0c85e0685a06859068580685206851068500684a960464203e0683a1b0360683207c5e0cc5d09b5d07b5509b4d09b4504a5904a5107a4607a450993a0983a07b4f07b4707a4f07a4b07a4707a4309a3b09a370694f0794e0694d0593b0693a06937099360692f0592b06927059230983a07b4f07b4707a4f07a4b07a4707a4309a3b09a370993a0784f0784e0884d0583b0883a08837098360882f0582b088270582306c5f06c5e06c5d07b5f09b5d07b5707b5507b4f09b4d07b4707b4507a5f03a5d07a5b04a5907a5703a5507a5304a5107a4fc224d07a4b07a4707a4507a4309a3b09a3707942c11400993a07842c00400983a 15 32767 6 63 11 2047 20 1048575
def cc_71_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe9038c6e303746db0b489d107440d007286b84a992868204580060007e09d0a710dc406921611464918042110804008f433c04b100698006 0x6a5808958129540986406858fe05406a3808938129340a84406838fc0340785403834fa46cf835006a601296c0896003868038640785403834f7034f7354f846406a300493c0493006838f60340fa3e06a320595e059520d93e089320692d0692a0692608925129240685d0685a078560685509854068450682a0ea5e06a520c95e089520493e049320692d0692a069260892512924068450683d0383a03836068350a8340382afd35ffb35bf9357f5353f4252f32320895f0c95e0895b0895708953089520893f0d93e0893b0893708933089320892d0885f0685b0885a088570985606853088450883f0683b0883a088370a8360683306a500596c0595c049500a8340385c03a5ce7034f036c04b6006a60ef16c049600c95ce6144ee06c068600a83404a40e5144e4134eb13ae51360684d068450682d068250681d0681506a4aec24604a3e04a320595e059520894ae31460692d0692a0692608925ea1240685d068550683d068350ea5e06a5204a3e04a320c95e089520692d0692a069260892511924068450683d0383a03836068350a8340381a04b5004a50e705c0a82405a400493005c50e5144e41340b93405c5e05c52e635604b4e04a39e3152e214a049220884d08845088350882d0382a03826088250a824f145fed4570db5f04b5b0db5704b5304b4b0db47e9252e824a04a320895f0c95e0495b0895704953089520494b0894a08947e11460892d0885f0685b08857068530684b088470483f0883d0683b0383a088370383608835140340681b0381a06a600896006868068600785499044 14 16383 6 63 11 2047 20 1048575
def cc_71_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf403cc1ed1b360c8171c1c703142bb2aec0b712d81a6420267b15e817a01e026e29712590d64051210114000f043b04ec03908d832640026 0x8f1aa47d1900947804a300449801a0e23a0692435f911adc80d5e386a606a5f0752f01a96c0d4ae06a530352901a8fc1f47c06a3b0351b81a8cc0d4650b1527409901a4a80d0be0685b0342d01a15c130ac068530342281a0fc0d0760683a0341b82a0d80d06605a6c02d2e012940112a00a83401c2e00e9722a2691936c025b04609b0094c00ea5c8a1220225822e0d8068600541a012d40094a11505c0541203e4d00b8bc05c528a1ab012d38094730a152898a50124880d09a068450341a81a0b407054038260341282a092348bf1645707daf812d6c1f6ae04b53025a583ed1c0d4be0ea5e0252d81a95c094a606a520252581a9280d48f12246838a93cc528092640692a0342f81a16c0d0ae068530342581a11c0907e0683d0341d80e0e80d06e038360341a8540d00d0560382a03518012530092780493004c3201e1300f8b10603487ab40175800d4a10e15c02ca84145101b278098648682e01a1400b4bc05a5207d1f01a8c81b27c089320349681a4a80d24c0892508c9201a1740d0b4078560342a8261500d08a0681a02e2840c512042690913a8189b01a1340d08a0682d0341281a0740d02a05a5e02d2901a92a1448c0894a808a30124f8092640692d0349501a4981124b081240342e81a1540d07a0683502e28012d00130a90604c05c9a016d000924004a40818a24084d00b6bc05b4e025248129060a46a05952820a5404488110ba0785a03c2b022154130a80884d044228220d40b8be0cc5702daf832d6c196ae05b53881a5c30d1c0b4a50b24a8391901652c1129408947800a30224fc1b27c0593b0449b8164cc112640892d02c2f8221740d0b60785a0442b81e158110aac00540342582211c1107e0683b0441b81a0cc0d0360781a 14 16383 6 63 11 2047 21 2097151
def cc_71_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902d05b402b08a716981a1167c29e067809d0650994023c565a98055f057c05d094ca53013c44e04f90189860012184800c182820124001 0x13505c01c2a15c110090793e034066284f01b0070c8cd05c03c2a4d013007088550349c8a800e160070a85104401c1a140112724a00385801c2a13c1100706806c5c025a600e1500b68005c5e03e2d01f1580b8a53525a9a12b012926582a50d052990360261904a0b8048440241e0335ba82ad53f566066b103717a7a6d53b36606da4cac98a744a406a5007d1943058a702a40895006c993301b8130d4098665d0314dc17a6c0bb3305c01c2d01a164070b0038561202a80e152620a4068510342826c1149c0880483e2581e8c00f007074038361001a80e0d00906404a4c0251e0128c0112600986403c2601f162542692e56802eb04b49700b4a12924407d1e022540130c92c05c0342801714009680098549502603a4d00b6bc05b4e025248129065246a05952940a53b04880d0ba0685a03c2b01a154130a80684d0342281a0d40b8be0ec5702daf83ad6c1d6ae05b53979a5cacd1c0b49606a4a03523c9c9180d47e0fa3e02d1d81a8dc0b46606a3202ca93d0529d22640692a02c2f81a1740d0b60685a0342b81e1580d0aac10540342581a11c0d07e0683b0341b81a0cc0d0560682a0352c046950112b0098640342c4941500d47011a340449c02a1100d0712303403c2a00e0d2428d91f35008d3601a980112c00386801c3201e150070691e034 14 16383 6 63 11 2047 21 2097151
def cc_71_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0b282c80b182c6030c3ab62a03a8029c19f227819c0a7009c027009c0250894024c17e554eb53013074c0108a410466818042cd0b0000b 0x2a20995f04401c2a53c0d0070a94e034a8926012902b40880483ca801a578d78196ba0cb4aab9a357494a3e49404a32ae0a93e0528092655b05e01c2d00e15ab20a4a604a370230120f81907a0483c0641d0320daa606b4d03402419558130d80886a034ab12a55cd900d4a008950aa82e01a160d60a806850348220120f2a68c80483ca892754090a984746c236a78a14784ea9c084f703aa61aa032d74196b40cb5606daad34d50074bc06a5a0352b00e94a964946b2460251f00e8e80746c04a3202ca947452809264058527b0250120c8198da0cc6a06633037196b08c80cb6e065b6832d6aa86ac0db4e065a681698a384b404a420251901a8c00b2c4f515a024a10124c8112600586e03c3501e1980b0c4a305a3402b0121380709403846024210120f81907a0483c0641d01a0e40d0700c836a901ad280d0090640683102418032d42900d8038646902e01e150090780a834035300225828c0d80686803c3201a181a20b8078540241e02a0d0090780dc6aa3a33037154196dc0db6aa29b3032d881b6ab2f262025210128c80d46110162024a10124c811260d006e04c350261997c0c40484e06c2681213007094038461082282a110090840483e06c1e8120f015074068390341c02a0da8806a0a8340241901a0c40906003b589713001a9221e2c00894803c342f0180b20a80784c034245081100d0803303c01c1a01a980112c14006c01c3400e1900d0c0cf05c03c2a1601106407803834 14 16383 6 63 11 2047 21 2097151
def cc_71_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x93d52702442c6498c03180230041926b60cb2d844b0416080af48ff81c8d358e6a04c4417062d0454189c3134126804d009a00fce1f02371c01b8000 0xcc6e0662f61cdb41b6d33f36506db0df0d76d86ab862620353003a94a2c46584162044b0032549da2658306ec1036e041b00f0d4068690343401e1993c0ca07864bf83101a1840d0c00585e6f82eb601700f0b4078566382a81e1500b0a49d0453f0220e40f8150740a836070195f41b00f0c80385cbc82a1ec1100d4d0089680543601a1a0f80c80686002c2e026150f40880385c0262f01b1680d8ac04c52065aede4d56f069a7c3450652d0329580749a04a4901d228129040b2a52513a02c293f80e819adc0cd6d06636df1194198bb7b455065b5036da4196cc0cb61065ab5d4d540b4c40ca5a0352c4909281f46405962064ad022561fa2940d93202c370321b40b0d80786a03c33314195840c80586201c2f032174070b80c85a0342c81a160190ad7a055bb82a00e1480d0a203850560251e41180907c0383a01c1b0120c8196a006a60044b00a41b0070d003864034300161700f0a80483c01c1a01a960112b00985c0342c1dc1500d0a0760440241e02a0d0090780db5d06daa836d2a7c68c05a5e01d2d00e9580b4a57224a3b9230128f80747403a360251948c52809264fc04a024190331b81b8da0dc650663103716a7a8ad7536606db2836d6ae86ac0cb4e065a683a98a444b404a4206d1d01a8e0192c4fb15a024a10364e8112700586e03c3501e1980b0c4aa05a3a82b0121381b09a0484c01c2500e1184608a16044024210120f81b07a0483c06c1d01a0e40d0700d836b981adc40d009064068310241801a94242490089507d0a43541b00f0c87405c0342c0261500d0a0a90481c01e00e0d0196a16506c01c32016170130a83703c01c1a0129401b6c16d06c03c32590170070a8710441b01e00e0d2ba6a16a16001c3400e1900f0a80383403c2a00e0d2b86a16a26001c3400e1900f0a803834036b60131700b8a003a5c0252856c900070c804c5d02e2c8131540b8a27435db31aad94d36c868a03a5d0252c80e954094a34823a9e11b568902b26a02906c02c2e012152c40880483c01c1a0375b81badb6f46d9fa32db9176d88aa0cb6e065b6832d781b6b20cb5206da8d60d428e6953b346b593101a9801d4a52024a07d195a4588112c00c9527c8a50364cad00dd6706db183600e1a80d0d20386801c330a0194070c9610620343081a1800b0bcdd05d6982e01e1680f0acc405503c2a0161494e094700460241f1300f4680780383a01c1b0880d40706804832 15 32767 6 63 11 2047 21 2097151
def cc_71_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x86010c01f29be017810f001da1ba447012dd0db80b0d95f0abe016c427983ec25d80ba014ca29022aa0520870d0b8a160422283c2070205240a00005 0x2daf012d640b6a404b51025a8016d3b4269205b42d01a0e7c978094b39e252025288129401549a0aa45ce82902a0a9cc02404b4003eb40175800d4b00c95c034ac0325500d2a19b144034a000e101ca02005b50025a0012901c802007d6802eb001a943322b805958cc0aa0165432e288e30200352802e511c404006a58d622f81717b548b607c5ad3a2b81f15b448a605c52ce1ab012d38154be04a5b0552b81294c094739a15bcb0a9e5452c0d29394143034a082a4ac092460a82a7080901a9600b2b80695804caa016543226d804b600353402e5b00d2d007964034b0022183248bf9045706daf812d6c1b6ae04b53025a5836d1c0d4b406a4a0251901a57c0b2bc0695b034ad01a55c0f2ac0695302ca901a52c0d2940694705ca30124b4158be0ac5701daf80ed6c076ae03b5301da580ed1c174b60ba530552580e8ec074660395f01cad80e55c072a60394b01ca380e4bc1725c0392301c9101217c090b6048570242981212c0909404847054230120bc09047e845feda2bf64d7c096b7d8357025a9812d2fac68fd425be7929f3092c1b47604a33c709d38048b920bfc305e0242df0816b7c0afbd05602429ee414809097b804ad7023e4c1181705f8f02e0241180808b1c03a06a50044a80161b0130c98c05c01c2c00e1500d0a03c03c01c1a016170198cc0cc56065b6db8d94196ba0db59c59aa832d440b4c405a52035284688c80b2c405952044a83c44c80b0dc0c86d02c3601e1a80f0ccc806504c320161880b0bc0c85d02c2e0261680d0b20685804c2b628154130a805852034288161407607c0a83a0541b0480c8074b806a688c9180225a1e02600386c03434620190070c0d905c03c2a2081100707010030c28b001a1a00f0c807854408222001130a4c00786803c3201e150fe08806d6c02dae01e1900b8b203a5d0252c80e954094a37d24db6922c5c489dc0449f06c02c2e016113000780a834 15 32767 6 63 11 2047 21 2097151
def cc_71_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd472dddac2e7108d3dae2506d3434d0124441210403f08e853904d051f547811a10641141450012082c70b002c0090824001200400100001 0x26b70135b7828dbb5465e022eefd154076da04b59025a882e9a4174c20493a0449103a1b8090da0586c0742f012168090b20485802429012144090a00484ad782302e0b8090440481d0262f813178098ba07b5f04dae81ed5c0f6aa07b4f04da681ed1c0f68a07a5f01d2e81e93c0949604a49025218129040947609a3703cad81a5640f2a60695103ca581e50c132760d92b024918171780b6bc05b56025a70129240947204a35034a481a504172720881202da7816d1c0b68604a4f0252581291c0947604a370251981652c0b2860b93b05c998124ac092460881202da7816d1c0949e04a4b025238128ec0946e0594f02ca581650c0d27606937024978124ac0924605c5f02e2b812d7c096b604b57025a5812d1c0b4b605a5305d258128ec09466089220242f816178090ba0484d024258121280908fbc04602422eec1100907e0483e0241e8120bc0d05c0482ddd01601209409046048220240e812d7c096b604b57025a982e96c174a604a3b025198124e8112440485f02c2f01216c090b40485703c2b01214c090a4048450241f8120f80907a0482f0341701208c090440481dd983601e1900909003b6c0853000e5836c0d804c60025b0022580090d004860d902e6c01501503804b50025286cd1a00b8c007c54d91b26b4d50096a005c6c03e2c03b143526d9b0354076b76dd5ab6aacc0ed62da233013178096920ba5905d288124e811245b106e024356bc198090c4048490242402e0b8090440481d0540e012943568d005c6003e2a6b4d534c6a9ab56c03eb26851900b6b804b4803e2c6951400b8d807c58d22286a4db0154d9a816004430698d734a2a005d6cd22b26811900f6b804b440251c68c4e01107004c5c 14 16383 6 63 11 2047 21 2097151
def cc_71_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc70b8e0314257ebaa17396e33044c67eacf719b0fb6006792ce058e3aa9d5500a31d08f9f863c8a5d70ba0154825944b00883899e05b609080c18006 0x13164074aa06959034a8bbc04b6c0d80585c02c227740b01d8dc0ec5ef39b700edb7ca6d804b6901db2f90d88096c204b60055ae82ad54214d210a61f08b102258015274ed122f003777c1b7bc0d80786a024348121a00f0cdb506503c32770188090c20486002c2f72c1778e0b80785a03c2b6fc1540f0a805852da022e701132005c0e0220540e813168156ba0ab55055a682ad14074b203a51034a481a504070540d812026b700f5b4158da0ac6501e2e82b154096d403b6901db300ed84076ac03b5506d2c80e944072740d9220243501e198090c4038560242af68150090940a84606c170120880703a03d6e026b682b1b4078ca0ac5d0562a80edb8076da03b5e01dac812d48076a204b50025a500ed18074d20da6101d1c8128c4072740d92201c370121b41d0d80585e0242d012148090940a84606c170120880703bc506c03c3201e13009090128440242000f5bbaead403d66076b100f178096d403b6601da480e9641b4a20393a06c917101b8090d4098660243100e178090ba1285c06c170120880703a0985c0242c032150090a19b0440341603ad88216b410a5aea92b0129380749403a460252103a8f4172940586e03c3501e1980b0c40b85acd02b02e0f40d0780682e05c1681a0b01705404829024140320981704a0c82403411012084090400b81d01dae012d40112a0ec120e982e012163300a804850cb8223ac0801d4b40495ae88a5660518072740b83a7501003ada81d4b5d22560252700e9280748c04a420751e82e529d22600586e03c3501e1980b0c40b85acb02b0160b81705a0582c05c150120a4090500e82605c12f400900b044048210241002e0779c0d80486803c32012180190b80785403416042da8156940ea6e085357349981d4c404a4e01d2500e918094840a94a740980321b8130d40986605c3102e0f40d0780682e05c1681a0b01705404829024140420981704a1182403411012084090400a81d025b0022580090d00486003c2a6c8110076d804b60044b001e1935a08804d6e026b683b1b7968ca0ec5de522a812da4096c203b5505d2c82e9440927408922024350121a4090d00e86602431012184090c00e8560242a81e15009095b104605c170120880903bc845e02e2e816d780b69c04a590252880e9141902404c5902daf016d38074ba04a5901d2a8129440d2b206951064097151a00b8c003c5c0962c00f1500b8a003a540262f813178098ba05b5f02dae816d5f8e6aa05b4f02da6816d1f8c68a04a5b0252c81695c094a604a5102d2380e91409477c423702cad81654c0b2960694902ca1816504192760c92b024918320480f8be07c57025af812d5c096a604b4b025a381e96c0f4a609a4b0251d8128cc090ae078560242a81212c090940484704c230120fc0907c0483d0241781a0b809046048220240e816173520880586c0242c012140096c008960024340121800b0b9b0044 15 32767 6 63 11 2047 21 2097151
def cc_71_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe389a97b424609fbe8b5f7a7b14c8b8bb6fb71bee311b55b2a7114c0a806452c8610fe399d823c0460447187460e8014241c303020582041c0410002 0x985c00e1600c85400e1400eb62042d6810a5a7f895804a4e00e92803a460129080ea3d02e5680b9420161b80786a01e1980586202e169f105601a0b80b82d01a0b00b82a00e0a4038280320980b8250320900682200e0840382002e07403b5c012d400895803e1700385803e150038507c01100eb6a03a969fc25601293803a4a00e91804a4203a8f40b95a02e5080b92a0224a00586e01e1a8078660161880b85a7bc1580582e02e0b40582c02e0a80382900e0a00e82602e0940f8240160880382100e0800b81d0225800f86c00e1a00786400e18010b6a00ed280ea6e0429a9fa26603a98804a4e00e92803a460129080a9420321b80986a0261980a86200e0c40683001a0b80a82d01a0b00a82a00e0a4038280420980a82503e0900682200e0840382002a07403b5f02ad6c03b5702ad4c0ba5b02e94c03a3b02a8cc0895f00e56c0895a02255c0995600e54c089450224bc0b92e00e48c0892202217c0885b02215c088530220fc0483e0220f4038370220d4088330120c80882f02208c0881b01206803c59016d7805b4e00e97404a5900e95404a5100e93403a4501a5640695100f17c03c5e00f17405b5f016d5c05b4f016d3405b477dcd1403a5f00e97405a5b00e95c03a5501692c04a4902a8ec03a3701656c0595301652c0694901650c059410324ec0392b03248c07c5f01f15c03b5f00ed6c03b5300ed2c03b4701e96c07a5302692c03a3b00e8cc0894a00e15c0785600e1540384b00e128038470261180383700e0d80383500e0bc0682e00e08c0382200e07403c5f00f17803c5d01ed7c09b5d01ed5c07b5501ed3c07b4701e94c04a5100e93c03a4d00e91c03a4501e90c09a3b00e8dc0795b01a5640795301a5440794b01e50c0993b00e4ac0f9230260e805c5f01715c03b5b00ed5c03b5300ed2c03b4701696c05a5302a92c03a3b00e8cc0385f0161780385d00e12c0384a00e11c0a84600e0dc0383600e0d40382f01a0b80382300e0880381d00ed7c03b5b00ed5c03b5302e96c0ba5300e8ec03a3300e17c0585e00e16c0385a00e15c0785600e14c0385200e1140383700e0d80383500e0bc0682e00e08c0382200e0740a95c01a5600c95401a54003b4002a5700595803e550059507c05100881802b17c05c5e02b16c07c5a02b15c07c5602b14c05c5200ed3803a5f02a96c03a5702a94c03a357c456def15302a52c0694902a50c0694100e4ac0a923016570069580265500595000edb00db6001a9800b96c01a5a00796401a581ed45f7b115c03b5f036d6c03b57036d4c0ab4b00ed1c03a3a01a57c0595e01a56c0695a01a55c0795601a54c0595201a52c0694a01a51c0b94600e4b40b84a02e0ca0245f7fd15c03b5f03ed6c03b5703ed4c0ab4b00ed1dfd25b7ec94df924b00e8ec0fa337e05298e13203e17df605e00e16df505a03e15df405600e14df305200e12df204a02a11dee04602e0bdeb02e00e08c2c0226380740585c03b1980ec5602adb40ab6500ed7404b5900ed5404b510429640ea5102a4e8f11220161b80e86d0161b00786a01e199c0065026190058620161780e85d0161700985a01216404858026159e905502615005852012144048506480b81202202a07404d6c78c5800786801e1900784467c0d0039523c0488038567981540784a01e1199102e0400880381d00edb1e21600121a00786401e1519e04401e1100381401e051e336c788d800786801e19007854674110078140135b005b5c00e58007864 15 32767 6 63 11 2047 22 4194303
def cc_71_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x83687f5075e66e5e669f5f1e575f4ee248994259410541003f47399732db2c992b452b40298723d72285214521401f871f801e0618d5111f099e08c308810022 0x9d6e0275b409c6e87d1b009b6e02adb409b5e026d6409b5202ad461d3500269a410a6100e5a80896801e5680393a3e44880986e04a1b41286c00e1a80886900e1a00386602619403864026188088610221800585e01e168078560161480483e00e0e8038360120ca0702e29c08809c5e026d780eb5d00e5680e93a3e04880985e00e168038560261480483e03a0e80e8360120ca0602e2980880ac6d0271a809c6602b1961d46402adb80ab6d026d3809b4d0428e40ea310265a80a94a03a4e8089383d44880586e01e1a8078660161880484e00e128038460121080483e03a0f40483c03a0e8088390220e00e83604a0d4128340120c8088310120c20502e28c08809b6203e93809a4a02a91809a420268f40796a02e528069220224800586e01e1a8078660161880d84e02e12a0e04602e1080682e0260b40682c0260a8088290220a00982602e0940c82401a0880882101a08009b6a03e9380aa4a02a9180ea420268f40996a02e528f413002e4a8089280161b80786a01e198058620361380b84a8301180b8420160b80b82d0160b00b82a0220a40882803a0980b82504a090058220220840582002ad080ea6e0269a809a6602a9880aa3d02e5a80394a00e488089200321b80b86a8501980b8620121380384a00e1180484200e0b80a82d00e0b00a82a0220a40882802a0980b825036090038220220840382002ad280ea6e0269a809a6603a9880aa3d02e5a80a94a3cc4c00b92a0224a00c86e02e1aa1206602e1880484e00e128038460121080482e02e0b40482c02e0a8088290220a00f82602e094128240120880882101208009b5f01ed6c07b57026d4c07a5b02694c0ba3b02e8cc0895f0165780895d01e55c0895502254c059520224fc0893b0224dc089330224bc089230221140883f01e0ec0883a0220dc0a83601e0cc0882f02e0b8078230220880881f01607405c5f01717805c5d01697c05a5b01695c05a5301693c03a4d01692c04a4901691c03a4501690c04a4101656c0595301652c0694901650c059410324ac0c9230161680c81201ed7c07b5b01ed5c07b5301e96c07a5302e8ec0ba3301e15c0785601e1540784501e0fc0483e01e0ec0383a01e0dc0383601e0cc0483201e0bc0682e01e08c0682201e07406a600365b00396801e5900396084c5b00496801e5900496003a5700795402206007c5f01f17807c5d01e97c03a5d01e96c04a5901e95c03a5501e94c04a5101e93c07a4b01e91c07a4301e56c0695901e54c0695101e52c079438504ae12123016d7c05b5b016d5c05b5301696c05a5302e8ec0ba330165680892201617c0585e016174058450160fc0483e0160ec0383a0160dc038360160cc048320160bc0682e01608c0582201607404b5f012d6c04b57012d4c04a5f01697804a5b01296804a5701e95804a5301294804a3f0128f804a3d03656c0d9530124ec049330124ac0692901248c049210120e80d81201a9000c94c00e5200394401a5020d14c00e520039440165000f93c00e4d00881800ed7c03b5e00ed6c07b5a00ed5c03b5600ed4c05b5200e97c03a5b00e95c03a5300e8fc03a3e00e8f60e15b83054c0393b00e4e40393301a4c40392b00e48c0395c01a5600b95400e540088580124f00693802e4d0049300220e20846c818d4006a6002e5b00396800e5900696081919006a380124f00693802e4d004930828d7e0935b81cd5e0535301a57c0595e01a56c0695a01a55c0795601a54c0595201a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b62135f880d6e1e357870d4e1b25b86894e1923b8608ce1715a7e04e8f212204a17e1605e02216e1505a04a15e1105602214e1005204a0fe0f03e0220edf203a04a0de0b0360220cdb803202e0be0402e02208ca202203b1980ec5600edb403b6500ed7404b5900ed5404b510429640ea5102a4c80586e01e1a8078660161880585e02a1740585c0261680385900e1600985602a154098540161480385100e141ed02e02a0880a81d00edb00786801e19003d6c03b1b80ec5e02adb803b6d00edb004b6900ed9601362012d840fb6000ed7403b550429a410a6102a4ca0006e02a1b40f86c01e1a80386900e1a00786602a1940786402a1880386100e1800585e01e16807856016149ec02e02a0880a81d 16 65535 6 63 11 2047 22 4194303
def cc_71_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb48d6416c805882b0835c1680e50009c8f390262449ca84bd070a0e040c48006fa19f403e417a0ad87176ead855b00ae212cc1d612ac03094172800b 0x5d60022540058580161423b04400e0d007d680175800895000e1523a04401714004b400171423c35c012d423b34400e9523a2440171b805c6203f16a3e456016d980fb5a8f4d5805b4e016d340ba3902e8c40596a0224880585a8e41580584a0161240584803e118048420161040484003e0d80583500e0d00b82e0160880581d8dcdb004b6004a9b004a6800e99004a6000e95005c5e01714804b4e00e95a3524e01293404a3903604805c5e00f16803c5601714804b4e01292404a3901a5240694103604805c5f8d915c04b5f016d7804b57012d4c04b52012d2c04b4a012d1e3434601295c03a5601292c04a4a01291e332460128fc04a3e0128f40c95b01654c0d94b0124ec049330124ac0692901248c0492103604a2c0540120f007d68042940079508c01700484c0160e0058300175800895000e160058508ac1100483c016d0004b588b0d2003a5c03e9422b2440171aa3145a8bd15805b6e016d8a2e35a8b4d5805b4e016d340ba4902e9040596a0224880585a8a81580f84e0161340484c03e0f80383a0160e4038380160c8058310160c00b82e0160880581d01717c0ac5700ed6c04b5a00ed2c0ab4a00ed1c03b4600e97c03a5e00e96c03a5301694803a4b02a92803a4700e91803a3f00e8f803a3d03256c0595302a52c0393b00e4e40393301a4c40392b00e48c06a380124f00693802a4d0049308995a005d6001a9600b95c00e5600395401a5400885001717c0cc57016d7c0cb5b032d5c05b5389cd2e2534701694806a4a01a8e80694b01a5280694702e5180693f0124f80693b00e4e80693700e4d8069330124c80592d01717c05c57016d7c05b5b016d5c05b53026d2c09b4701696c05a5302692c0ba3b02e8cc0794b01e51c0793f01e4ec0793701e4cc0792f02e4b80792301e4880584b016128058470261180583f0160ec058370160cc0582f01608c05c5f9dd15c05b5f9d4d6e74357016d4e7234b994d1c0ca5b01694e6224b9808ee5b23388c568ff12201612e1004a96011e3f0468e00fe3203e0160edf303a8a40de280360160cdb903202e0be2402e01608cae02288c0740ed6e02b5b409b6a02ada409b6602ad8409b56026d5410a5902a9440996a02a5680895800e4e8fd1220161b80786a01e1980586200e1780a85d00e1700a85a0221640885802a1581285504a15003852022144038500120f80383a00e0d8048328280b8ac0220271b80ac6d02719409c62026d9809b6503ad3809b4d0428e409a3101e5a80a94a0264e8089383ec4880586e01e1a8078660161880484e00e128038460121080483e0260f40483c0260e8088390220e00983604a0d4128340120c8088310120c20902e2a80880795a0265280393a3e84880785a01e1580384a00e0e8038368200b8a9022 15 32767 6 63 11 2047 22 4194303
def cc_71_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xac4d58690f0fd841be219eac45610ae916c4a875402a01484a404a424852409204902480da66633209884a505202619110652019 0x7d68017580089504284825f05c01616242054016142410444240800fa3a01256a5d14a9085180393a02e1690802003ed2805a6e01e9a807a660169880fa5a9789580fa3d02e5a90713002e16a400560121380384a00e118048420120b80b82d0120b00b82a0160a40582803e0980b825970090048220160840482002e074048488f00f00383401758005c50022540058580161423b03c8ac0d00981c0171b805c5e968d740fb598bcd540fb51964d140ba5902e9440596a022488058490161223903e0160ea2a0360160c80b82e0160880581d02607004b5c016d225625800e9524b2449488d25635c012d4003a548e891003a4c94490009d680131722c35c00e932502409505400885094893251140012d6250354928d1005a6c00e97005a4493c4a008828016d7005c5e93516405c5293114405c50012d3805b49012d0805b41012d0009a5a02695a4b23e0128e64a2320128c40985a9241090501201a9400b94441008006a5800ed0003b5c012d4006a5803657003958036550039509145100394001e1010301001714004b400128c10201000ed7004b5001a9424315c012562421540125424114440408005b5e016d3805a5f02696c09a5701694e5724f00e9365524b0129265324700e9164e2430129064823502656c0595391c52c0694991850c069419104ae4012302616900012 13 8191 5 31 11 2047 22 4194303
def cc_71_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3b76b72ce25807a431288244343168096e66d8d0314151469c1938024c9468c8b09140a0c740847f08f429e803b084bac960110712be1f1800f8000 0x2717c07c57012d7c04b5b012d6804b5701ed5804b4b012d1c04a5f00e97804a4b01292804a479fc91804a3f0128f804a3d01e56c0d95303652c0493b0124cc0492b01a4a40492301248409c5f01f15c03b53012d4803b4b02ad2803b4700ed1803a5b01e96803a5700e95803a5300e92c03a4700e8fc03a3e00e8f40795b03a54c0a94b00e4ec0393900e4cc0693100e4ac0392302a1280493c01a4e00a9340124c007d6803358006a5002e5700395800e5500695002717c07c57032d7c07b5b01ed5c0cb539f0d2e7b34701a9680694b01a5280694702e5180693f0124f80693b00e4e80693700e4d8069330124c80692d02e1480b84a02717c07c5703ad7c07b5b01ed5c0eb53a34d2e8a34701e96c0ea53a2092e8623ba108ce2315285c5280784b85412809847a001180e83f9f80f80783b7d40e80e8379f40d8078337080c80b82f9e80b80782332808a2301d00e1b00486804a190038608dc0f0038340171b805c5e9e0db407b6901ed940fb61016d7407b5501e9a40ca610165680c92201e1b80586d04a1b23603e0160e80a8360160c80c82e0160880581d016d7805b52026d2809b4602692809a4600e8e80692901a4840585a03204805c6e0171b407c6501718809c5a02715805b6601ed9407b5a026d5805b4e016d340ca3901e8c40596a0324880585a0261580384a00e1180484201e0d8058359d80d00c82e0160880581d01f5b805d6d0271b407c6501717407c55016db805b6d016d7807b59016d4805b51016d4009b4a026d1807a6903298407a590169440595a0324880786e0161b40f86c016128098460120f80383a0120c80c82e0160880581d0120f009c6a0271980fc55016db807b6a01ed9805b6203ed5410a3903e8c40996a4404880484e03e1340484c00e128038468b81140a8440121080483e03e0f40483c02a0e8058390160e00a8369cc0d40a8340120c8058310120c22702e2f80880981d0171b26d16000e1a0038649341500383401e5090f12201e11a7004500e0e8038368980b8bc02201e07407c6c9b05800386800e1924c05400e0d00393400e050038149b55a26c56000e560039549245100393400e05005c5c012d300795000e15003c560129240694901a5050e0128c0170048440120f26702c0175b807d6a9c55a66f56801f59805d629b958405d6003f17809b6a026d980fb4904296410a510265aa6b1520225410c1229a817a6905d9a01700385a0161640385800e15a2f05500e1526605201614405850964116480440120fa3e03d8d00f00383a00e0da2d03500e0d0048328940b8ba0220260766404c00e120038440161000d83c00e0d00682c026da810b4a0169b807a6a01e99805a6203e93810a4a98c9180fa420265a90b1300361380a84a02a1180b84202e0f40683c01a0b80b82d01a0b00b82a0160a4058280420980b82504609006822016084058200260740a85c0161600d8540161424504401a0b010b5a03ed0805a6e01e9a807a6601698810a5a9849580fa3d02e5a80b85a9101580484e00e128038460121080b83d01a0f00382e02e0b40382c02e0a8058290160a00d82602e0940d82400e0880582100e0800b81d 15 32767 6 63 11 2047 22 4194303
def cc_71_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd817322e605cc0b9037202e4057d3ae075b0684cc8618e0b1c022843f186e40be79761ae814c449314eaf1c4429bc4b2058f8a041382211816b000b 0x5d6ca7d5929b46401ed7004b440128e006938a780e004c5c016d7804b59016d4804b51012d4005b4ea70d2405b42a6cd069a25e0129669925201294404a5002a9340aa45a605480a92a4500440895044c4800f844022562a745f01717aa545b01f16aa245701f15a9d45301714a97356012d380aa5f01296c0aa5701294c04a3902a4aa8505b97814e9604b022126950430221040a82b01208d1201102b17c0ac5700ed7c03b5b00ed5c03b5300ed2c03b4700e97c03a5b00e95c03a5300e92c03a4701257c0495b01255c0495301252c0494a01251c0a94603e16c0f85302a12c0383b00e0cc0382b0360a40382300e0840481b01204c089580161700885802615005850a44db004b6001a9800896803e1b00786801e19008860a4917e9045703ed7c04b5b03ed5c04b53012d2c0fb470225680894a0124c80885f0161780885b01e1680885701e158088530161480884b0221280884703e1180481db6517ecc457b28d7c04b5bb24d5c04b53012d2ec7347a4c8eac415faf85780495baf456ab9157ae055804953ad05480494bacc52aa9147a5051a9312da1016e5b05386012c0f83b0120cd1102103e06e8f01901204c0201101f1a807c6603f15405b6e01eda807b66016d880fb550428e40fa310265880484e00e128038460121080483e0260f40483c0260e80783901e0e00a8360260d40a8340120c8078310120c27c02e0260880981d01f1b00386800e19007c5c0175b807d6a0275a407d6801f59805d62a315840ed6003f17807b6a01ed980fb4904296410a5102658a8b05e0261740e85c00e1680785900e16003856026154038540261480785101e1400483e00e0e8038360120ca7b02e0260880981d0225000e84c00e1200384401e10007b6a042d2805a6e01e9a807a660169880fa4e04292a8924603e908099620361380984a02a1180984201e0c40683001a0b80982d01a0b00982a01e0a4078280420980982503a0900682201e084068200260740a85c01e1600d85401e14010b5a03ed0805a6e01e9a807a6601698810a5aa1c9580fa3d02e5880b95a02e16a830560121380384a00e1180484200e0b80b82d00e0b00b82a01e0a4078280360980b8250360900382201e0840382002e07407d680175800895803a1700785803a15007850a081100fb4a0169b807a6a01e99805a6203e96a8525603e8f40b96202e5680b92a0224a00b85aa041580484e00e128038460121080482e02e0b40482c02e0a80782901e0a00f82602e0940e824012088078210120800b81d0265700395803655003950012d000995c0125600e9540125428214402206007b5601ed3809a5f01e96c07a5702694c09a4f00e93409a4b01292409a4700e91409a430129040795b02654c0994b01a5240994301a5068312ba0448c03c5e01f16807c5600f14804b4e01296807a5601292404a3901a52406941 15 32767 6 63 11 2047 22 4194303
def cc_71_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x86bcf26de013b43738ccb715cea8cb49a0843cc5111db220644008020e081c0036086228c01158a16542a0844408020b141600242010e02000400002 0x4c5f01317804c5d016d7c05b5d016d5ec2355016d3c05b4d016d1ec134501296c04a5901695c04a5301294405a4700e91404a3bafc8dc0585b01614c0584b022124058430161040e83b03a0ac0482303a04407c5f01f15c04b5f012d5c04b53012d2c04b4701255c079560125540494b012528049470265180493f0124f80493d0124b40785b01e14c0984b0120ec0483301206c0881901204c04811016572a41440165b00495801254004b6001a980049680125800595caac51004d6e0135b6bc46dac1196bb45dae915403b6d012d6404b510128e80c96e0125b40596c0325780495a01256404958012548049510125400494aaa85180492d02e1a40b86101a0840f81901204404c5f01317804c5d01ed7c09b5d01ed5c07b5501ed3c09b4d01ed1c07b4501e97c03a5d01e93c04a4b01292404a4301290404a3b0268dc0785b01e164078530221440784b01e10c0983b03e0ac0482301717805b5e016d5804b4e01292404a390128d4088490221040e83901a04405b4f016d1c05b4301293c04a4b01291c04a3b0128dc04a3301612c0584303a0ec0e8330120ac0482301a04405b4f016d1c04a4f01292c04a470128ec04a3701613c0584b01610c0883b0220dc0482f0120ac0482301717c05c57012d7c04b5b012d5c04b4b012d1c0495f0165780495d0125340494b01252804947adc51804945ad85100493f0124f80493d0124b40585b01614c0e84b0120ec0483301a0840481b01206808819ad40600481601204c04811012d7c04b5b012d5c04b530128e80495f0165780495b0125680495701e55804953012548049450124fc0493e0124f40492d03e16c0f8530120ec0483301a0840481b02206404813012046ae16c01e5900494800edb003a60ac45b00b86001318004b6001a98004968012582ad15caac5500a92c012d4004a50ab91a005c6001f152ad364aa0d5004b500171b007c58033142a436caacd500cd6eac95aab056603358aaf46601317804b490128eaac16e0125aaaa166012588049490125200492d02a4b00b85902e1440682103e06404811012942a646801718007c54aa0d52a1354a995b007d64a7119005b5c012d2007c58a8114005c6c01f1629f450a90db00aa6c01a582a3060a84d72a0050 15 32767 6 63 11 2047 22 4194303
def cc_71_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xae09551e7ac47608e02f98de633cc07512e419c4138416d0ed809ac134456880cd11455a5cb3e365c80ac310161d0c351432e0640089007280e00007 0x16170088580261500585000edb00db600225801086c01e1a007864022182de45fb7515c03b5f036d6c03b57036d4c0ab4b00ed1c10a4a0368c80393a02217c0585e02216c0785a02215c0785602214c0585202212c0884a02211c1084600e076ea45fb9d15c03b5f036d6c03b57036d4c0ab4b00ed1ee624aa4c8c80d95fb905780395bb8c5680d957b8855803953b845480394bb805280a947b7c51a9312da1816e6005386412c0383b0360cc0d81bb70064038130b00440595c0331980cc5602adb40ab6500ed7404b5900ed5404b5102a8e80596e0325b40596c01e5a807966aec594099640165880595e0325740595c0265680495901256009956b6855409954016548049510125400a92d02e1640b8514680869201904804404d6cb509800796801e59007944a684d003a5200e55ad715501e5280794600e4b519021a440641001100edb2d32600125a00796401e5529914401e5100392401e492d436cb4cd800696801e59007954a60510079240135b005b5c00e9800796401316403a5502216408851460046b116c01657005944b380600cc6e03317ad836e00edb6d636c012da403b65b54d8804b61012d800ab5d02ad56d226201a9800aa3ab445bad016db3c5b00796a0125a40496801e59ab016501e592cd1620125840496001657ac615db085700795a01e55aba15501e55005952abc5169714402a4b40b86902e18516021a400640e0110131680ab5d02ad540ab4d02ad1403a5900e9440392a0221240884103e04404d6e00f5b40ac6d02b19403c5d02b15404b6a00eda403b6600ed8403b5600ed5403a3a0125a80796601258803956012556cb1540125280a94600e4b40b85900e1440f82103e0640481100f5b804d6d02b1b403c6502b1740ac5500edb803b6d00ed7803b59012d4803b51012d4004b4a00ed1803a3a00e5b80496d0325b00595e012568049520125280a94600e4b40386902e184038390120c40f82103e06404811b005b00796401e530049480465100494000f5bac856a00f5980cd6200f17804b6a00ed9803b4900e8eabf16e0125a8099660125880395e0125741195c00e4b40385902e1440f82103e06404811012d8006a600125a00496001e552ad14400edb004b6001a98007964aa051004d6e0135b40cc6db191940cc5db1515404b69012d8403b550128e80496a0125a40496803259804962012584049600325580495501e5500494aab05180492d02e1640b85101a0840f819012046c345e01717405b5e016d3804a5901294403a4503a04404c59016d7805b4e00e97404a5900e95404a510221640885103a046c046801718003c5c04716003c5401714003a54 15 32767 6 63 11 2047 22 4194303
def cc_71_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e259b4b91688d5083e67b6275196ed96917625b5c195657550553c553c05207520050864b55439f3c1e3b433b0132a22a22274b209b199c129c0bdb05990016 0x9c6e02b1b409c6502718809b66026d940cb4e026d3407a6a02a92809a3a01a8e00596e01e5a8079660165880494e00e528039460125080493e0264f40493c0264e80693901a4e0099360464d4119340124c8069310124c00b8390260c522021bc4064aa01101e96809a4a00e8e80795a01e5580394a00e4e803936484086f00192a404409d6e0275b409c6ebf51b009b6e02adb409b5e026d6409b5202ad46fb35000e9a806a6801e96803a3a0265b81196d0465b00396a01a5a40396800e5980996500e5900996201a584069600165780795a01e558059520124f80393a00e4d8049320261a40b861480086ef01929c04409c5e026d780cb5d00e9680ca3a0265780395a00e558099520124f80c93a0324d80493247c086ee0192980440ac6d0271a809c6602b196fb46402adb80ab6d026d3809b4d0269a80aa4a0328e806a380165b80796a01e598059620125380394a00e518049420124f80c93d0124f00c93a01a4e4069380324d8119350464d00493201a4c40493002e0e40b831470086ed01928c04409b5f01ed6c07b57026d4c06a5f01697806a5d01a95c06a5501a94c05a5201a8fc06a3b01a8dc06a3301a5140693f01a4ec0693a01a4dc0a93601a4cc0692f0164b40785b02614c1083b0420cc0682b01a08c0681b0420640681301a04405c5f01717805c5d01697c05a5b01695c05a5301693c03a4d01692c04a4901691c03a4501690c04a410165680585b01614c0584b022124058430161040e82b03a08c0e81101ed7c07b5b01ed5c07b5301a55c0795601a5540694501a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b40785b01e14c1083b0420cc0681b0220640681301a04406c5f01b17806c5d01e97c03a5d01e96c04a5901e95c03a5501e94c04a5101e93c07a4b01e91c07a4301e16c0785901e14c0885101e12c078437e80adcd023016d7c05b5b016d5c05b530169680595f0165780595d0165140593f0124f80593b00e4e80593700e4d8059330124c80592d01616c0585303a0ec0e83301a0840581b0220640581301604404b5f012d6c04b57012d4c04a5f01697804a5b01296804a5701e95804a5301294804a3f0128f804a3d0124e80f85b03e14c0483b0120cc0482b0220a4048230120840f81100ed7c03b5e00ed6c07b5a00ed5c03b5600ed4c05b5200e97c03a5b00e95c03a5300e8fc03a3e00e8f68905b98c14c0383b00e0e4038330220c40382b00e08c06a5800e170088580421500385001a8e00483c0220e0108340120c2f046cbb8d40089600421b00386800e19008860bb9190089380120f0088380420d004830bc8d7ef135bbbcd5eed35302217c0585e02216c0785a02215c0785602214c058520220fc0483e0220ec0383a0220dc038360220cc0483201a076ff35fbf8d6efc357be8d4ef925ab988e81195fbe05780695bbdc56811957bd855806953bd45481193fbd04f80693bb804e811937bcc4d806933acc4ca8805b98814df903b7300cd1b02104206eec01901a04ca20110331980cc5600edb403b6500ed7404b5900ed5404b5102a8c80596e01e5a8079660165880595e02a5740595c0265680395900e5600995602a554099540165480395100e5400a92d02e1640b851b780640a81100edb00796801e59003d6c0331b80cc5e02adb803b6d00edb004b6900ed96e9362012d840db6000ed7403b5502a8cae816e02a5b40d96c01e5a80396900e5a00796602a5940796402a5880396100e5800595e01e568079560165480a92d02e1a40b861b740640a81100ed7c0ab5b00ed5c0ab5301a97c03a5b01a96806a5702695803a5301a9140695f01a56c0695701a54c0693f0124f80693d00e4dc0693501a4cc0493201a4ac0492a04216c1085300e0ec0a83301a0ac1082900e08c0682101a06c0681300f16405b5e016d3803a5d01296403a5501294403a4d00e9140885902214403c5f00f17803c5d016d7c05b57016d3c05b4d016d1ee534500e97c03a5d01696c03a5700e95405a4b0129240aa3b00e8dc0585b01614c0584b022124058430161040e83b00e0ac0d82301f17c07c5700ed7c03b5b00ed4c03b4b00ed1c06a4a00e55c0795600e5540394b00e528039470265180393700e4d80393500e4b40785b01e14c0984b00e0ec0383300e06c0881900e04c0381100f17c03c5e00f17407b5f026d7407b5701ed5407b4f01ed1c07a5301294403a4f00e93403a4700e91407a430268ec03a370264e80785b01e164078530221440784b01e10c0983b00e0ac0d82301717c05c5700ed6c03b5700ed4c03b4b00ed1c0395f0165780395d00e52c0394a00e51c0a94600e4dc0393600e4d40392d01616c0585302a12c0383b00e0cc0381b0220640381300e04403b5f00ed6c03b5700ed4c0395f0165780395b00e5680395701e5580395300e5480394500e4dc0393600e4d40392d04216c1085300e0ec0383300e06c0881900e04c0381102b17c05c5e02b16c07c5a02b15c07c5602b14c05c5200ed3803a5f02a96c03a5702a94c03a35a1c16e6105302a12c0884902a10c0884100e0ac0a823 16 65535 6 63 11 2047 22 4194303
def cc_71_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xac033f667234d059a01320a620cb0588391002123c2408090f729b2f35c26b80d311a01b2866500c905882aa1c45ba6a84ca299402e9045604b00025 0x8958016d7805b4e01697c09a5b02695c05a53cbc93c03a4dcb492c04a49cac91c03a45c9890c04a41c808d40995a02616c05853c7c12c08849c7810c088417f00add202349c04405d6001a940059580165431914400e4d007d6801758006a5000e5531814401714004b400171431a35c012d431934400e953182440171b805c6203716b1c456016d980db5ac6cd5805b4e016d3405a6a01656b17156016528059490165200d946012508059410125000d9360164d4039340164b40b83902e0c40682103a06405811c54db004b600469b004a6800e99004a6000e95005c5e01714804b4e00e95b1324e01293404a3903e04405c5e00f16803c5601714804b4e01292404a390221240884103e04405c5fc5115c04b5f016d7804b57012d4c04b52012d2c04b4a012d1f1234601295c03a5601292c04a4a01291f112460128fc04a3e0128f40e85b01614c0f84b0120ec048330120ac0882901208c0482103e0470a1540124f007d6801a9430e15c02e1400494c0164e00593001758006a5000e56005950c245100493c016d0004b58c28d2003a5c036943092440171ab0f45ac3515805b6e016d8b0c35ac2cd5805b4e016d3405a6a01656b081560365380594d0125300d93e00e4e80593900e4e0059320164c4059300164b40b84902e1040682103a0640581101717c0ac5700ed6c04b5a00ed2c0ab4a00ed1c03b4600e97c03a5e00e96c03a5301694803a4b02a92803a4700e91803a3f00e8f803a3d03a16c0585302a12c0383b00e0e4038330220c40382b00e08c05c5f01715c05b5f016d6c05b57016d4c09b4b026d1c06a4b01a91c06a3f01a8ec06a3701a8cc0594b016528059470265180593f0164ec059370164cc0585b01614c0984b03a0ec0e83301a0ac0c82901a08c0682101606c058130224e00483c0220e00a8340120c30356801758006a500225600e85c00e1600385402214005c5f03b15c05b5f03ad6c0eb57016d4f0434bc08d1c059520225280893a02212c0884a02211c0e8460220fc0483e0220ec0383a0220dc038360220cc0483201607405c5fd1515c05b5fd0cd6f42357016d4f4034bcccd1f0525a01652ef514acc051f1d146c584ff1013e0164eee113ac1c4df061360164ceb4132c144b40e85b01614e1a04b7ec0edcf0334980840e81bc04064058132b80440cd6e02b5b409b6a02ada409b6602ad8409b56026d5409a6a02a96806a5800e8e80596e01e5a8079660165880395e02a5740395c02a5680695901a5600a9560465541195400e5480695100e5400493e00e4e8039360124c80b85902a14524021bc8064ac011 15 32767 6 63 11 2047 22 4194303
def cc_71_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa502709961a50293063078a0a20283160c07f1152b510d2483454bc52e04a84280884721008401f087c0172058116005801600580034c003 0x7a4201e51b3e14500e4e80393601e4b52e021c0c064bc01101f1b33a26000e5a003964c905500393400e8d00392400e4933b568ce958003a5800e9532124400e8d00392401717004b4c01a9400395400f15804a49022124088414b40470e15c0125100493ccd406005d6e01f5ab3f569cf55a007d6601758b3c5610175800dc5e026da809b66036d2409a6ace494806a50ce057b3715dcd85700395a0165640395800e55b0d15500e5533415201654405950cc4517201440124fb1c13dc484f00393a00e4db0b13500e4d0049320264b40b85902e1452b021c08064ba0110125231a13c00e4d005d6001714006a5001656005950c644f3091340264b005c6e01717b3235d036d670d355036d47313450169a8059490165231713e0164eb081360164c80592d0264b00b85902e1440682103a06405811012d7005b48cb896003a54c8c9132a234cb8d7004b5000e9531824400e933292400275a004c5cc28d7003a4cca090006950cb01432a24cca410004b58ca0d53223440169b003a5c01691006928c9c0a005b5c01717b2545901714b2445101714004b4e016d2404b42016d0404b4002696809a56c8c8f804a39c888c804a3102656b211424a4044089504a04800e844 14 16383 6 63 11 2047 22 4194303
def cc_71_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe731c91786370c0e103bf0f7e06ec4dd03a45b18c5ae1a6bd4a0e920c9e288ad062dd6db3dc6588c41d58c2320430c7058ca5929b154029040d18006 0xed7c0db5b00ed5c0db5301a94803a3a01a57c0595e01a56c0695a01a55c0795601a54c0595200e4b41085b04214c0383b0360cc0682101a06c0881901a04c068119b458008948d601b00786401612003b649b0580089480161b00986401e1235b35c4e44c00892801a0f35846801718003c5400e95006a5000f5bb5d56a00f59b5c56200f17b5a36a00ed9803b4900e967592519ac5880395a00e5600393a4e048b5706e0261a80986699818b5602e4c40880381d00ed7c0fb5b00ed5c0fb5302e96c0ba5300e8ec0ba330225480393a0224880885f0161780885b01e1680885701e158088530161480882f01a0b80882301a0880381d00f17f7a45eddd16f7645a00f15f73456dc114f6f452d9cd3803a5fdb496f6b25a00e95f69256da094f67239d3c56f3315300e52ee0149d7c50f5e14100e4aec7123a2816e6505300e12df2049d5410f5404100e0add60234c004c07c6a01f1980dc55016db807b6a01ed9805b62036d5409a620125380394a00e518049420124f80993d0124f00993a01a4e40693802a4d80993502a4d00493201a4c4049300264b40b83902e0c74a01902604407c6c00e5a00396401b17005d6e01f5a809d6901f5a007d6601758b515610335800dc5e01eda807b66036d2409a62d405780995d0325700395a01a5640395800e5580995500e5500995201a544069500124f80393a00e4d8049320264b40b85902e1474901902604407b5601ad3809a5f01e96c07a5702694c09a4f00e93409a4b01292409a4700e91409a430129040785b02614c0984b02212409843022105fe02b75408c03c5e01f16807c5600f14804b4e01296807a5601292404a390221240884102717c07c57012d7c04b5b012d6804b5701ed5804b4b012d1c04a5f00e97804a4b01292804a47d3491804a3f0128f804a3d01e16c0c85303e12c0483b0120cc0482b0220a40482301208409c5f01f15c03b53012d4803b4b02ad2803b4700ed1803a5b01e96803a5700e95803a5300e92c03a4700e8fc03a3e00e8f40a94a01e16c0c85302a12c0383b00e0e4038330220c40382b00e08c0483c0220e00a8340120c007d68033580089500421700385800e1500885002717c07c57032d7c07b5b01ed5c0cb53d28d2f4934703294810a4a01e5680884b022128088470421180883f0120f80883b00e0e80883700e0d8088330120c80681d02717c07c57032d7c07b5b01ed5c0cb53d48d2f4f347c1494af924a01a52ef714a02651f4e1460324ff4c13e01a4eee313a0324df4b13601a4cebd132c144b40785b03214e1b04b7f40edd403303206f4801901a04cca01100e5b00496804659003960c544f0039340171b805c5ed18db407b6901ed940db61016d7407b550169680796e0165b41196cc504f80593a02a4d8059320164b40786902e1840e82103a06405811016d7805b52026d2809b4602692809a4600e8e80595a0220a40882103a04405c6e0171b407c6501718809c5a02715805b6601ed9407b5a026d5805b4e016d3405a6a0165680995600e52803946012508079360164d7441340164b40b83901e0c40e82103a0640581101f5b805d6d0271b407c6501717407c55016db805b6d016d7807b59016d4805b51016d4009b4a026d1805a5a01e5b80596d0365b00594a0265180493e00e4e8049320164b40786902e184078590161440e82103a064058110124f009c6a0271980dc55016db807b6a01ed9805b62036d5409a6a0125380d94d0125300394a00e51b0c14502a510049420124f80d93d0124f00a93a0164e40593802a4db4113502a4d0049320164c4049300264b40b83902e0c52f021c10064be0110171b33b26000e5a003964c9455003934 15 32767 6 63 11 2047 22 4194303
def cc_71_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x83a07e1678967061691d67c566855edf571f534f4f8f476146c246423de23523318e29df284622191f0c181c119a09df08850706070006c106c005c405810016 0x12d7c04b5d012d6c04b5a012d5c05b56012d577f35401297c05a5e01297404a450128fc04a3e0128f40595b01654c0493b0124cc0492b01a4a4049230124840585b01614c0483b0120cc0482b0220a4048230120840c81302ad7c04b5b02ad5c04b530128c80695f0165780695b01a5680695701e558069530165480492d04216c1085302a0ec0483301a06c0881901a04c0681102ad7c04b5b02ad5c04b5302e96c0ba5302a8ec04a330124c80885f0161780885b01e1680885701e158088530161480882f01a0b80882301a0880481d02ad7c04b5be10d680ab57e0cd5804b53d9cd140aa5fe0897804a5be049680aa57e0095804a53df894b67245d4856f4015302a4ec0493302a4af7d12901248eb3121a3416e7205302a0ec0483302a0af7c02901208db802150c04c03c5f01717803c5d00ed1803a5b01696803a5700e95803a5300e91c03a4600e9140595b01654c0394b01a5240394300e5040392b00e48c0585b01614c0384b0221240384300e1040382b00e08c0c81301a940059500365100493c00e4d0089500161400f8440120f00383400f5b803d6d00f5b003d6600f59403d6402758803c5e00ed9803b6500ed7809b5d016d7003a6d00e99803a6500e99003a4900e8e409969cfc58403959d98547791390264c4098699c418403859d74147780390260c403b5700ed5803b5500e97c03a5d00e95c03a5501e94c07a3b0128e40795b01e56407953cf45440793b01a4e40793301a4c40392bb2048c0785b01e164078539bc1440783b0220e40783301e0c40382b75c08d4101300e93c03a4b00e90c0694b01a51c0694300e4ac0392700e48c0784b01e10c0382b00e08c0681b01a04c03a4f00e92c03a4301e52c0794300e4ac0392301e12c0784701e10c0382b00e09c0382302207c0881300f17c03c5e01f17403b5e00e97c03a5e00e97403a4f00e92c03a4300e5780395b00e5640395300e54806951dd45400794b01e50c0392b00e48c0385e00e16c0385900e14c038520221477405001e12c0784300e0ac038234fc04c06a5001a5400895001e14003d6e00f5b403d6c0275a803d6600f59403d6400f17803b6e00edb403b5e026d7407b5c00e9b409a6a00e99803a6500e99003a490268e803a390268e351169cf058403959d9454772139cd04c68c0699b818403859d70147710399980c403b5f00ed7803b5d00e97c03a5d01696c05a5a00e95c05a5600e9576a2540168ec05a3a0128e40595b032564059530165440593b01a4e4059330164c40392b03248c0585b03a164058530161440583b0220e4058330160c40382b03a08c0c81300f17803a5d00e95803a5500e95003a3901a5240694100e4a4049210221240884100e0a40482100f5b803d6601758803c5e00edb803b6d00ed9803b6500ed9004b6200ed2404b4800e99803a6500e97804a5ddb897003a3e0128f403959036544039390124c40d9290124840385903e144038390120c40f82901208403c5600e93803949d9050403849d6c10403c5f01717803c5702714c05c52012d3803a5700e95803a5502693f6c24e0269340795b02654c0394bd8c50c0992b01248c0785b02614c0384bd6810c0982b01208d3d01300e93c03a4e0169340394b00e50c0592b01648c0384b00e10c0582b01608c0c81300f17c03c5e02717403b5f00ed7803b4f00ed3803b4b00ed2403b43016d0803b41da8d0003a5e00e8f80395b00e54c0794b02650c0393b00e4cc0385b00e14c0784b02610c0383b00e0cd3b01300f5b807d6a00f59803c5e00edb404b6a00ed9803b6500ed9003b4900e9b803a6d00e97804a5d02697003a3e0128f409a3c00e5640d9510364a40492100e1640f85103e0a40482100f17c03c5b00f15c03c5300ed7c03b5b012d6803b5700ed5803b5301297c04a5b01295c04a5303656c0d95300e52c0394300e4ec039330124ac0492303e16c0f85300e12c0384300e0ec038330120ac0482303604f3b26001a9236216c01e5900594800ed933a26001a9200596c02659006948d90d736246801718003c5400e9500895000f5bb6656a00f59b6556200f17b6336a00ed9803b49ce498803a5a00e96003a3ad845b80996a02659b3416200e4b403859d641453a021d8006531011 16 65535 6 63 11 2047 22 4194303
def cc_71_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cd28cc0898d8980864d815476ea6ee06b0f649a614d6101604360405fc25f815ec35ec05e4256604bea46d43ee037dc30dc26a91fdb18dc115e0a1d035b000d 0x3a034fe7cd1c03a4700e91803a450128ec04a3703252c0c9430324ec0492b01248c0e84b03a10c0e83b0120ac0482303204c03b5e032d7409b4a026d1803a5a0328e80994a0265180c93a00e4b55d021e740655901100ed780eb5d026d2809b4600e5680e93a5704880984a0261180e83ae6c0b95902200e07409b4f00ed1fa624fe8493b9e24d0128ef7f23ae588df9423600e52f9c143bec4ec0c92b01248c0384be6810e1d03b03a0ac0482356004c03c5f01317803c5d016d7c05b5d016d5c0ab5500ed3c03b4d00ed1c0ab4500e96c05a5a00e96403a5700e95803a5300e94403a4700e91803a4500e8ec03a3701656c0595300e52c0694900e50c0394102a4ec0392b00e48c0585b01614c0384b0221240384300e1040a83b00e0ac0382303204c03c5f00f15c03b5700ed5803b55e24d5003b4b00ed1c03a5700e95804a4b01292804a4702a91803a3f00e8f804a3d00e56c0395302a52c0393b00e4cc0492b01248c0385b00e14c0a84b00e0ec038330120ac0482303204c09c5e026d7804b4e02697804a5d0128e404a380325240c9410324a40492103a1240e84103a0a40482100f5b805c6e01317804b6d012da805b66012d9796364012d6404b490169b804a6d02a9b004a4901292004a3e0128f409a3c0325640c9510324a40492103a1640e85103a0a404821026d3c09b4e02693804a3e00e52c09943e4c4ef9113300e12c09843e3c0ef8d03355c04c0c934e4cd9006a500325139136401a9600e834e3cd900895003a1138d36402256005c5f00f17805b5e012d3805a5f02a97404a5b02696809a570269580aa55e5095004a4b01292404a3902656c05953e4852c06949e4050c0694102a4ac0492302616c05853e3812c08849e3010c0884102a0ac0482355004c05c5f01f15c03b5f016d7803b5d00ed5c03b55012d4c04b52012d2c04b4a00ed1c09b4600e95c03a5600e95404a4b01292804a4702691804a3f0128f804a3d01e56c0595302652c0393b0124cc0492b01a4a4049230124840785b01614c0984b00e0ec048330120ac0882901208c0482103604c03b4f00ed1c03a4f00e93804a4d0128ec04a3a0128dc09a3600e52c039430264ec0492b01248c0384b00e10c0983b0120ac0482303204c05c5f01715c04b57016d5804b55e24d5004b4b012d1c04a5f01697804a5d01292c04a4a01291c09a460128dc04a3601656c0595302652c0493b0124cc0492b01248c0585b01614c0984b0120ec048330120ac0482303204c05c5f03315c05b5f012d6c0cb57012d2c0db4701694806a4a0128c80595300e5480694b01a52806947032518049330124c80492d03216c0585304212c0d83b0120cc0681b0220640681301a04405c5f03b15c05b5f012d6c0eb57012d2c0fb4702e96c05a5302e92c0ba3b0128cc059520225280493201614c0385202212c0884a02211c0e8460120cc048320220bc0682e02208c0682201207405c5feb515c05b5fe5cd7404b5be20d6bab357ea4d5ba7355e64d5004b4bda0d1c05a5fe6097b9725d01292f7e24ae5491f8b2460128ff8a23ee208f40c95b01654efa14b0364ec049330324af8712901248eb412103a16c0585387012c0f83b0120cc0e82be180a4048236e408549013012d7c05b5e012d7404b57012d5404b53012d4804b4501295c09a5601295404a450128fc04a3d01e56c099530124ec049330124ac0492301e16c098530120ec048330120ac0482303604c04c5f01317804c5d02697c09a5e02a97409a4f01693804a4b01292404a4301690804a41dfc90003a3500e56c0995301e52c0994302a4ac0492300e16c0985301e12c0984302a0ac0482351c04c04c5f01317804c5d01296c05a5a01296405a5701695804a5301294405a4701691803a4501656c0595301652c0694901650c0594102a4ac0492301616c0585301612c0884901610c0584102a0ac0482303204c04b5f012d7404b57012d5404b5301295c07a5601295404a450128fc04a3e0128f40795b01e54c0493b0124cc0492b01a4a4049230124840785b01e14c0483b0120cc0482b0220a4048230120840d81301317c04c5e01317407a5f00e97407a4f01292c04a4901290c04a4101e56c0695901e54c0695101e52c0794302a4ac0492301e16c0785901e14c0885101e12c0784302a0ac0482351404c04a4f02693804a4d0128d40394b02650c0492b01248c0384b02610c0482b01208c0c813 16 65535 6 63 11 2047 22 4194303
def cc_71_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x99aa925d8b5c884c815c792170e17042691d6708601c5f435ec2579d55884e9c436d3cda31ec27a9225518a7135509a705120500050005000500001400000000 0x2717c07c57f1cd7fc635ef14d7407b57ee0d5404b53e20d4804b4be10d2b6d347dacd1807a57f1095bb825501292f8124a02691fc32460128ffc123ee208f40795bd0c54efe14b0364ec049330364afc012901248ebd12101e16e7505388012c0f83b0120cc0f82befc0a4048237080857001301f16c04c5a01ed5803b4600e97c07a5b02694c03a4f00e93403a3501e56c0995302652c0694902650c06941bf44e40392b02a48c0785b02614c0984b022124098430221061f03900e0ac0a8235bc04c09c5f02717809c5d01ed1803a5f01697805a5d00e93c05a4e02692c04a4901690c05a420129077f24000e56c0995302652c0594300e4ac0a92300e16c0985302612c0584300e0ac0a8235b804c04a4f01e93804a4d00e52c079430124ac0492300e12c078430120ac0482303604c07c5b01316407b5e01ed3803a5f01e97807a5b01296407a5301e94804a51eec94003a4f01e9380aa4d01e56c0795300e52c0794300e4ac0a92301e16c0785300e12c0784300e0ac0a8235b004c03c5f00f17805c5d00ed7c03b4f016d3803b4de24d3003a5f00e95c05a4f01693405a4701e91403a3f00e8f403a370268d40395b00e54c0594b01650c0393b00e4cc0992b00e16c0385301612c0584300e0ec038330260ac0c81300f17c03c5700ed7c03b5e00ed7403b4b012d2803b4700ed1803a5f01292c04a4a01291c09a4600e8fc03a3e0128f78923c00e56c0395302652c0393b00e4cc0492b01248c0385b00e14c0984b00e0ec038330120ac0482303604f9d35002258003d6e01f5b409c6d00f19409c5d01f15403b6e00edb403b5e00ed6407b5200ed479c350026d2803b4600e9a803a6801e96803a3a0125680994a0265180393a00e4b403869ecc1856b021edc0656101101f16806b4e00e9340695a00e4a8088490221040681102717c07c5700ed7c07b5b032d4c0ab4b00ed1c06a5a00e8e80695b0125680694b01a52806947ed45180393b00e4e80392d01e16c0c85304212c0383b0360cc0682101a06c0881901a04c068115a84c00892801a0f39b35001a98003d6e01f5b409c6d00f19409c5d01f15403b6e00edb403b5e00ed6407b5200ed479a350026d2803b4600e9a7b326100e5a80396801e5680393a5a44880485a0261280984600e0ebb202e5840880381d01f16808b4e00e9340694901a5040785a00e0a80881202717c07c5700ed7c07b5b03ad4c0ab4b00ed1c07a5b02e94c0ba4b00e8ec0ba3301e5680393a0224880785b0121680884b02212808847ec01180383b00e0e80882f01a0b80882301a0880381d01f17fb845ee2917409b5fef4d7403b57dccd5409b4fef0d3407b47ee8d1403a5fee497b9825d00e93fb924e01e92fb8249eac90fa9242e9c9079924002a8ef8323a00e8df6923600e56ee3159ed854fb415101e52f42143bf04ec0392bb2448c0385b7d4167b1053ebc1440784b9d010e1e03b00e0add802358004c05c6e01717803b6d012da403b65016d7405b5a016d5807b5501ed5007a6e0169b40aa6c01697805a5d02a97007a3e0168f4079690325840c9290164840786903a1840e82901608403c5e00f17403c5a00f16403c5600f15403c5200f14409b5d026d5405b4d01ed1403a5e00e97404a5a00e96403a5600e95404a5200e94403a4e00e93404a4a00e92403a4600e91403a4401290803a4101290004a3a00e8d80695901a544079490165040392901248408859022144078490161040382901208403d6e0135b409c6d00f19405c5d01f15403b6e00edb403b5e00ed7403b5c012d6803b59012d6004b4a00ed1803a6e0129b7ac26c00e97803a5d01292809a4600e8f804a3d00e5a40c96101e5640595100e4e4049310324a40492100e1a40e86101e1640585100e0e40483103a0a404821012d3c04b4b012d2803b4700ed1803b4302693c09a470168fc05a3703252c0c9430164ec059330264ac0e84b03a10c0583b0160cc0982b03204c04c5f01317804c5d01ed7c03b57016d3c05b4d016d1c07b4501697c07a5e016977aa25c00e93c03a4e00e93404a3b0168e805a370268d80395b01e54c0594b01e524059430165040993b0164ac0492300e16c0785301612c0784901610c058410260ec0582b01208c0c81302ad3c0ab4700e93c03a4b01292803a4700e91803a4300e8ec03a3703652c0d94302a4ec0392b00e48c0f84b03e10c0a83b00e0ac0382303604c03c5f00f15c03b5f00ed7803b5d00ed2c04b4a00ed1c03b4600e97c03a5e012977a825c01292c04a4a01291c0aa4600e8fc03a3e0128f40395b00e54c0a94b00e4ec0393900e4cc049310124ac0492300e16c0385302a12c0383b00e0e4038330120c40482b01208c0d813026d7403b55026d3409b450128e809a3600e5640c9510325240c9410324a40492100e1640e85103a1240e84103a0a40482100ed3c03b4e012d3403a4f00e91c09a3f0268f409a370268d40394b00e50fa513be904cc0992b00e12c03843e8c0efa20330260ad5e013 16 65535 6 63 11 2047 22 4194303
def cc_71_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c189ac59946988398809784974191d68bd883a17cdb794e719f700670006fc16fc06f816959621d5add539d492a3ee936a12e61232d1bdd18cc0ea9075d001d 0x32d7c07b5b01ed5c0cb5301a96806a3201a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4b40785b03214c1083b0420cc0682101a06c0881901a04c068110225a1e31300121a3da03c00e0d007c64788500089380121300a84400e0e1851300224a00683cf68db004b6000e99007a5401a98007c6e01f17bdd36d01eda407b65f70d87cd35d01ed5407a69f6c9840796a01e5a00795a7844c984122f640f80a83a02a0d9dc032f600b97f02201e0740eb5f01ed6c07b5703ad4c07a5b02e94c0ba3b02e8cc0795a0224c8089220220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e02208c0682201e077ed35efb4d3bea25ffa497407a5be0496407a57dcc957e6253f94947d224ff3093407a4b01e91fba245eb490c0795bbdc567df153f785440794bd1450ee712bb3048c0785b854167d7053f581440784b9dc10dff02b76c08d7e01301716c04c5a016d5805b4600e95c05a5602695405a4b01692804a4900e91c05a4601690c04a4101656c0395301652c0594300e4ac0a92301616c0385301612c0584300e0ac0a82303204c05c5e01696805a5600e95407a540128e4079590165440693901a4c407859016144088390220c407c6e0171b7d346c01717805c5d016db805b5e016d7004a6900e99404a6101696807a5901695803a5501e95005a5101691807a4501e5a40c96101e564059510325240594101e1a40e86101e1640585103a1240584101717803a5501e567d015101e167ce051f415b3ce56c02b17fd145e02b17405b5e01e96c04a5900e95c0aa5301294403a4701e91807a4501e56fcf15302a52c0394300e4ac0a92301e16fcd05302a12c0384300e0ac0a8235f004c05c5b01316403b5e016d3803a5700e95409a4b02692803a4702691805a4300e8d40a95b01a5640a95301a5440994b01650c0392b02a48c0a85b0221640a8530221440984b01610c0382b02a08d7b01301717c0cc57032d6c03b57016d4c0ab4b00ed1c05a5201a92803a3a01654c0495201a52c0694a01a51c0c94600e4ec0393a00e4b40c85b01614c1084b00e0ec0d83301a0840681b0220640681301a04405c5f03b15c0eb5b00ed5c05b5302ad2c03b4702e96c05a5302e92c03a3b02e8cc059520225280393a022488058530121480884b0221280884703a1180383b00e0e80882f01a0b80882301a0880381d01717fc145ee5d17405b5ff50d77d2357f30d5403b4fde8d340ab47f2cd17c725bf1896bc525900e95fb925601694f9725100e91fb9246f109140aa3b00e8dc0c95b01654c0c94bf2852403943b84506ff13b00e4aeca12303a16c0585303a12fc904900e10df30418840ec0382b76408d760130135b803d6d0171b407c6500f17409c5500ed9803b6500ed9004b6200ed8404b6000ed5803b55012d2803b4600e99803a6500e95804a55eb095004a4a02691803a3e0128f4079690165840c95900e544039390124c40c929012484078690161840e85900e144038390120c40e82901208404c5f01317804c5d016d7c05b5700ed3c05b4d016d1c09b4500e95c03a5600e95405a4701691807a45ea891004a3b01e8dc0595b01654c0594b00e50c0993b01e4ac0492301616c0585301612c038430260ec0782b01208c0c81300f17c03c5700ed5c03b5600ed5403b4b00ed1c03a5700e95804a55ea095004a4b01292804a4702a91803a3f00e8f804a3d00e56c0395302a52c0393b00e4cc0492b01248c0385b00e14c0a84b00e0ec038330120ac0482303604c03c5f00f17804c5d00ed7c09b5d00ed5c03b55016d3c09b4d01ed1c07b4500e97c03a5e00e97403a4f00e93803a4b00e92403a4301690803a41e2490003a3b0268e803a3700e8d80395b00e5640395301a5440794b01650c0993b00e4ac0392300e16c0385900e14c0885101e12c058430260ec0382b00e08d7501301f15c03c5601ed5804b4e02697c0aa5d01e95c09a5501294c04a4b01292404a3901e56c0995302652c0694902650c0694102a4ac0492301e16c0985302612c0884902610c0884102a0ac048235d004c03c5e016d7804b4e00e97405a5600e95409a540128e40694901a5040884902210405c5f01715c03b5f00ed7404b5b012d6803b57016d5803b55e24d5004b4b00ed1c03a5f00e97803a5d01292c04a4a01291fc22460128fc04a3e0128f40595b01654c0c94b00e4ec049330124ac0692901248c0492101616c0585303a12c0383b0120cc0482b0220a4048230120840c81302717c07c57032d7c07b57012d4c04b4b036d1c06a5a01a92804a3201a56c0395a01a52c0694a01a51c0d9460124cc049320124b40785b03214c1084b0360ec0483301a0840681b0220640681301a04409c5f01f15c0eb5f01ed5c04b53012d2c0fb4701e96c0ba5302e92c0ba3b0128cc0795a022528049320224880785b00e1680884b0221280884703e118048330120c80882f01a0b80882301a0880481d 16 65535 6 63 11 2047 22 4194303
def cc_71_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f3d236e1ab3dd66b42b77d642ab45473e6f7cda11ac224c4268c42286c60d8017102c08016 0x12d7c05b5e012d7404b57012d5404b53012d4804a5700e95804a550128fc04a3e0128f40995b01654c0493b0124cc0492b01a4a4049230124840985b01614c0483b0120cc0482b0220a4048230120840d81300f16c04c5a00e97c03a5e00e96c03a5301694803a4f00e93803a4d02656c0595300e52c0394900e50c0694100e4ac0392302616c0585300e12c0384900e10c0884100e0ac0382362c04c05b5f026d6c09b57016d4c05a5201a4fc0493e01a4ec0393a01a4dc0393601a4cc049320164b40985b01614c1083b0420cc0681b0220640681301a04405b5f026d6c09b57016d4c09a5b01694c0ba3b02e8cc059520220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e02208c06822016077ed356fb4d1805a5ff5097409a5b02695fbc25501694c05a4fde893409a4bfc892409a47fc491405a43df89040995b01654c0994bfc052405943bd4506ea12bb6448c0985b01614c0984bfbc124058438401060202b7a008d8901301e97c07a5b01e95c07a5301693c05a4d01692c05a4701e91405a430168fc05a3b0168dc05a3301e56c0795301652c059430164ec059330324ac0c92301e16c0785301612c058430160ec0583303a0ac0e82303204c06a600125800595c01e5500c944022580048600161700785403a11007d6e02b5b404d6c01716407b6e01ed3807a6a01e9a407a6801e99803a6500e9900aa6101e95807a5501e92807a4600e91407a4401e5a7e4161fb05640a95102a4a6d812101e1a7dd061fac1640a85102a0a5e702100f16c04c5900e95c03a5600e95403a4b01e92803a4700e91803a4300e56c0695900e54c0395101e52f4614300e4ac0392900e48ed612100e16c0885900e14c0385101e12e7804300e0ac0382900e08de502161c04c06a6000e5800896000e18007c6e01f1780ab6d01eda804b69012da007b6601ed9407b6402ad7407b5a01ed5807b5501ed5007a6e02a9b403a6c0169780aa5d02a97007a3e01e8f407969f8c586e9139b544c7e8129b3448407869f70186010397900c7e702977008404b5f012d7404b5b012d6804b5701ed5804b55eecd5004a5f00e97804a5d0128fc04a3e0128f40795b03654c0493b0364e4049330124c40492b01a4a4049230124840785b03e14c0483b03e0e4048330120c40482b0220a4048230120840d81301a9a2d42300125a3e213c00e4d007c64b4c90006a380125300a94400e4e3e236c012d8003a6401e9500896001f1b807c5ef90db407b6901ed97e3361f3cd7407b5501e9a806a6801e96ad2232f844f80a93a02a4dacd13201e4b407869f6c18586021f800657f011 15 32767 6 63 11 2047 22 4194303
def cur_71 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_71_31 (Nat.sub p 992)) (cc_71_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_71_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_71_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_71_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_71_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_71_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_71_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_71_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_71_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_71_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_71_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_71_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_71_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_71_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_71_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_71_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_71_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_71_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_71_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_71_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_71_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_71_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_71_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_71_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_71_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_71_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_71_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_71_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_71_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_71_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_71_0 p) (Nat.blt p 32)
def f_71 : Nat → Nat × Nat := unpackForestF 0x7de927ef48bf7949fbc24802d3fd669df5959fac2cfac97fd64bbf3929f9c14fac94fd64a3f036df81b0fc4db3e027df0019f58a9fac547d86dbec361f6130fb4db3d807dec02ef5829fac1440168fe4b5df4e36792d5fcd8bde856cf34a9f9d5b3cd0a7e4b55f25a2f92527c909200a4fefdaff7ed7bbf6bbdfa56efd2378491bbf47ddf929efc1480292faf6bbd7b4deed2875ed17af49dd7a49edc0cf5e54fb528dd7951ec930f640bbaf0a7d8046ebc2880291f868afd626ce19abf54973866add425ce19aaf3493fa2277d1133e881df440cf9a49dcfb4fe7da3f349379d033cd143e6c1773410f866a9c325ee192ef2cd938648fc6254e4db271852f916c9c6143e3db271812f8d6c9c6043e192370c8fb896a9c323de1894f0c0a401487be35adf1ab6f897b7c4b5be256dfdaa6f894b7c253be0290051dea917b78273bc039d522dea916b742a1ba050d522b6e24e771073aa453d52296dc973544b7b624ed512d6d4d03544adaa253d511cec15ab60ac5b235cd81b56c51a3602ddb0019d50a1ea850756ad5ab562d6dae6acdab564a3ac468d58376ac0bb54087aa0410051be90d2f50ac3a815ed21a3e9051b4d48da413ed209b692d2f4968fa4019004a5e8cdb7018afa2134c05ade02d5f4126b80b4bcd2b4e7c51734ad19a561ceab4675583344a59a15ecd0aee68573350319a152c05a3e62d773168b80947c7927e5cd731e49796050c7923e529332908193b54c9c1463c90f218b390c51c851f6428cb212858f235c7825e3c10f0128d8bc56c5dab630d73186898c244c5cab6024ff156d988c57c4d27622d1b1148d8093ec222d61c573088ad8435ac21ab612d230948984156c049be024db0125b8134bc0eb4604d1f0103200943bb1afdd8d6efd8d976357bee325d8d4eec4b57615ebb0ad5d855aec2a57613ebb09b5dad7eed6b77846cbb5abddd192ed6a7760190049ddb917ee86c57416eb722bdb892ae568b6e15eb70ad5b855adc2a56e14ab70a35bb17edd8af6e01900495db45568f8bf66b6eb5caad9adb2cd6c569b6cb4db059a98acd2dd6696db34b659c062cd2c547c57b2caa51ed7e8f6af6456aa3da3d8b196c58ab4795fb0e2f57ed56bf68b60468afd1bd1e57a8f2b55d46daea2ed751568f2af47956ad4a356a512b503147952a3ca55555aab12d955566aaa3355b1a2ad6c95516eaadaa55459a8f28f54354a562fd4d5b2958b751b6ca8c3052b15ea06b950050a7ab253c0e2958a74c349a61a0d3097a984a54c152a55ab52a12e9508747946a3c96d2117e916d948457a3c0c80248e7a69745d61a2c2f4f4d1e8948d3d24ba1d2b4f48ee854ad3d233a0495d04512812473d0469fd234f40fa7a06d3db4b9eda3cf40b8010973c36d88e2bcec0d2236b711b579cc1ac46d2e66ad33804599ab44cd5866cad136560998a94cc17a660bb3305c99c164cc14a2368f3204c98d2344692e614ad11a3b97c2e4b895a5d2952e02488d19cb2d765968b1184790127cacd72404972a15090123ca29325128127b5493c9448090e498b324c519251f4928ca4908520235900a5c8050e452892012b904ae482552412892012388c2347315a396ad1d35c8e9a2474912390ad1183f8ddb646715e3549d19b468cd234460fa2a8b51805c8aa2b454d6a2a6ad15b488ad2245415a2306f11836895a5c4d5a22568f1182e88c0e80210e046bf0235b87e36408d5e1d8c9023538112dc0894e0447702233810ad40817a040b50912b84cb642448e040ad020528101f41856e0d299061538101b40ad7e056b70446c815abc0d192056a70202e0041dbd717e006c50006e7ae2bbfc959eb4b6fe2567ad29bf4999eb496f594a7dda2bd6179eb0b4f58567ac293d6129ef2b6f81447bca9bd6119ec8bef64577ac170020ade90aac745f771b73cc155dc6d8ee362789b63c4d81dc2c4ee06e77036bb81b1dd058ee06263a2bbb41518e6bec735775eb531cd1dd54acc725b74c2e3a0959d1294e802463929b9c1b1cd4ccc724b72a32b951558e0bee445e711aab88d15c58d0e22376382f31c169bf8dadfc5d6fe2ab1c15d8e0acdd0466e8223740b18e0a4c704a6beb536c1b1afaccd7c666ca34364d91af0dcd83546bc3331c11dad6a8ca45f6aeb632916da86d8d41606522bb4ad71a52a0d1d6468c9c32914d9d692ceb416752f33a9499d0a4ca35666ca232856d972b8cb95465ca232854d94296ca1436382332117d916d8c84576381731c07401046c605c629aab14154028bec40645fdb6afe989854c0bf9625fc372fe1b57f0d8c003c5fc3100515d7d0d8bbc655de2aaee155786aabc34d5dc2a004d7d716ccb8b565c41aae4929710680135b58636ac31756d0d8b0c55585312d4981612c4b086e58436ac8d556469ab2345584362c4111610c40135757c222b2d79594a4ac9525642f2b4111590a4a5464555b22ac951550b8a535654e322940d54e49ca7242538a129c1094b6a8a635452d252940d0026a6a406c5123328c1b1446cca2035009a5a8411131ad4a006c4c6b327c0d1316d49e06c4c5b3262949394a0989524c42f262175344b49a2564c42e2641b1310a40134749da5a595a12c4b89605c49da3a541312846a9414a49d23004949250a88e35f48c1a238d6d218d88e3574763223cd511d0688e3530092522517d176d88ba6c45c3622515d150b889b5644ca5224918024648034b436b421a5710d0b8803474012521091909274841244011920c1310146a8094a408a22044d10124480146008a91fc150f36be7e0343cdad9f51b0f36ae7b4643ddaa1ec0d0f36a679a523cd19004528e18be7736c3b8b61dc1b0e18ae752463ac9d1d4490e14a470a4a39c2e1c4d58e428872134388a91c4528e128c01132372329b9154dc6ca6e3550082f9b3178d94ba66355331a29a9178d46ba6a3453312a9a2d90d14c86623b3363219b160cd4c8662370082f004168c48da6245d3122a988db4c46ba623550082b980934c0280600400082b15ed2cbd0885dd682ec2e15ed1cb84725c2352bc231648fcb24765a4582c91b9648ccaf0885783c2bc1a004148ad0a851b5f2ac1a146d6ca88d85406c28dab949190a56a85203428da980412896ad44fb6c27c3612d598968cc4b35d259a29331a0996c84b06e25daa12c1980208e4a35413a2f9255b04e8b64736c2393611c9804e8ae45b5c22d2810f590874704445421d1a09d14c7f692422341fda08fe9747f2a4401501fc2909cd587a8b03d4541e9b20f4d504e4be3b25c1d92a0ec9104e4b638c6c1c6300e4d00716a8272571be280d2d90694b8362541a52a0d49506948827253139278ccd704e49631d6818eb009c91c608a03024c16daa0b69b05d6802e24416d3209c90c4f8b427c5613d2d0ac9404f4ac27a3e14d2a09e8c84f2842814013c2109c8d40208c1f4660fa2b07cd983e6ac23364119aa08c9903e0dc21b6c10daa07c1983f6b81fb440fd2207c1580207e1e3540ba2f8749b02e8ae1ab5d0d5a686ad14354bc173560c62d0631583149c173460bd2b05c9180207c0103a062350531b0290d80c4660622d04b5a0250b80c456061b5030d98186b40c356079b403c990180dc0e25406033032d20194880c0560081b828968142400a0200081b00717c110a807b6c03c3600715c030b801854029af014d580308c0234f011a580c9700468e0234300c220040c8010260001f 10 11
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

def m_72 : Nat := 0xffffffff00000000
def s_72 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_72 : Nat := 0x115155700000000
def ep_72 : Nat := 0x1442000000000014004200000000010404020000000001101002000000000115155400000000
theorem epk_72 : ep_72 = edgePack 0xffffffff00000000 g_72 := by decide +kernel
def bds_72 : List (Nat × List Nat × Nat × Nat) := [(m_45, s_45, 7, g_45), (m_47, s_47, 6, g_47), (m_51, s_51, 6, g_51), (m_55, s_55, 6, g_55), (m_59, s_59, 6, g_59), (m_48, s_48, 5, g_48), (m_56, s_56, 5, g_56), (m_52, s_52, 5, g_52), (m_60, s_60, 5, g_60)]
theorem kn_72 : KnownBin bds_72 := by
  intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_45
  · exact lb_47
  · exact lb_51
  · exact lb_55
  · exact lb_59
  · exact lb_48
  · exact lb_56
  · exact lb_52
  · exact lb_60
theorem sub_72 : ∀ b ∈ bds_72, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_72 : ∀ b ∈ bds_72, canon b.1 g_72 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_72, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_72 : Nat → List (Nat × Nat) := unpackCursorV4 0x29291d678b3c01b94b165802728e2c7002d5877c05a001 0x3a5e74b5695b5293a4e7495691ad21485e90b5615c429484e9095611ac21483e706ce0b90133c9a78fcf199d4d5a7ef4f9699ad32487ea0cce179c2b384e708d20fa41d5837106520ba4155826b044f279e433c7ad53d6a735435a8474f5227c043385e70ace139c23483e9075a0dc419482e9055a09b4115cb914a12923c4c687870d1a162c289048b080f1fc2334a9a94fd299a52f3a56749d291a44d587ef0f9619ac32585ed0b8e159c2a384e7099611ac227c9914a12922c5c687870d16163c286048b080f27aa434a9e950d29ea52f3a56749d291bc4f589cf10d621243d785ed0b8e159c2a384e7099e11b4226c7078d229c25343a48b171e262c3c687060d161813433c9e790cf1f9e334a9e950d29fa5333a5e94b4e959d2a3a4e7498e929d24689eb139a21ac42687ef0f9a19b432385e70b92169c1f383c70771199d3fb26674be891a43f706690bd011a41f3836705c409801f 13 8191 5 31 10 1023 15 32767
def f_72 : Nat → Nat × Nat := unpackForestF 0x63314cc523909223310cd824590c42330d0b43104c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_72 : dagCheckRootsV4 m_72 g_72 ep_72 13 bds_72 (dagTraceF m_72 s_72 8 f_72) (cur_72 0) s_72 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_72 : treeBlockF 0 13 (dagCheckNodeV4 m_72 g_72 ep_72 bds_72 13 (dagTraceF m_72 s_72 8 f_72) cur_72) = true := by decide +kernel
theorem nc_72 : ∀ i, 0 ≤ i → i < 13 → (dagCheckNodeV4 m_72 g_72 ep_72 bds_72 13 (dagTraceF m_72 s_72 8 f_72) cur_72) i = true := fun _ h1 h2 => treeBlockF_at nb_72 h1 h2
theorem lb_72 : LowerBin m_72 s_72 g_72 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_72 kn_72 sub_72 gl_72 rc_72 nc_72

def g_73 : Nat := 0x11515571317177f
def ep_73 : Nat := 0x1202022800001442000004680014004200040068010404020206060801101002131212200115155410141440
theorem epk_73 : ep_73 = edgePack fullMask g_73 := by decide +kernel
def bds_73 : List (Nat × List Nat × Nat × Nat) := [(m_71, s_71, 10, g_71), (m_65, s_65, 9, g_65), (m_67, s_67, 9, g_67), (m_69, s_69, 9, g_69), (m_63, s_63, 9, g_63), (m_61, s_61, 8, g_61), (m_68, s_68, 8, g_68), (m_64, s_64, 8, g_64), (m_70, s_70, 8, g_70), (m_62, s_62, 8, g_62), (m_25, s_25, 7, g_25), (m_66, s_66, 8, g_66), (m_32, s_32, 7, g_32), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_72, s_72, 9, g_72), (m_27, s_27, 5, g_27), (m_30, s_30, 5, g_30), (m_39, s_39, 5, g_39)]
theorem kn_73 : KnownBin bds_73 := by
  intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_71
  · exact lb_65
  · exact lb_67
  · exact lb_69
  · exact lb_63
  · exact lb_61
  · exact lb_68
  · exact lb_64
  · exact lb_70
  · exact lb_62
  · exact lb_25
  · exact lb_66
  · exact lb_32
  · exact lb_20
  · exact lb_21
  · exact lb_72
  · exact lb_27
  · exact lb_30
  · exact lb_39
theorem sub_73 : ∀ b ∈ bds_73, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_73 : ∀ b ∈ bds_73, canon b.1 g_73 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_73, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_73_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd06a33023c2f26f9a4b4546a8d1a11266b32954b22cd1846d9fe2775b3daf4f6768d7b45588c94ea74994505423e460d940314a0b1a721368789814d2c471808b240d2b002640001 0x4d6f135ac4d671358df46b2b18c4c5b1314c4b5a1a9bc9a6e1a9ac5a6a1a99c5a661a98c6a621a93cba4e1a90c6a42128f4396f645ac39672a58c395f1256c39571254c394f2450c392f0e4b4692b224a439270e49469231a4844d6f1359c4d63131bc4c6e131ac4c6a1319c4c661718c5c621317c4c5e1316c4c5a1315c4c561314c4c520e5bc596b0e59c59630e57c495b0e55c49530e53c394d3652c89490e51c39453650c8941139fc4e7e139f44e77139d44e73179c84d77135d84d75135bc4d6e175b45a7f169f85a7b169e85a77169d85a73169c84a6f129b86a6d1e9b04a6b129a84a67129984a65129904a63129885a5f169785a5d169705a5b169686a591a9605a57169586a55749505a53169485a5116940397f165ec3977165cc396f125ac39671258c395f0e574595b2256439570e554595316544392f0e4b4692b224a439270e49469231a4844d6f715ac4d672b58c6a6f269b86a6b169a86a67169986a631a9886a5f1e9784a5b129684a57129586a531a948396f605ac39672a58c395f1256c39573c54c392f0e4b4692b224a439270e49469231a4844e7f139ec4e77139cc4d6a171fc5c7e171ec5c7a171dc5c76171cc5c72131745b7b16dcc4b6b12d8c7b4b1ad247b431ad043a7f0e9f83a7d0e9dc3a750e9cc5a720e9bc3a6b0e99c3a630e93c3a4d0e92c7a4a0e9248a480e91c3a460e9143a440e90c3a410e8fc3a330e5dc39760e5d4496f125b8496b125a8496712598496312588594f1e538594d1e530594b1652859491652059471e518594532510594316508594116500593f1a4f85933164c8392f0e4b8592d139fc4e7b139dc4e73175ec5d73135ac4d63131a85b7f16df85b7b16de85b7716dd85b7316dc86b5f2ed786b531ad484b4d0e9fc3a7e0e9f43a770e9d43a73169c83a6f0e9ac3a670e98c3a5f0e94c3a3f0e8f43a3b1a8e83a39228e03a370e8d83a350e8d03a330e8c439770e5d83975125bc496e125ac496a1259c49661258c49621657cb95e1654c5952164fc693e164f4693c164ec593a164e45938164dc6936164d4c934164cc5932164c459300e4bc392e164b44e7f179ec4e77179cc5b7f16df85b7b16de85b7716dd85b7316dc86b6f1edb84b6b12da84b6712d986b631ad883a7f0e9f83a7d0e9dc3a750e9cc5a720e9bc3a6b0e99c3a630e8fc3a3d0e8ec6a3a0e8e48a380e8dc3a360e8d43a340e8cc3a310e5dc39760e5d4596f1e5b8496b125a8496712598596316588593f1a4f8593d1a4f0593b164e85939164e059371a4d85935324d05933164c85931164c0392f0e4b8592d135bc5d6b1359c5d63171ac5c631316da45316dac5b6312d6d935360d0c3a6f0e9b83a6d0e99c3a650e98c5a620e97c3a5b0e95c3a530e93c3a430e8fc3a330e59c39660e594595f1e578495b12568495712558595316548594f2e538594316508593f1a4f85933164c8392f0e4b8592d135bc4d6b1359c4d63131683b6f0edb85b6b16da83b670ed983b630ed884b5b12d685a6b2698c4a5b1294caa3b1a8e4aa331a8c4396f0e5ac596a0e59c39660e57c395b0e55c39530e4fc393d0e4ec39390e4dc39350e4cc39310e4bc392e0e48c8922139fc4e7b139dc4e73135a87c7f271f85c7b171e85c77171d87c731f1c84c5d16dec9b7312dac4b631ed2c6b491ed0c6b410e9fc3a7d0e9ec5a7a0e9dc3a760e9d43a6f0e9ac3a670e98c3a4f0e9343a4b0e9243a470e9143a430e9043a3f0e8f83a33228c8397f0e5f8397d125bc496e125ac496a1259c49661258c49621e53c794e1e534794c1e52c794a2252489481e51c79462251561441e50c79421e5047940224fc693e224cc69320e4bc392e164b4881a3e0604d6f175ac4d672758c5c6b2718c4c5b5514c5b6b26d8c4b5b2ad4cab430e9bc3a6d0e9ac5a6a0e99c3a660e9943a5f0e96c3a570e94c3a4f0e90c3a3f0e8f83a33228c8396f0e5b8396d2257c795e1256c495a1255c49562254c79522253cb94e2250c8942224fc693e224cc69320e4bc392e164b4881a3e0604d6f135ac4d671358c5b6316d883b5f0ed784b5b12d683b570ed583b530ed485a6b1698c4a5b1294cea3b1a8e4ea331a8c4396f0e5ac39670e58c395f0e56c39570e4fc393d0e4ec39390e4dc39350e4cc39310e4bc3923139fc4e7b139dc4e73175c84c6f131b84c6b131a84c67131984c63131885c5d16dec5b7312dac4b6316d2c6b4916d0c5b410e9fc3a7b0e9dc3a730e9bc3a6d0e9ac4a6a0e99c3a660e9943a4f0e9343a4b0e9243a470e9143a430e9043a3f0e8cc597f165f8597b165e85977165d85973165c8396f0e5b8396d1e574b95c1653c594e16534594c1652c594a1e52479481651c59461e51531441650c59421650459401e4fc693e1e4cc69320e4bc392e124b44e7f139ec4e77139cc5d7b175cc4d6b1358c5c7212dbc4b6e12dac4b6a12d9c4b6612d8c4b6216d7cab5e16d4c5b5216d343a7f0e9ec3a770e9cc3a6f0e9b43a6b129a83a670e9983a650e97c3a530e8fc3a3d0e8ec3a390e8dc3a350e8cc3a31165fc597e165ec597a165dc5976165cc59720e5bc396e0e5b4795f2e57879531e548694d1a530593f164f8593d164f0593b164e879391e4e05937164d879352a4d05933164c85931164c0392f0e4b8492d135bc4d6b1359c4d632a9bc9a6e469ac5a6a4699c5a662a98c9a620e97c3a5e1296c4a5a0e95c3a560e94c3a520e5bc396b0e59c39630e57c395b0e55c392f0e4b4392b0e4a439270e49439230e4844e7f139ec4e77139cc6b7f26df86b7b16de86b7716dd86b731adc84b6f12db84b6b12da84b6712d984b6312d883a7f0e9ec3a770e9cc3a6f0e9b43a6b129a83a670e9983a650e8fc3a3d0e8ec3a390e8dc3a350e8cc3a311e5fc997e1e5ec597a1e5dc59761e5cc79720e5bc396e0e5b4693f1a4f8693d1a4f0693b1a4e879391e4e069371a4d87935404d069331a4c869311a4c0392f0e4b8492d135bc4d6b1359c4d63491accc631316c4c5344daccb6312d6c4b533cd0c3a6f0e9ac3a670e98c3a5f0e9743a5b129683a570e9583a550e93c3a430e8fc3a331e5bc996e1e5ac596a1e59c59661e58c79620e57c395e0e574794f2e53879431e508793f1a4f879331a4c8392f0e4b8492d135bc4d671358c4c6f131b84c6b131a84c67131985c63171884c5f131784c5b131684c57131584c53131485a6b1698c4a5b1294cda4b1a924da431a904396f0e5ac39670e58c395f0e56c39570e54c394f0e534392f0e48c4e7f139f84e7d139dc4e75139cc5e72135dc4d76135d44d6f135b85d6d16dec5b7312dac4b6316d6c6b5916d4c5b510e9fc3a7b0e9dc3a730e9bc3a6b0e99c3a630e97c3a5d0e96c3a590e95c3a550e94c3a510e9343a3f0e8cc597f165f8597b165e85977165d85973165c8496f125b8796d1e5b0496b125a8496712598496512590496312588595f16578595d16570595b16568895922560595716558895534550595316548595116540394d224fc693e224cc6932139fc5e7b139dc5e73171c85b6f1edb84b6b12da84b6712d985b6316d885b4d0e9fc3a7b0e9dc3a730e9bc3a6b0e99c3a630e9743a3f0e8f43a3b0e8e43a370e8d43a330e8c4597f165f8597b165e85977165d85973165c8896f1e5b8496b125a849671259889631e588395d1a534694c164fc593e164f4593c164ec593a224e48938164dc5936224d4a934164cc5932164c45930135bc4d6b1359c4d632a9bc9a6e429ac5a6a4299c5a662a98c9a621296c4a5a0e5bc396b0e59c39630e57c395b0e55c39530e4bc392d139fc4e7b139dc4e73131a86b7f26df86b7b16de86b7716dd86b731adc84b4d0e9fc3a7b0e9dc3a730e9bc3a6b0e99c3a630e9743a3f0e8f43a3b0e8e43a370e8d43a330e8c4897f265f8897b165e88977165d88973225c8496f125b8496b125a8496712598496312588395d1a4fc693e1a4f4693c1a4ec693a224e489381a4dc6936224d4a1341a4cc69321a4c46930135bcc56b1359ccd632cdaccb6312d6c93530e9bc3a6b0e99c3a630e97c3a5b0e95c3a530e9343a3f0e8cc896f265b8896b165a8896716598896322588895f1e578495b1256849571255889531e548394d224fc693e224cc6932135bc4d671358c4c6f131b84c6b131a84c67131985c63171884c5f131784c5b131684c57131584c53131485b6b16d8c4b5b12d4cdb4b2ed24db432ed04396f0e5ac39670e58c395f0e56c39570e54c394f0e534393f0e4cc4e7f139f84e7d139dc4e75139cc5e72135dc4d76135d44d6f135b85d6d171ec5c73131ac4c631716cbc591714c5c5116dc85b5a1ad603a7f0e9f83a7b0e9dc3a73169c83a6f0e9ac3a670e98c3a5f0e9743a5b169683a59229603a570e9583a550e9503a530e9443a4f0e90c3a3d165fc597e165ec597a165dc5976165cc5972125bc496e1a5b4796c125ac496a1259c49661259449641258c49621657c595e16574595c1656c595a1a56469581655c59561a55471541654c59521654459501a53cb94e1a50c69420e4f44d6f175ac4d671758c5b6316d88eb5f1ed784b5b12d684b5712d58eb531ed48396f0e5ac39670e58c395f0e56c39570e54c393f0e4f44e7f179ec4e77179cc5d72171bc7c6e131ac4c6a1319c4c661718c5c62171745b7216d286b480e9fc3a7e0e9ec3a770e9cc5a720e9bc3a6b0e99c3a630e93c3a4d0e92c5a4a0e9248a480e91c3a460e9143a440e90c3a410e8f4597f165f8597b165e85977165d85973165c8696f1e5b8496b125a849671259869631a588695d2e570594f16538594d16530594b1652869491a520594716518694514510594316508594116500393d135bc4d6b1359c4d632adbc9b6e4adac5b6a4ad9c5b662ad8c9b6212d6c4b5a0e5bc396b0e59c39630e57c395b0e55c39530e4fc393d139fc4e7b139dc4e73135a87c7f271f87c7b171e87c77171d87c731f1c84c5d1adc86b4a1ad203a7f0e9f83a7b0e9dc3a73229c83a6f0e9ac3a670e98c3a4f0e9343a4b1e9283a49229203a470e9183a450e9103a430e9043a3d1a5fc997e1a5ec597a1a5dc59761a5cc6972125bc496e125ac496a1259c49661258c49621a53c794e1a534794c1a52c694a1a52469481a51c79461a51431441a50c69421a50469400e4f44d6f195ac4d672b58c446b2b18c4c5b0914c6b620e9bc3a6e0e9ac3a670e98c8a620e97c3a5b0e95c3a530e93c3a430e8f4696f265b8696b165a869671659869631a588695f1e578495b1256849571255869531a548694f2e53869431a508393d1317ea45b1315e9453a0d6e735312d2e63439096e12531292de2436c8cc395f5c56c39575054c394f1252c39473850c393f204cc392f0448c003f 18 262143 7 127 11 2047 18 262143
def cc_73_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcb2e3b2cfa8baaaa6a885c271a8641b42c32d2b21180042 0x4d6f135b84d6d1359c4d651358c5d621319c4c66131944c5f131785c5d16dac5b6312d6c4b5316d2cbb4916d0c5b41169ac5a631296c4a531692c6a491690c5a41708cc396f165ac39671658c395f1256c39571254c394f0e534594b2252439470e514594316504393f304cc392f1848c4d6f135b44d6b175a84d67135984d65131bc4c6e131b44c5f131785c5d16dac9b6312d6c4b531ed2cbb491ed0c7b41169ac9a631296c4a531e92c6a491e90c6a412a8cc396f165ac39672658c395f1256c39571254c394f0e534794b2252439470e51479431e504393f324cc392f2a48c4d6f175ac4d671758c5c6216d7c7b5e12d6c4b5a12d5c4b5616d4c5b5216d345a6b1698c4a5b7c94c5a3b1a8e45a33168c4396f165ac39671658c395f1256c39574854c393f0e4f4593b224e439370e4d45933164c4392f1048c4d6f175ac4d672758c5c6a26d7c7b5e12d6c4b5a12d5c4b5626d4c7b5216d345a6b2698c4a5b2a94c9a3b1a8e49a331a8c4396f165ac39672658c395f1256c39573254c393f0e4f4993b224e439370e4d49933224c4392f2a48c983a3e0e04d6f135ac4d671358c4c5a1edbc9b6e1edac5b6a1ed9c5b661ed8c7b6212d36526b8898c4a5b1294c7a3b1a8e47a331a8c4396f685ac39675458c395f1256c39571254c393f0e4f4793b224e439370e4d479331e4c4392f0848c4e7f139ec4e77139cc4d6a171fc5c7e171ec5c7a171dc5c76171cc5c72131745b721ad286b48129bc4a6e129ac4a6a1299c4a661298c4a621693c7a4e169347a4c1692c5a4a169245a481691c7a4616914aa441690c5a42169045a40168f4397f165ec3977165cc396f125ac39671258c394f0e534794b2252439470e51479431e504392f0e4b4592b224a439270e4945923164844d6f175ac4d671758c5c6b1718c4c5b9514c5b621697c7a5e1296c4a5a1295c4a561694c5a521693caa4e1690c5a42168f4396f165ac39671658c395f1256c39574454c394f2c50c392f0e4b4592b224a439270e4945923164844d6f135ac4d671358c4c5a16dac5b6a12d6c4b5a169a8396f165ac39672658c395f1256c39571254c393f0e4f4c93b224e439370e4d4c933224c46921139fc4e7b139dc4e73135a87c7f271f85c7b171e85c77171d87c731f1c84c5d16de84a6f129b84a6b129a84a67129984a63129886a4f1e9386a4d1e9306a4b1a9286a491a9206a471e9186a458c9106a431a9086a411a9005a3d0e5fc597b0e5dc99730e5bc496b0e59c49630e53c394d1e52c89490e51c39451e50c79411a4c4392f0e4b4692b224a439270e49469231a484682a3e0a04d6f175ac4d672758c5c6b2718c4c5b8914c5b6a1a97c7a5e1296c4a5a1295c4a561a94c6a521a93cba4e1a90c6a42168f4396f165ac39672658c395f1256c39573254c394f3250c69310e4bc392d1a4ac89290e49c39251a48c69211a0a8f828135bc4d6b1359c4d6316d8c5b6212d6c4b5a0e5bc596b0e59c59630e57c495b0e55c49530e4fc393d3a4ec89390e4dc39353a4cc8931139fc4e7b139dc4e73175c84c6f131b84c6b131a84c67131984c63131885c5d12da85a7f169f85a7b169e85a77169d85a73169c86a5d2e9705a4f169385a4d169305a4b169286a491a9205a47169186a45809105a43169085a41169004a3d0e5fc597b0e5dc59730e5bc496b0e59c49630e53c394d1652c89490e51c39451650c59410e4bc392d1a4ac89290e49c39251a48c6921 16 65535 7 127 11 2047 18 262143
def cur_73 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_73_1 (Nat.sub p 32)) (cc_73_0 p) (Nat.blt p 32)
def f_73 : Nat → Nat × Nat := unpackForestF 0x316c18a60b5b05a982d0e58a60a5b8d224514c14a702447e358290dd4a8e56b0519b114d86a6c34304adac51158a609534ca21f1acf6d681343da18250cd2a84d6b25b5944d096a609331caa055ac5288146b0ca20514c1246003f 6 11
set_option maxHeartbeats 0 in
theorem rc_73 : dagCheckRootsV4 fullMask g_73 ep_73 43 bds_73 (dagTraceF fullMask rootStock 11 f_73) (cur_73 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_73_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_73 ep_73 bds_73 43 (dagTraceF fullMask rootStock 11 f_73) cur_73) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_73_1 : treeBlockF 32 43 (dagCheckNodeV4 fullMask g_73 ep_73 bds_73 43 (dagTraceF fullMask rootStock 11 f_73) cur_73) = true := by decide +kernel
theorem nj_73_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 fullMask g_73 ep_73 bds_73 43 (dagTraceF fullMask rootStock 11 f_73) cur_73) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_73_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_73_1 h1 h2)
theorem nc_73 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 fullMask g_73 ep_73 bds_73 43 (dagTraceF fullMask rootStock 11 f_73) cur_73) i = true := nj_73_1
theorem lb_73 : LowerBin fullMask rootStock g_73 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_73 kn_73 sub_73 gl_73 rc_73 nc_73

def wg : List Gate := [⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.or, [17, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4276808360 * 2 ^ 32 + 3974686848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276808360 * 2 ^ 32 + 3974686848)) (13 - 1) := by
  rw [show canon fullMask (4276808360 * 2 ^ 32 + 3974686848) = g_73 by decide]
  exact lb_73

end PEqualNP.Outside.L_meta_92696

theorem PEqualNP.Outside.L_meta_92696 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808360 * 2 ^ 32 + 3974686848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808360 * 2 ^ 32 + 3974686848) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92696.table2_from_lowerBin (4276808360 * 2 ^ 32 + 3974686848) 13 PEqualNP.Outside.L_meta_92696.root_lb PEqualNP.Outside.L_meta_92696.wg 18 rfl PEqualNP.Outside.L_meta_92696.wfits PEqualNP.Outside.L_meta_92696.weval
