import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92096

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

def m_0 : Nat := 0x888800008888
def s_0 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_0 : Nat := 0x800000888
def ep_0 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x888800008888 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xcc000000cc00
def s_1 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_1 : Nat := 0x40000004c00
def ep_1 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_1 : ep_1 = edgePack 0xcc000000cc00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xc0c0c0c00000000
def s_2 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_2 : Nat := 0x4040c00000000
def ep_2 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_2 : ep_2 = edgePack 0xc0c0c0c00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa00aa00000000
def s_3 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_3 : Nat := 0x2002a00000000
def ep_3 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa00aa00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf0f000000000000
def s_4 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_4 : Nat := 0x107000000000000
def ep_4 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_4 : ep_4 = edgePack 0xf0f000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff0000
def s_5 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_5 : Nat := 0x170000
def ep_5 : Nat := 0x6000000000000001200000000000000140000
theorem epk_5 : ep_5 = edgePack 0xff0000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff000000000000
def s_6 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_6 : Nat := 0x17000000000000
def ep_6 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_6 : ep_6 = edgePack 0xff000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x8888888888888888
def s_7 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_7 : Nat := 0x800000888
def ep_7 : Nat := 0x88000000008000008880000000800000080000000080000080000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x8888888888888888 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c
def s_8 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_8 : Nat := 0x4040c00040c0c
def ep_8 : Nat := 0x8000000040800000c080004000800040000000000000000000000000000000000000004040000040000
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaa00aa00aa00aa
def s_9 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_9 : Nat := 0x2002a000200aa
def ep_9 : Nat := 0x8000000028000000a80000000000000000000200080002000000020020000200000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_10 : Nat := 0x40000004c00
def ep_10 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x2a00000aaa
def ep_11 : Nat := 0xa8000000000000000000000002a000000a00000000800000a0000000020000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccc0000cccc
def s_12 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_12 : Nat := 0x40c00004ccc
def ep_12 : Nat := 0x48c0000000000000000000000008000000800000040c0000080000000000000000000000040000004000
theorem epk_12 : ep_12 = edgePack 0xcccc0000cccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f00000f0f0000
def s_13 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_13 : Nat := 0x107000003070000
def ep_13 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040000
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000ff00
def s_14 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_14 : Nat := 0x150000005f00
def ep_14 : Nat := 0x4a00000000000000000000000000000000000000040000000a0000001000000000000000150000005000
theorem epk_14 : ep_14 = edgePack 0xff000000ff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaaaaaa00000000
def s_15 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_15 : Nat := 0x2002a00000000
def ep_15 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaaaaaa00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccccccc
def s_16 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_16 : Nat := 0x44ccc
def ep_16 : Nat := 0x4cc80000000000040080000000000004080000000000000000000000000000044000
theorem epk_16 : ep_16 = edgePack 0xcccccccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb49682d05a0b4149290520a4148290520949282504a09410921042084108210420748e81d03a0740c901c001 0x1124c852040531f280e83c701a360b1a048b34855a0284f13260884c40221e0b0e04852482520108e07460284c1022060f02069ea3fe91df28df7467a13fc49de04dee267592fa095ce49e5247203f8c1dbc0dd9066c02f5c15a409cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a04074d5a3160c15285088e9c3260c12204050508040000000000 0x3f271f134f094764938461c344d91c6a8d332799134bc985e912d4996244a8a65251262413234 7 127 2 3 10 1023 17 131071
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_16_2 (Nat.sub p 64)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xf938f934063fed28ed24063b0637e3440633d638d634053fc93cc934053b0537be440533b24cb244052fa54ca544052b05279a340523043f043b7e4c7e407d4c7d400437683c6834682c68240433042f042b4f484f404d3c4d300427384c3844382c38240423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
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

def m_17 : Nat := 0xcccccccc00000000
def s_17 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_17 : Nat := 0x4040c00000000
def ep_17 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_17 : ep_17 = edgePack 0xcccccccc00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f00000000
def s_18 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_18 : Nat := 0x107050f00000000
def ep_18 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_4
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff
def s_19 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_19 : Nat := 0x1700ff
def ep_19 : Nat := 0xe80000000000000000000000000006000000000000001200000000000000140000
theorem epk_19 : ep_19 = edgePack 0xff00ff g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00000000
def s_20 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_20 : Nat := 0x17003f00000000
def ep_20 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_20 : ep_20 = edgePack 0xff00ff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff0000
def s_21 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_21 : Nat := 0x13170000
def ep_21 : Nat := 0x40000000000000206000000000000131200000000000010140000
theorem epk_21 : ep_21 = edgePack 0xffff0000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff000000000000
def s_22 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_22 : Nat := 0x1117000000000000
def ep_22 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_22 : ep_22 = edgePack 0xffff000000000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xaaaaaaaaaaaaaaaa
def s_23 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_23 : Nat := 0x2002a02020aaa
def ep_23 : Nat := 0x2000a8000000028000008a80002002a000000a00002000802020a0000020020020200000000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_15
  · exact lb_11
  · exact lb_0
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xba3ba0ba0b629709609609607cd7c07c07c07c062d6206206205c35c05a15a046a4604604604224204013e128b033001 0x408b00e900f8261d1543802894d08252d03a560749c8c9081d1e8495a092ac8853908a51e146362840e4f42c1e8581d0b02a64d74a9ac8d355306a25cd242d2c85a51072ba125641caa849510728a480f8a9ad143560b472168c41c9e931390726a0c4c4902b0a0461406c160b8100f0f250072b83854060aa1045a1a8ac169242d208394d0e2920e51458a08a04e1407c191601c2604154070681256824ab0814e0e2941451818a10593e0b264081381c13038169469714d1e0125bb23b644661252c1ca38393f5c2760e4dd38998392f342465811c881f890370b05e0407c1c0b8001f 12 4095 5 31 11 2047 19 524287
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a098182b8208018007e17e07c17c07825ce5c05a15a03b03812e52e02e02c12c0073060022020001000000000000 0x1e954dda17e96be4adba3d0e96f84a43a4b0921161e8b0b4584bd024d012684f344753021dda57296b84adba3d9498874b762521d256c908b0b45855a8261612e60931048265a0f2b079383c9a1e45a521095684aac1d460ea2e04fa12641d2ea4968e076f02b512c0fa1544e83a6c1d2e9091545503c9b4a4a0f23079143c7d1a3212ae895684aad6955b0aa075383a9b593e6c99074ba925a181da00a874d260692254 12 4095 5 31 10 1023 17 131071
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x982606759064181600db340d0340c103000 0x24a2ac9355884b3308e5c918849590727a124e41c9a849312e0aa540f6581ac8024928bd24d25f92cc7251072ba125641caa849510728b18174682ac204c888b30c939f92541246724840e5541c96849290724a124842c1685825 10 1023 4 15 11 2047 19 524287
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_23_2 (Nat.sub p 64)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x25a39960d40b4b8cd2640248c946305d02d1e0c598293a104c829180a4b78969e2567a551e129028edd024669699a56668f5992966099a23a660900a3362091793e5e054093b505554154504f95154504b54015024cd303436d09225436908d94e36528fc583e130d94638550e0143650809232ed74bb512ed24084724d689356244e49056020fc545a1c940715015158615414504503e020dc114e04528345804518215404508104e0207c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 77 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 77 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 77 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_2
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccccccccccc
def s_24 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_24 : Nat := 0x4040c00044ccc
def ep_24 : Nat := 0x48c00000040800004cc800040008000400800004040c0004080000000000000000000004040000044000
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_8
  · exact lb_10
  · exact lb_12
  · exact lb_7
  · exact lb_0
  · exact lb_17
  · exact lb_1
  · exact lb_2
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x948308861004182830105060613b5666c0b26d6402c805900ac19560aa035382a40cff29fc03f807d08cac194032806308c40978424aa23980310001 0xe5701b359090d4423349016d0404a5e01297404a4e01290805a400608f807a320165780395d00e5700595900e554221520165441f15000e534039450164f81113200e4b40392507817406859014154068510161340904501e0b4030250704e00393401293004a4c06454004b5e06cd681a356012d4807a5a0609580794e0225080393d01e4e40393501e4c40792901e4840884d0221140883d01a0e40883501a0c40682901a08405b4b016d0c03a4f00e92c03a4700e90c03a3f0228f803a3d01653c0594b01651c0594301e4fc0793300e4bc0392b00e49c0392301613c0584b01611c058430220fc0683300e09c038260220940781f01a06c0781701a04c05c5e01714807b4901ed0403a5e01696803a5601694803a4e00e93403a4c00e91403a3e01e8e803a3601e8c80495e016568059560125480394e00e5340793a01e4d80884d02211406811050d4005b4001690007a3004c5701215001653003b50016d000594001e53003b4001e90007920016d3808b4b016d0c05b4201693c07a4b04491c05a430228fc07a3901e8cc07a3101653c1014b03c51c0594300e4fc0393e00e4f40792f0384ac0d12701e48c0584f01a12c0884701610c0883f0220f40883501a0cc0782f01a0ac0882701a08c0881701a04c0a15001a14006c5e01717408b59022d4405b4d022d140b25d01495405a4d0249140395d00e554059490165040593e0224c80485e0121740484e01a124048420161040683a0220d80635000e57004a4001294004a4001054006850012d780735a014d5804b52022d3808b4201e9680325601e92808a4601a8f806a3d01e5380894200e4d40792901e4840684a0221180682901a08405b4f098d2c08b47016d0c05a4f01e92c1d24701690c1723f01e8ec08a3701e8cc0394f01652c0394701650c0393f0584f80893b00e4dc151330304c80392f01e4ac0392701e48c0584f01a12c0804701610c0883f01a0ec0883701a0cc0782f01a0ac0202701a08e4e34f900d2e3b3478dcd0e3324f8a892e032477a890dbf23f6ec8edaf2376748cd9a14f64452d8714758450d5f13f54c4ed4d1374c04cd2d12f4684ad101273a848cd904b35c10c9d03b1680cc4902b11c08c3601e0d006c280130040480001f 15 32767 6 63 11 2047 22 4194303
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e013c02760cb8d9701281a40444107bb2d199418a7c14f02923124024413fa47f00fe01f423d06684865b0c800d301a002a28501088611002200011 0x949812d79f1ad3d356096a41e969e12b0393d0f2720e4d43c98879290f2421e079d22d04c520f49a0e5343ca08781e0b8a41ed041d268392e090bc161583c1b0382e0b8bc171483da487b410749a0e9141c970892c090bc161682c2b048520709c0e1343c1d078360b69f14d2e19a385b430b49e1e92df92385a437647e1e8edc91b87a330729e1652c1ca3859430727ee04ec1c9bb71330725e1e4ac1c93879236a03c16d3c2da585b470b6861693c2d2585a470b4861e8fc3d1d87a370f4660e53c1ca583947072860e4fc1c9f0393b0726e0e4cc44990392f072560e49c1c918584f0b0961611c2c218683f0d0761a0dc34198682f0d0561a09c341185c5f0b8b61715c2e2985b5f0b6b616d5c2da987b4f0f6961ed1c3da183a5f074b60e95c1d2983a4f0749c0e92c1d2383a43114840e8fc1d1d83a37074660e4881c2f8485e070b60e1681c2b85856070a60e1481c278884e070960e11c1c21838420707e0e0ec1c1d038370f06c0e0cc1c0eb501c0b6a00e1602da803a6c664c01a5a034b03206c0d0d0ac19034300485c5e0a8a80d0342806c5e0b8ba22d6445a885b4d1168ac0975592a85a4d5e48a0e5742ca4859410b0a40e14024210683a0b024b0d401c2804a50094801a14025af2d35a566ac12d4845a708b420f4b4a89583d2508a460d47c1a8f43c94879210d0941a0c81c18068120b8be2316c462b85c530b6be1ed6d89ab85b531169e1ed2c45a387b43074be1696c1d2b85a530749e22938452583a4711486229081d1f87a3b0746e1e8cc34ad059520d2941a508349d06932072541617c242f0685b0d0b41a15d702b05853090a41a13c44270684b0d08e1a10c34210683f0d0761a0e8341ba90360d0660e074262f04c520969c12d342d2ea32553647a9c8d42cac859510b29c225081c9e859390726a164c4342c858511109a22114441e868391106a1a0c4a0a00393c242601a0e1281a21150094b8169001cae213490b68212938252105a403247c1e8c81ca6879454027c484c81c96859250b09a281143c1684025 15 32767 6 63 11 2047 19 524287
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7039c0e50b64cb0a6b04a812886a00a800991e640980660097065c096061128402100753d26c3d30a932a006cf1b0054615005011400014 0x5d35804b5008a4e08a420495e6115a5f156049525e13a5c1360692e0692d068220682008c5b08c539b35f9935b963579235308b4f08b439025f8f25b8a2578625308a4f08a438423f8323b7e2377a233069220685f0485e0685b0685a068577005606853048520683f0683b0683a0683762036068330682f5b02e0682b0382a06827038260682306822069580486c530640685806960048600485c520540486c500644c02c0582805824068200485c4f054562440486c4e0640482c068285502404820068500395c4f13406c5e06c5d08b5908b5108b4d08b455324d5224508a3e08a320395d4c1590395551151501494e1410683a0681208b4e07b4207a3a07a360495e4c15a4b156049520894e089420692e0692d0684a068220682008c5f08c5b08c5708c535935f5835708b4f08b4e08b4708b4207a5f5725b07a575425307a4f08a4b07a4708a4307a3b07a370694a069220685f0485e0685b0685a068574d05606853048520684f0884e0684b0684706843068420682f4a02e0682b0382a0682703826068230682208b5908b5108b4908b4108a3e0395d0795903955079510794d079450681208c5f08c5b08c5708c5308b4e07a5f07a5b07a5707a5307a4f07a4b07a4707a43069220485e480560884e0782e0382604c5e04c5204b4e04b4d05a5d402553e23d4623505959059510393d0593903935059310581e05c5d04b424425d0395d059510581e420343e359413514034905b4104a5e04a5d04a4e04a4205a403c23e07a320395d0595903955059510394d039450392d039250581e 14 16383 6 63 11 2047 20 1048575
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf53e83d07a0e49c0770ec1d81a0b30e60cc180e17c017c2e0db0b60682c85902c3542a815024306208010001 0x824688146080450069407f04c038480384406840630347d26c7c264068287b02406c5406a5c6a35406954761340684806c50733507225006c5e06c5d08b4908b417925d6d25578249772410395d6115903955751517414d711450681206a346b2406a2400395c6e15006a486b1406a3540495c681540693406828653506434006a3004b5e6f35a6d35604b526c25e6925208a4e08a4206a3e06a3d0393d5e13903935671316612d63125068126025c 11 2047 5 31 11 2047 20 1048575
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xacb8548407a57a07247207016276205e25e05265204473c438238034234020a2002002001461400c4044040021001000 0x495ea215aa115604952a013a9f1360685a0683a068220682006812d535fd335bd0357cc353ca25fc925bc4257c0253be23fbd23bb8237b42330695a0693a069220485eac056a30369e02e038260485c068589c054048506c0340486c78064068389a034952409846094350069609706c068686d064068609505c6a054944640486c77064690440683893034069580486c740640385c0685891054038506102c0582805824068200485c730540485c720548e4608d36c8c360069608b06c0386803864068600485c710548924c882440482c068288702404820069386604406838850345e02c0682807824068206504464044 12 4095 5 31 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4a94a4290a42908da3088620755d0741d0741d0741c146d104411040500401003c42d0801104001 0x6938bf03406920a6044a002c07824bc468bb460ba45006940b904c03844a5034b726cb626406928a4044b5024ae134b325daa255b224db12450395da215903955b0151af149ad1410681204a40a515404b5eab35aaa35604b52a925aa82560393da013903935a7131a6129a41210681203b5003b40 10 1023 4 15 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406c92b202c41a141bf25e44b712d00a05280094325009011c206c11b00681170c5c0140c3c50f003c00f003c0091824007081c0001c000 0xdf15408c5908c5108b4e08b42e325ae225608a4a08a4606a3e06a3d0393ddc13903935e1131e0129de1210684a0681203b5008c5905c5105a5a05a560395e0894e08942dc13adb1360592e0692d048520684a05822068200481204c5f08c5b08c5908c5704c5308c5104b5fe935be835704b5308b4f08b4b08b4708b4304a5f05a5b05a5704a5305a4f08a4b05a4708a4305a3fe723b05a37e4233049520694a069220684f0884e0684b0684706843068420683f0683b0683a06837dd036068330682fda02e0582b0382a058270382606823068220481d08c5904c5108b4e08b4204a5e04a5208a4e08a4204a3e04a3d0393d0593903935059310592d059250581204c5f04c5b08c5904c5704c5304c5104b5f04b5b04b5704b5308b4f08b4b08b4708b4304a5f04a5b04a5704a5305a4f05a4b05a4705a4305a3f05a3b05a3705a330495a059220484f0884e0484b0484704843048420483f0483b0483a04837d8036048330482f0582e0482b0382a048270382604823048220481d069580486cb20640485cd605406938a9044d403406858d2460cf35006968d106caa0640485cb1054a8034ce034ce354cf46406938cd034069580385ccb054069200486caf064a202c05824c8460c736cc636006960c506c038640485cae054c324cc2244069280486cad0640482cc1024 14 16383 6 63 11 2047 20 1048575
def cc_24_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d41d40d21d01c65c60c60c22c20ba4ba0ba0aa8a81a807b77a07a062c27e2031a31050e10e0045040021020001000 0x3f88d1f0680f73407b1a03f0970072b8fb1507d0283e0501ee080f6454791260128f1ea070f334e791a1016938094840392d01c9281e0780f024df0347f9a7bf4d2df268ef434302d273c48f80729e0794b01ca381e50c0727e0793b01c9b81e4cc0724af004b77821ad80ecf80660781e01c0d81e04c0f02404b5e769ad3b0d58096a40794903ca081e4e40f262068390341881e0780f02405c5f86a2dc2515c0b8a605b5e839a700e97c0b4b603a5702d2980e93c0f49603a4703d2180e8d4092bd0615c800ab3b8551d629c0792e7202d81614d680967a04303c1700e0ac0f046078220340c81a4e1c608806838025a801a581c4068e00446e01601a0a00f048068206f81a0129b1cc4c8de044034143940900d0a00393c 12 4095 5 31 11 2047 21 2097151
def cc_24_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9017202e40590e97eb1569eef3a0f6638cc0198032c156bc8f78a3f140128004a189209240248043188600e0b1228220842088400f061b0c04c8002 0x92bd1f15a8f0ab0125480f29c0794d03c9b4744d40f25d1c12d03c1701e0880d0320681102e2fca916e4e8ae05c5302daf816d780f6ae05b5203da7c94d380f68e07b4201d2f81696c074ae05a5301d2781e92c0748e07a4301d1e80e8dc0746a0595f024af01e56e402b40795703cab01654c092a40794f03ca701e52c0f28e079438d8a100e4dc0726c039357382d81614d7a0968304303c1d81e0b8070560782303c1101e06c0d032078130340881ed3c0f68e05a4f02d2581691c0b48605a3b02d1b80e53c072960394701ca180e4ec0726e0392b01c9380e48d780968204303c1d8160ac0b0460381e01c0d80e04c0702407b4f03da381293c0949604a47025218128f40947604a370251a80e53c072960394701ca180e4ec072720393701c9880e4ac0724e039235d825a0410c0f0760482b0241180e078070360381301c09016d3c0b68e0394f01ca580e51c072860393b01c9b81612c0b0860783b01c0f00e06c070260381202e2f0171680b8ac05c5202dad016d580f69a07b450252f0169680b4ac04a5201d2700e9340f47407a3601ca680e5240728a0394101c9c80e4c574092800410341481a0840703c038128a022016d3c0b69405b4702da301693c0b49605a4702d2181e8ec0f46e0394f01ca580e51c072860393b01c9c80e4dc072620392b01c9380e48c0b0960584303c1dc540ae260460381e01c0d80e04c0702405b4f02da5816d1c0b68605a4f02d2381e8fc0f46e0394f01ca580e51c072860393f01c9d80e4dc072660392b01c9381613c0b0960584702c2181a0fc0d076068370341981a0ac0d04e0381701c0981717c0b8b605c5702e2980ed7c076bc03b5b02dad00ed66326b003b5701dab00ed4c096a403b518c1a800ed3c0769c03b4b01da4c5cd200768e03b438b1a100ed062468005a5f02d2d01695c0b4ac07a4f03d2380e8fc0747c07a3d01caf80e56c072ae0395301ca780e52c0728e0394301c9580e4a4072420585b02c29ae012cfc0860383e01c1d80e0e4070660383203418c440c00f0560381e01c0d80e04c07024fe15402db643cd10092d904164768a6438511f82890c36c01d3642c982142d80495c810aa012d78096a403a3d01d1ac04559e22a90813603c9701e0b80f04406819025a7812d2c0968e04b4301ca781252c0728e0494301c9f8164ec0726e059330242581210d6e0767d03302c0f00e06c0b0260581281a2a01a0e1fc469033407e12e00e5700b4b804a4c025203b4d660a6a205b4d821a4c08d140b68204a5e025270169320247c0395d02cac80e5540b2a20394d02ca480e5140b282039250342c81a145cc0920584102c0f0160480b488f323c 15 32767 6 63 11 2047 21 2097151
def cc_24_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xee03b80ee03b02d55f540d0172c5cb03242c903144c502c5479e1a50525cd9c3504d402d20b402d00a832a006901a0064118045c1005c000 0x2786a003b409fa2f017174096bc03b5902da900ed44076a004b4e9f1a4812d080b6833d25d9a92a8169367648a0395d01caa8165240b28206859034288160780b02407a4c8e92201e572722780e03001e2801ed423a270079300681000ed400d0a134350025280129000746004b5e9b1ad4d4d58096a403b4e01da101ed040768007a5a9992b4c89380f4851d23e03d1e81e4a40f242068390341881e0780f02405c5ea622d81714c0b8a405b5f03dadd1cd5c0b6a74634f03da481ed0c0f68203a5f02d2d80e95c0b4a603a4f01d2680e9140747e07a3b01d1b81e8cc0b2be0495ea20add0456a802af3a15602ca98125480729e0394e01ca681e4fe702771b13a9b89bcc44d80f2660885b02c2982210c11076078331b81700e0ac11052088230a811022084180400881b0340c82204c0d02205c5e02e29012d780b6b405b56025a90169580729a0394501c9e80e4d407252068390341880e0780702405b4f02da5816d1c0b6860394f01ca580e51c072860393f01c9d80e4dc072660584f02c2581611c0b0860683f0341d81a0dc0d0660381b01c0b80e04c0b8be05c5b02e2b81714c0b6ac04a5e02d2b4bc938072be0395b01cab80e54c0729e0394b01ca380e50c072720392502c2d81614d7c0968404303414cb80a00703c0381b01c0980e0480727805b6c961a24905a0092c00794c958a401e5123e2812936c03cb64a0580096bc04b5201d1ec988e80f46c03a35918ad01e5580f29a0794501c9e80e4d40f05c078220340c81a044096b80683802da84911640b8a204b5e025a9016d424669c07b4201d2e80e9540747a03a3502cab01e5564429d1f14202c9b0164d40b25d2112d02c170160880d03206811 14 16383 6 63 11 2047 21 2097151
def cc_24_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d8234188a62208881ff27f81fe07f05dd06ec583c56d13154250f2b315c87f1ca86a4190c621170c40e0d183400a182800a000ce0018000 0x1a162bc8c005c5002da801ed02ba2d957164024ae568552ac26804b52025a156c976ae4aa05a4dad12280e5740b2b20395502ca88165240b28206859034288221240b0820581e02c09012900096bd5835aab9ab012d480f4b55625603c9c81e4c40f252079210341c81a0c4110520782103c0f01e0480b8a407b4101d268125780b2b405956024a900e5340f2740793601c1700e0a407044088210441001a0640d02205c5202daf81ed6eb86ae05b5303da080e97c0b4b603a5702d2980e9340747e07a3b01d1b81e8cc092bd59156aa89b5504b8110b6058530441d81e0cc7005c0382b044118220880d03205a3f02d1d8168dc0b4660393f01c9d80e4dc072660392f01c9580e49c072460583b02c1981e0ac0f0460381e01c0d80e04c0702404a3f0251d8128dc094660394101c9f80e4ec0726e0393301c9780e4ac0724e039230241d8120cc0f0560782301c0f00e06c070260381202d2781692c0b48e05a4301ca780e52c0728e0394301c9780e4ac0724e0392302c2581610c0f0560782301c0f00e06c070260381201ca780e52c0728e0394301c9881612c0b0860381e01c0d80e04c0702405a4f02d2581691c0b4860394f01ca580e51c072860392f01c9580e49c072460584f02c2581611c0b0860682f0341581a09c0d0460381b01c0b80e04c0b8b552458026295451400b4be05a5b02d2b81694c0f49b5024ca792000e57c072b60395701ca980e534072620392f01c9580e49c072460585b02c2981a1069c0800782b03c1180e078070360381301c090131728a49003a44024b64f8590072980494801ca2016500110413c15401ca24d04d02804005c5002da801ed0026020049340901001a062968c005c5002da801ed00074d94a260a48b647c5a26a2c948160024ae4ec55266268110209c92400e91007298079409909a0220800b4d93f26402cae5144f009258100300262f0131480b2ad3f15502ca70165363e2754313602c975084b40b05c058220340c81a044078c005c50024b64fc5600b2a00f020 14 16383 5 31 11 2047 21 2097151
def cc_24_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x98079800901086148581850183838282828080056f226a896a806982698068036800678167016406640064006400630263006104600260004c282ac31b9e0037 0x6055a009ac003a5cc01285fc570092a1751340262f013148076bc03b52025a7012d36f247b7d23502ca48165040b272059310341c81a0c40b03c05812025a7812d2c0968e04b4301ca781252c0728e0494301c9f8164ec0726e059330242581210d860768903302c0f00e06c0b0260581203da400ed72ec68804a3403414012d72e46a96e45802628012902ec4600394cbd22c813144076bc03b52025a880ed42f269d783420252f0129680f4b004a5602529012942ee49c07a4aba92301e9080947c04a3d01cae80e5540b2720593101c968164a40724a059210341c81a0c4ac0520782102c0f0160480969c04b4db8124da89040f4720393d01c9a8160780b02403b5cb91aa5c1160094b807a54b49185a08c2dc8b003c50b391800e532da2816c040b48985a00c2d48b167344025285980a0070b84f054025a7812d2ee669204b47025a1812d040749e04a4b03d2481291c0948604a41b891fdbc8eed646f6523301ca780e534092960394701ca281250c0727e0593b01c9b8164cc0725e0592b01c9381648c09096048436101da200cec80576302302c0f00e06c0b026058120262f81316f0a8b204c5702629813144096be04b5b03dac812d5c096a604b51c11a781ed2efc68e07b4301d2f80e974094b604a5a01d2b812958074aa03a4f02d2580e91c0b48603a3f02d1d80e8dc0b4660395f01caf00e5740929f7c14e024a581251c09286049420249f8124f6f62780493b0249d0124dee826c04935b109a0124cc0925e0592e0249681216c090a6c004b430219500ec0f0660582e01c1581608c0b0440481b0340c81204c0902205b4b02da181693c0b49605a4702d2181e8fc0f4660394f01ca580e51c072860393f01c9980e4bc072560392701c9181613c0b0960584702c2181a0fc0d0660682f0341581a09c0d0460381701c0981716c0b8a603b5f025af00ed6c076b403b5702dab00ed4c076a403b4faa1a700ed340b4be05a5b02d2b81694c0f49e07a4301d1f80e8f40747603a3703d1a80e8cc072be0395b01cab80e54c072920394301ca080e4bc072560392701c9181616c0b0a60884301c1d80e0e80d0736003801c1b00e0cc070620782b03c1180e078070360381901c0980e0481102216010 16 65535 7 127 11 2047 21 2097151
def cc_24_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x844a3ec6de02cdd265ea02f2056724b30159802bc215e00af005682236fd0728749e3a401d200e70460a627d111258634c0dc806c0014440902048000440000400000000 0x8b4b045a181e53c0f2960794703ca181e4fc0f2660684f0342581a11c0d0860683f0341981a07c0f03c0681b0340b81a04c0d025ad45bd5a29e9cd58094bda3256cf92701e57c0f2b60795703ca981e53c0f2920794303ca081e4e40f252039250442d82214c110860883903414e780a00f03c0781b03c0981e048098bc04c52025af012d480769c03b4d0252e81e9540f49207a4103d1e81e8d4072b20395101ca680e5140727a039350341c81a0c40703c03812025a7812d2c0968e04b430252781292c0948e04a4303d1f81e8ec0f46e07a3301ca780e52c0728e0394301c9f80e4ec0726e0393301c9780e4ac0724e039230242781212c090860683f0341d81a0dc0d0660682f0341581a09c0d0460381b01c0b80e04c078be04c5e01e2e812d7c096b604b57025a980ed3c076979c34901da380ed0c0768204a5f0252e81296c094ae07a550252980e93c0749a03a4b01d2381e9140748607a3f03d1d81e8dc0f4660395b024ad00e564072ae0395601ca980e5440728e0394601ca280e4fc072760393701c9980e4bc072560392701c9181216c090a60384b01c2501a127360900384601c2180e105940769003303c1581e08c0703c0381b01c0980e048098b804c5e0262e80e9373249405a4601d228165740b2aa0394d01ca2c904e80b26c0492e024968160b80b044058190340880e570098d99746403db40165332c290059448f8a048c4e328ad004d6002cae64c540098be05c5bcc22c81715c098a605c51025af816d6c0f6b205b57025a9816d472a69e07b4bc91a381ed0c074be04a5e01d2e80e95c074aa04a530252900e93c0b49603a4702d2180e8fc0b47603a3702d1980e55c072ac0395502ca78165380b2960594702ca1d045080b27e0593b9009d0164dc0b26c05933024978124b80925a0585b02429b2412d1e0865703b03c198160b8070560582302c1101606c0b032058130340881293c0b49605a470252180e53c072960394701ca180e4bc072560392701c9181612c090860782b03c1180e078070360381301c090131780b8b405c5602629016d680b6ac03b4e01da68169740f4aa07a4d03d2481e9140f48207a3d03d1a80e564072a20394d01ca480e514072820393d01c9ab201251c082068390341880e078070240485cc682a012d3c0b69605b47025a181293c0b49a05a4b02d2381e9140948607a3f03d1d81e8dc0f4660394f01ca580e5240728e0394301ca080e4fc072760393701c9980e4bc072560392701c9181612c090878e03bc601981e0ac0f0460381e01c0d80e04c0702404b4f02da5816d1c0968604a4f02d2581691c0948607a3f03d1d81e8dc0f4660394f01ca580e51c072860393f01c9d80e4dc072660392f01c9580e49c072460584b0242181e0ec0f066c702b4681180e078070360381301c09012d3c0b69605b47025a180e53c072960394901ca380e50c072820393f01c9d80e4dc072660584b02421b180ed180660381e01c0d80e04c0702404b4f02da5816d1c0968604a4f02d2581691c0948607a3f03d1d81e8dc0f4660394f01ca580e51c072860393f01c9d80e4dc072660392f01c9580e49c072460584b02c2381210c0d07e0683b0341b81a0cc0d05e0682b0341381a08c070360381701c0980f17c078bc05c5d01daf80ed7b206b803b5b01dac80ed5c076a603b52c79a8e2cd400969e05b4b02da3812d0c074be03a5e03d2ee28970074b603a5701d2a80e94c074a589250025278169340b49605a4703d2281290c0f47e07a3b03d1b81e8cc072be0395e01cae80e53c0729c0394b01ca480e50c092840394101c9f80e4ec0726e0393301c9780e4ac0724e0392301c2f00e16c070b20385301c2901a147100a00584b02421b100ed140660782b03c1180e078070360381301c09013178098ba03a4d01d22e185180928a0493d0249d5e84d80926b7313402c970124b40b05c058220340c812046e426804c6cc223201eda2f229804948c18a2012502ee2696e134 17 131071 7 127 11 2047 21 2097151
def cc_24_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xab5ceba4d503281038c1c40e207103615b00d8066332094e27d53e01b9cdc05e82f01780bc03f01e08f0078020e10008003c200f 0x929e0494b024a381250c0b2620484b024218160780b0360581302c0900e5740f2b20395503ca881e5340f2920794503ca081a1640d0a2088490442081e0780f0240794f03ca581e51c0f2860884b0442181e0780f0360781303c0901297b7c4b9bd256de12a01e57c0f2b60795703ca981e5040f252039250442d82214c0d0520781e03c0d81e04c0f025b825dda12ae888f76e46b94159c08a880e4f77427203935c9898822164110a206839034188e807811025b8468026306dd160098a1b6358d1234013183688b004c50d99b0680930076a00685003d2f6009480f47407a36024af64c56b622ac0495203c9d01e4d80f05c0782903c11022084110400681903408ee5168098a5b525fd912be7c9340f2bf9215b03cabdf854c0729bb014103c9581e49c110b608853034208220ac7203c0781b0440982204b546c9ae344025366949934449804a44044146a4d935868804a6cd21320129334c48808848044146a8d2752683a825e025276808f80f2b20795103ca681e5140f2720793101c9281a1640d0a20781e03c0901a0e3446b3a6351d29a4e90d04072ba0795901caa81e5440f29a079450342c81a1440f03c0781202526012d7b446b5a1356025a96809580727a0793901c9a81e4c40f25206839034188220a40f03c07812 13 8191 5 31 11 2047 21 2097151
def cc_24_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f123818e023808e01f907e01f417c05d867601d807019c0064318c163018815d157405d017405d017405c0568245550444100cce2e1402e 0x12db3ba6b1d7350e312a738d33ba8bda245dee1a4f6cd07a649bcd24501caee58564072abda151cb8a4e105040d0b2068511e80f06804bb06b804b5c0263675d193a86b9a234ceb11a0220e3a88b004b6ce99b2688d60096a1a0254025af012d4b404add123603cac81e5440727a0393503c9481a0a40f03c07812e722a738d039e8c1a2368025b0012d739a6a804a5c025ae064083966bdca352e49a4f20d04094bc04a520252771c93409499c62450252148c5678a2a20794d03ca280e4b40724a06859034288f00783002407a4c8e1204988e00728807a4e9c92101e8e80f46c0495ecb0ad708558092a40792e8e09681e0b80f0440681903408c709200f4880795c01ca64c84d3d28b7e8453f39af812d7bc86b7df35aef1abf64d5baa6a604b52e912ff4096b984afc425603cafe5456c0f2af8215303ca7d1850c0f27e0393de189df044e40f26e03935e0099c6c4c40f2572512903c93c1c484110b608853044218220ec0d07208833034188220ac11052088211d80f01e06c1102617012 14 16383 6 63 11 2047 21 2097151
def cc_24_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c68620b100880430a1810448203e19f00f617b03165880c4062031016148f129f119870e3041708b8048a202100078438200e 0x1fb3407e8d01f93407fc9700595c7f8541fd0507ec501fa0407e5151ef24c7b48f1f80387d88e5ed23100e4f403935016078058127d00d20234f800d2dfc3477dcd0df524e7b08f80594f01652c0594901651c059430165040593f0164ec059370164cc039257cc12df204333c0ec940330160780581b01604c058127c0d39ef3427b8939ed2420165240594100e4b4039250160780581201317804c52012d7804b52012959ec2540165640495100e4f40593900e4d4059310164a40683901a0c40581e01604804c5f01316c04c5701314c04b567c4d5004a5e7ac9380495f01256c0595901255c049530125440594f01652c0594701650c059390164a40392501216c0485333012c9204301a0a40581e01606c0581301604804c6c77119004b4c688d01c92647948d004c6c76d191a234c012d01c82647588d008838798da004b60684d51c7264760d51e646c775191cf35c012d31e5234739151e22447889301c020684d59dd355698d39e334d7848d9b723500e4f5e013900e4d51f13101a0e4068310f80781b012 13 8191 5 31 11 2047 22 4194303
def cc_24_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf23381ce03380cc0ad57b406cc1ad1ab40ad02b40ad02654990264094165009401f18751daca6909a014394fc43d080fa01080400004000 0x1e346888119214458012d41f725072893004a3c87c0e00681001a8f21b03086116a10456688d39e334d73c935b32450128f404a355785254b14100e4f61d13900e4d548131348124980418700e80683901a0e21a03601a0c44101e090049e2244788d4218460013141a236801297004a5085c8d21545e85114804b4e012d3404a5e012975c924e6a890a1323a8488d9241598205440393d00e4d40592d0164940685901a1444001e08c049a256c8311b21035083c9b004a40834d7804b5d830d3804b4d01297804a5d720939a92420128f804a32016564059510165240594100e4f4039350164b40592501a164068510120e80483601607805812012db005b500169b12126000e590079540164d004b6c016d412126801699007a540168d00396c00e57004934088080049340840802001082116405c51012d7804b52016d41c534e01ed0803a5d01696805a5600e95405a4e52890803a3d01e8e805a3600e8d40395e00e5740795500e54a0714e5205080393d0124e8049360164d4049340164b92112d0160b8058290160883302107c0800681901a045f335001a580520543880d1f235001a5a22935f89cd6ddf359890d5e1e353864d4404b4f858d2e11349838d1c04b4382cd0404a5f01297804a5d01293c04a4e012909f12407308fdc423e6c88dda723201657c0395d82856d2015901655c0395582454e0615101253c0794d01652c0594701e514049430164fd5c13b0164dd471330164b40792b01649c0592581416c0685981014c068513a012c048433400ec960331600ac3f01e01606c31013074049ee2447c08f201234 14 16383 6 63 11 2047 22 4194303
def cc_24_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbaa1720ec09519a9a25224a05031bc6282b5413eb1a3734006410c80180427244e009c00f90103c191c30084c508840f080e401c0030205040220001 0x1a245d6851563024a83c9180395d8fc564039554a0545291294304840685901a144088290220844401e02204803b5000ed000683001314805a5a01695805a3e42c8c80395e0165680595600e5492813a8f44d80582e0160a4058220220840882001a064068118e917404b428f897404a4f8bc92e0e24701290c0395d8f05440494f01652c0594701250c0592f49c4ac0592742448c0685102212c048430220ac0882310c0780581b02204c0881201314804b4d0129760c2556888f5b72350165640495100e4f40593900e4d4059310221640485101a0e40683101607805812688d39a634201297804a52758939ac2420128f804a3d00e4f40593900e4d4059310164b40592501a0e40683101607805812012d2c04b4301293c04a4b01291c04a430228fc08a3301253c0494b01251c049430164fc059330164bc0592b01649c0592301213c0484b01a0fc0683301a0bc0682b01a09c0682301607c0581e01606c0581701604c0581201316c04c5a01315804b4f8e8d3804b4d01297c04a5d01296c04a5782c95404a537a093dab2430128fc04a3d0128ec04a378e48d404a3301257c0495b0165640495701254c0495101653c0594901650c059410124fc0393d0124ec059390124dc039350124cc049310164bc0592b01649c0592301216c0885901214c0485102210c0483b0120e8068398e00e0048360120cc048310220ac088230160780581b01604c05812012d3004b568d8d5404b4e012d3404a56830954059590125440393d00e4d405929016484068590121440581e01604804c5e01314804b4e012d3404a5a012959d424d6d8915a223d6dc8d4059490165040393d0164e4039350164c4059290164840683901a0c40581e01604804b5f012d6e35359012d5c04b53012d4404b4f012d2e34349012d1c04b43012d0404a5a01295c04a5601291c04a468b8915d223f6d48dc0495f0125740495b01255c0595501254c0494f00e5340494b0165240494700e514049430125040593f0164ec059370164cc0592b0164a4059270164840485b01214c0484b01a12404843012104d503b26c0cc5902b0160780581b01604c058128c8d120c2648b4971a224c0131423036c6849b22c24c688d65a6351830d2404b4101297804a4e6808f80395d016564039550165440494d0165140592501a16406851016078058128b516a2c456688d69a135601e5640795101e5240794100e4f40793900e4d40793101a0e40683101e0780781201317e3145b8bd15c04c53012d79d034e8b895a2b24e01257c0595b01e5640595701254c0795101653c0794b01651c079430164d40792900e494e905b01214cd304b26410c0682901e0780581b01e04c078126991b004c5c8a0da21535880894004a4472c8f2233448a11b1e3460734d520025085c8d2223507f8902213507f4901a256c6d11b22035083c9b1fc2400165b226160894181fb2407e89022335c7e490222150884141f8240 15 32767 6 63 11 2047 22 4194303
def cc_24_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x300bac526147b75dc47605c846e11b805c497005b0558550193c13d48dc600dc000 0x494f01252c0494701250c0593101212c048430160780581b01604c0581201317804c5201297804a5a01295804a5200e5340594900e514059410164b4059290164940592101a124068410220a40882101607805812012d3c04b4b012d1c04b4301253c0494b01251c049430164fc0593b0164dc0593301212c048430220ec088330160780581b01604c0581201317804b5a01297c04a5b01295c04a539449225024593c9100495f01256c0495701254c0594900e514059310164bc0592b01649c0592301216c0485301a1240882b02208c0581e01606c05813016049dc364860d724c2487849124723484cd924c34c0129b1b72440131b2122647848f246230012d3804b428c896a17256794939ae2427848f9a223d00e4f52b13900e4d6491314b04a50f12101a0e4068311180782701291c8f2463446949922d25c6889300882801317199268016931422400125800394400ed4004c5e01314805a5a01695805a4e5149080395e00e5480494e0125092b13a90c4d80592e5084b40582e0160880681901a04404c5c50892005a444f85900595c00e53004c5e01314c04c52012d3c04b4e012d3404a5f8d49763125b85895e1125501294de924f6b490e4d23f77c8f64b23b9288de482359148cc0495f01656d9815901655c049536145440594f53050c0593f00e4f64413b9084e40593700e4d6411335044c40592f4a84ac0592743448c0885b02216404853022144088430220ec068390220cc068310220ac088231140780581b02204c26012 14 16383 6 63 11 2047 22 4194303
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_18 (Nat.sub p 576)) (cc_24_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_24_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_24_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_24_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_24_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_24_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_24_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_24_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_24_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_24_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_24_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_24_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x24f49127a4593d22002d3e4147f2634c9051dc828de4926320a3591d1e48cd12414672093b90c9b4824e64126600b4b8fcacc789763d26d1e151005a3c70d3a3846b1c038005a1c6cd56346b31a34900527c64d122b8b71836c8ae2bc5695a2c8b5164568ad2700292e046bf1446c811adc4a582250c102357885ae442542210a10fc6487c1c408d4e1a2730d03a86c184340da046a30bc6085d1a408d2e128bd094528491d4248da0469307b5083d36408d1e0c6bd0634e811a0c0856e042a703c5981ca7408546040b70205300523be4d3e01468f934b7f52e3fa541fd0a0f93477e8a03f4101f88a8fc0387c9a1bec8e5f249cfa0347c825be410deb6a8f6b4e7b5a13da939ed484f62547ad2700290dc08b6e0453701afbcb1b1e5468e035b781a6bc4931e046cf0139701ad380d5dda8bced349769a0bb4545c06acec35c75a323ac8d1c06a6e9c5874db238097dd146ce025a7363039cd01cd6a8e0257715af38ad49c5692e2b4171526b8a915c52a2e02567009db84559c0272e01330051fb78971bc4acde2540051db744e5b08b4db4686da2c36cd61b04bed9c586cdb036095db12acd81410051bb5cd119e8b6d634467a29b50d25a8682d425e679ab348d45a4692d23416792b340d69a06acd02566792733c0a001466cdb4966c2400253d99494c945965a3232c5219269ec9d6864ca8324d1c01296c435c621a8b180ed8d0a8c6033621a8310971884a0c4050004a3b0c519628b2c1c6460ca22c4d3d7fad0bfa505fcae2c4d1d7d46ab114e5889e2eb1657569cbab425d5272ec8c17548cb113658da4ae4d516347eb845858d1dad91616c280b604058d1bacd16168260b4030599a22cc0a163466b182b58c11ac44d001286b00380049fabb1815d2d8aa3575692eab4915542acab35a559ab2ac9595426caa12e0049da9d1614e8a0a724c5392029c1000126e98c5b52230290981482d8a41604c5aba62d3d452789895b5089b2844b5312b4989574ee2f276d253b4ba9e3504ed22a62559392789893b4c49ba64d69326ac9a3504c92b2649393126c009334b92725c0a00125e95b444aca423716d286d89416046e2ba4c8e91b69c90c59485a72425392125a8d95a470ad2385591c26a8e12d46ca10024ad116b088b50445a4222d09130568a04444c11a22d011106000927439a221c510eb8b68536c429302145b0eb8ae841363ada71d6571016a280b4940da0202d150147c759563bda79fc8d0ef6967d25c3e8a81f4140ef68e7b9403dc201eb150f507077b433c9a71e4d08ef47c7784b3bc219d6550ec6b4763563aca700248cda6b66d3573691d9ca990e50486d2333792d1bc958de2626f12937caa1bc484da06c6d93a36c9b1b40b8010966c036004219ac1509e6be6a034279ad9a3180d10d84f3573363219cd50cd0684f35332c2a13c97c9e4b662c60315b618ad80c50d84f25730526182910c10484f2532fc1a13c8fc9e4765cc682e630173140b90984f2372d53616a990b50484f2332b52e95a934ad48a569512b4a495c4d0ad2824f056291ad148d58a44b452256290989484a4a52a8521212781b13e5689f2ac4f93a27c9b13c0b8010764e05416daf9340d05b6b64bc6025c360b6d5c950b849c6424c1a0b6d4c910a82da5f16d2d9171808b6d845b6022c360b695c8749843a4421c120b694c850682da3f16d1d8ff1a07f8c03fc501fc260b68dc7b4d83da641ec120b68cc714ba38a491c5208ec4d0712a23894d1c9a80e49407128a2d85618dad0dc540636ac31a5e1aca00d4d50634a43415418c988c64b4646a03234018c928b60d85c2b43025c170ab0b84e85d6b02e13616c170020cc4a6be253571292d8aa91055048252531392689c9144e2a22714913c9a09c5044a0ac2595a12cab0940b801056240560041188c8d4376962225d0dda38840d0406a2203490dd23878d683c6ac1e2560dd1f8751683746e1b93b0dc99802078350380081b0c9300641b0296ae17a5d0bd228521582a6b4163500a9ab0549582906c0081309d1a804d2c250680f351079a483c548206921013e078a803c1740248e0e138061ad030d58192a00c2560091f8044f80226609350048ae0245400d48e0694b034a381a4ac0d24e011320252e8145400948a0104700dad00cd40036ac0215000d2b00409c010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 594 bds_24 (dagTraceF m_24 s_24 8 f_24) (cur_24 0) s_24 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 224 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_7 : treeBlockF 224 256 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_8 : treeBlockF 256 288 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_9 : treeBlockF 288 320 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_10 : treeBlockF 320 352 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_11 : treeBlockF 352 384 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_12 : treeBlockF 384 416 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_13 : treeBlockF 416 448 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_14 : treeBlockF 448 480 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_15 : treeBlockF 480 512 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_16 : treeBlockF 512 544 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_17 : treeBlockF 544 576 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_18 : treeBlockF 576 594 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nj_24_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_6 (fun _ h1 h2 => treeBlockF_at nb_24_7 h1 h2)
theorem nj_24_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_7 (fun _ h1 h2 => treeBlockF_at nb_24_8 h1 h2)
theorem nj_24_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_8 (fun _ h1 h2 => treeBlockF_at nb_24_9 h1 h2)
theorem nj_24_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_9 (fun _ h1 h2 => treeBlockF_at nb_24_10 h1 h2)
theorem nj_24_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_10 (fun _ h1 h2 => treeBlockF_at nb_24_11 h1 h2)
theorem nj_24_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_11 (fun _ h1 h2 => treeBlockF_at nb_24_12 h1 h2)
theorem nj_24_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_12 (fun _ h1 h2 => treeBlockF_at nb_24_13 h1 h2)
theorem nj_24_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_13 (fun _ h1 h2 => treeBlockF_at nb_24_14 h1 h2)
theorem nj_24_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_14 (fun _ h1 h2 => treeBlockF_at nb_24_15 h1 h2)
theorem nj_24_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_15 (fun _ h1 h2 => treeBlockF_at nb_24_16 h1 h2)
theorem nj_24_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_16 (fun _ h1 h2 => treeBlockF_at nb_24_17 h1 h2)
theorem nj_24_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := block_join nj_24_17 (fun _ h1 h2 => treeBlockF_at nb_24_18 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 594 (dagTraceF m_24 s_24 8 f_24) cur_24) i = true := nj_24_18
theorem lb_24 : LowerBin m_24 s_24 g_24 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f
def s_25 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_25 : Nat := 0x107050f03070f0f
def ep_25 : Nat := 0x2000a000000040800000c080006000a00040000000000000000000001020000030200000104050000040000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_13
  · exact lb_18
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00ff00ff
def s_26 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_26 : Nat := 0x17003f001700ff
def ep_26 : Nat := 0xc000000028000000e800000000000000000006000c0006000000120030001200000014000000140000
theorem epk_26 : ep_26 = edgePack 0xff00ff00ff00ff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_19
  · exact lb_5
  · exact lb_20
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x3838382884586230384852443124523432346344425421243828a23f923b72371233383a382a001f 8 255 3 7 11 2047 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0x28fc51dc458146e4d1151a125434684490519801f 4 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 11 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 11 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 11 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 11 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff00
def s_27 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_27 : Nat := 0x1100150013005f00
def ep_27 : Nat := 0x2004a000000040000004c0000000000000000000000040002000a0011001000130000001100150010005000
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff00 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_1, s_1, 4, g_1)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_14
  · exact lb_1
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff
def s_28 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_28 : Nat := 0x153f00005fff
def ep_28 : Nat := 0x4ac000000000000000000000002a000000a00000040c00000a0000001030000000000000150000005000
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_14
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff0000
def s_29 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_29 : Nat := 0x1117000013170000
def ep_29 : Nat := 0x200000000000000000000000006000000040000000600000206000011120000131200001114000010140000
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_21, s_21, 5, g_21), (m_5, s_5, 4, g_5), (m_22, s_22, 5, g_22)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_21
  · exact lb_5
  · exact lb_22
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7120e18325052a07140d1c113838710d3dda5a34716867128e19001f 7 127 3 7 10 1023 15 32767
def f_29 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 9 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 9 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff
def s_30 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_30 : Nat := 0x13175fff
def ep_30 : Nat := 0x4ce800000000000400a00000000002060a0000000000131200000000000010145000
theorem epk_30 : ep_30 = edgePack 0xffffffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 6, g_16), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_19
  · exact lb_21
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 6 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff00000000
def s_31 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_31 : Nat := 0x1117153f00000000
def ep_31 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_31 : ep_31 = edgePack 0xffffffff00000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_3
  · exact lb_2
  · exact lb_4
  · exact lb_6
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c04b14a04a04a044344028e033001 0x6a596a51395d595939555951d05d4859305548516b4a6a4a6a46392d592939255921782d4829782548215a5a3a563a45595a59563945693e6932881d4819881548116b4a5a5a3a563a3d595a5956694a6946393d483138294821781d4819781548114c5e835d33557a597a51395d59593955595139454849483a2036782e4822381a38165250395c4150645a34564b4e6a496a41394d894939458941485a20564839881e4812c347b24b6a3b594b3947a13b3937392f9123484b7047483b1037782f4823881f381b38174813001f 12 4095 5 31 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 14 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 14 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 14 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def g_32 : Nat := 0x1117153f13175fff
def ep_32 : Nat := 0x2004ac00000042800004ce80006002a000400a00006040c02060a0011121030131200001114150010145000
theorem epk_32 : ep_32 = edgePack fullMask g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 9, g_24), (m_23, s_23, 8, g_23), (m_31, s_31, 8, g_31), (m_29, s_29, 7, g_29), (m_26, s_26, 7, g_26), (m_30, s_30, 7, g_30), (m_25, s_25, 6, g_25), (m_27, s_27, 6, g_27), (m_28, s_28, 6, g_28), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_11, s_11, 5, g_11), (m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_5, s_5, 4, g_5), (m_9, s_9, 5, g_9), (m_4, s_4, 4, g_4), (m_20, s_20, 5, g_20), (m_3, s_3, 4, g_3), (m_22, s_22, 5, g_22), (m_15, s_15, 5, g_15), (m_8, s_8, 5, g_8), (m_6, s_6, 4, g_6), (m_0, s_0, 4, g_0)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_23
  · exact lb_31
  · exact lb_29
  · exact lb_26
  · exact lb_30
  · exact lb_25
  · exact lb_27
  · exact lb_28
  · exact lb_13
  · exact lb_14
  · exact lb_18
  · exact lb_11
  · exact lb_19
  · exact lb_21
  · exact lb_5
  · exact lb_9
  · exact lb_4
  · exact lb_20
  · exact lb_3
  · exact lb_22
  · exact lb_15
  · exact lb_8
  · exact lb_6
  · exact lb_0
theorem sub_32 : ∀ b ∈ bds_32, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x909484ef83c482c480c87f857e457e407e407e017c47749f7480728871066824654b6348592957c54da942eb3ae0331f304b26e623cc1a2710a606a800590001 0x156d40db660f9350589980949c03a4a01d2300e9080d47c03a3a01d1b00e8c8072720393101c968161980b09c0483602c1300e058158f40dc760262e827168138ac04c55055bd080dd8096bc04b5d04da7026d340749203a4101d1e80e8e40746a03a3101cbd0505d8132bc0395a034ab00e5480f29c0394a024a300e5080f27c0393d03c9e00e4e807272039380549b00e4d43c2680393201c9880e4c00b0ec0585e024230160d80b0680382601c0b0271f0248e006b7404db20491e0138e806b7c02c1a026d382469a04a3d03d1c8128d40f4620393902c1b036df00f6e004a7406d320160900f6f00db7406db20129f0074c803d6006db205c9f00f4f01627403d380549900b04803d6e04db781adb4386d61136904db381ad94366c61a36106d378129b4324d607a6906d33812994304c607a6106d2a8368fc1347609a370a11980e5640727e0393b01c9b80e4cc0725e0392b01c9380e48c136ca09b4e091a68128f40f47204a3503d1880e4d40969807b400852601e9201348807a4004e3582719c136d61136a04db3826d980769e03b4e01da68409ac1b4ce09a4f04d2582691c1348609a3f0251e8268ec0f47209a370251a8268cc0f4620396b01cb380e52c072920394701ca180e5040726e0393501c9780e4ac0724e039230363281ad940769404a3d03d1c8128d40f4620393d01c9c80e4d40726204b5c03da80429700d4b006a5403d280161700b04806c6b0723501b19c0d8cc06b6b035b380ed3c0769c03b4d0693583699c0d49e04a4d0352581a9240d48e04a450352181e9040d47e06a3b0351b81a8cc072d60396701ca780e5340727e0393b01c9c80e4cc072620392f01c9580e49c072460586602c270161300b07c0582606d2601e9201b48807a4002c1202d1ac138ce07b6b03db5012d9c1b6cc04b4f03da5812d1c0f68607a6b03d3501e99c1b4cc07a4f06d2701e92c0d49407a470352301e90c0f48403a3f01d1f00e8f4072d60396701ca780e52c0728e0394301c9d80e4e40726e0393301c9880e49c0724a0483602c13016090468d609c67111b5836d9c1b69e09b4b04da3874d0c074d603a6701d2780e92c0748e03a4301d1f80e8ec0746e03a3301cb580e5a8072ce1316601ca783c538072960394a01ca3830518072860394201c9f8284f8072760393a01c9b8124d8072660393202c330161380b06c0382601c0b0275d4138ea04b4d055a4812d141568205a5e0352d016958234a405a4e02d268169302349405a4908d240169180b48a05a4408d210169042348005a3e0251d0128d8234640894d01ca4822514072820382e01c0f036d3c156960db47055a18229941149e03a4b0452380e90c1147e03a3b0451b80e8cc0b2ca0c94f064a703252c0d2940c947034a303250c232840a93f03c9f0324ec092740c9370249b02a4cc0f2640382e036b7016d940d6aa04a6d03d348129940f4c20896d01cb4822594072c206c6b0363382adac1b6ce06b4f035a581ad240d68e06b43055a080e9ac114ce06a4f0452681a91c0d48a03a430451f80e8ec1146e03a33034b581a5a80d2ce0616602ca38165180b28a0693f03c9f01a4ec09274069370249b01a4cc0d2640392f01c970475b80b6d211b590253681e9a4094ca07a61044b680e5a4112ca0396101c0f0471ac138ce0ab6b06db3836d3c136960ab4904da382ad0c1568203a6b0453382293c1149a03a4b045238229141147e03a3b0451b80e8cc232d61196a08cb38105980b29e0594e02ca682a4fc0f27c0d93b0249d0364dc0926c0a93303c9900e4bc0725c0382e08e3584719c0f6d604b67025a7836d380f69604b4703da181ed08074d608a670452780e92c1148e03a4303d1f81e8f40747604a370451a81e5ac0f2d40796706cb301e53c1b29c0794b034a501e51c0d28c0794303ca10164fc0b27c0593d01c9780e4b8108d611c67055b5836d9c1b69e0ab4b06da382ad0c0b4d60726a02d338169980b49e05a4e02d258149280b48e05a4602d2180c9080b47e05a3e02d1d8128e80b46e04a3602d198088c8072d608967044a780e52c1128e039430449f80e4ec1126e0393301c1700e07bfc6b7f1357f612df9095fb047fca23be211be188cf002b76a157af89fd3c4ee4026eea13369097b244ad6224e921234382b9e80fcc806e5b02f1401382407c0202e0003f 16 65535 6 63 11 2047 21 2097151
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xca87950326164c0c80784330806043bb174da6902c6ae8b090f1e1e043c08588f84df003a105d5c91a4cf519c03206610cae50ce403d806040030000 0x764c8129102c2203a640b0480f581d9a838250178f8f91c025be373707a4f8229e0453a3c270744c8161f02c2205824704c8161102c1204b4e6e68412994251f07a3d1127a124d42c230483e0b05c0e0781f3f0bc7d158f22b1d60a3884b7e096fa12df045bd04b79116f012dd825ba84b74156e412dc5f9b804b4e1369412d19c9a104a7e094fa129f0253c84a75154e4129c5b13804a65072d2224f41c9c8493507262161f82c3e058460907c120b81c0f08a4c1349026910452005844158f4471d81e2f03c5d686f412dd825af06b5a096ac46d4825a704b4d0969826d2825a489b480968c12d1425a208b420968222d00252684a490948a129045cad03959152ac0e54454a30a9450927c224f4449e039390926a124c81c98839300b0ac161182c220483e0905c0e07825a60cb4809688c0d0025ae2c350214b81a960352a302500b0b8bd1b025b006a60072c0c09a9713304a4e074940e918252104a3e1529c0e5245ca1039411125a0e4a42492839210b08c120f82c170381e586d412d9825a706b4a0968c2ed08251f07a3d1127a0e4e4249a839310b08c120f82c170381e64af42b5d81e2f03c5d626f412dd825af04b5d096b81ad6825ac86b58096ac12d5425aa0ab52096a2b4d4025a706b4a0968c2ed08252f04a5d094b812964252a8aa52094a2ac94054af0a95d1529c0e5245ca1039411127a0e4e4249a839310b0bc161702c230483e0905c0e07866358cc67096d612d9c25a784b4b0968e12d0c453588a6a114ce3299845278ea4e114961a928452386a4611486229081d1f83a3e072d62259c44a78894e072962251c1ca18e94207276124e8249b84936072661249c2493049250b04c160901c0f5546ba68ce12dae91b504b67096cc12d3c25a704b4ba069412d1c25a304b4386684129ac253384a4f094961291c25218e96b6a2cecc53c74a5aa1471d286124fd489e8493b07272124dc249a8493307262124bc2495849270924616118241f0482e0b03c26dd139ae03b4c07698161302c1e03b4a0947a1e8e4251a87a310727a161382c1f0583c0b04c275d44e3a84b4d1569212d1455a083a4d074920e9141d208995e072b41a5581ca92614e0729a445301ca50394907290945181ca2a4144072840e5041ca00b13e07274124d81c990585e0b09c161302c1b038260702c131d46e2f0ac52096ea4ed784dad09b56156a40e9341d2283a3d074720e8d41d189015e072b4345581ca90794e0729a1e5301ca5049460728a125101ca10793e0727a1e4f01c9d03939072702a4d81c9a90934072640e4c41c980585e0908c160d82c1a038260702c1619108be039782c2e80e5c0a8b205874 15 32767 6 63 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7c98a96c934f289d83351a5c3ca849110faa1e24b3e257c0a42cfd31dc73a066e18d8117cd2e065b04b601681259e441c72583ab0700071c0e00007 0x4f1ac5e3392b6b256d44ad9c9db305b4f0b69c16d343d3584a670f4961e924252387a430f482128dc251a8e96b152ce2a53c5ca58a9471d2862a4fc449e8e93b072722a4dc449a8e933072621e4bc2495849270f2461b1ac9e3506c670d8cc1adac35b385b4f0b69c16d343d3584a670949e12934251f86a3b0d4721a8cc3d188996b132ce1a53c44a68694b072921a51c34a286943072821a4fc349d869370d2661e4bc2495849270f2461209866358cc67116d632da845b388b661169e22d3845a586b4a1168e1ad1845a18eb420f4d61299c252787a4b0948e1e90c1d1f83a3d072d6325a844b3889661129e0e52c44a3839430b27e164f82c9e8792f0f25c0e4ac1c9187922c48d78519c3db584b670969e1ed2c25a387b430b4d6169a82d33df2660b49f789382d2585a4a0b48f749182d2185a421d2d62a59c54a78e94b1528e3a50c3c9f8493b0926e1e4cc2c978592d0b2560e4a42c93dc1250b2460e484241b048260948812918251f0892d07252224941c90cc348096891c9d0852e04a4c0b0881609025a64c340094881611025a74e3420947c1e8f42c230483e0b05c160785eba8bc75096bc1ad6825ab4f3520969c12d3425a65a34a0969364d2025a304b450968960d0825a0cb3400949b5c9282524d62480948c12914252204a411529a0e52454a2839411927a0e4e4249a839310b0ac161182c220483e0905c16078252704a3e1125a0e4a44492839210b08c120f82c0f0be7e178d212df825be84b7c0d6f412de435bc04b76096ea12dd05db904b71a86e012d3835a504b4617684129f4253c84a75094e22a5f41cbc8a975072e2324f41c9c849350726216118241f0482e0b03c12d9425a784b4b0968e12d0c253290a4f2149c4292c352510a470d48c4290e59213414f1d296c451c74a18493f09276124dc24999092f1125a3a4ac1c94909271124a3a48c1c90858460b03c1b5b825b286b55094da129a4253284a61112da0e5a444b2839610d8d61b19c25b584b670969e12d3425a384b45096861a9ac353506a67a24cc1291c252304a450947e128f84cb5899670d29e1a52c34a4869470d28626504249f8493b0926e124cc34978692d0d2560e4a43493889250d2460e48671a404b448e4e8129302c2a058440b049209902c2205824926e8429727126058540b06816092413205824924ca42938852684a3e9847a224b41c948892507242161182c13058240b03d249a02c220582490479208e24ab704b698e6b2129b4253484a65094c21296444b683969112ca0e585d0aa858360b03c3a9701d1e0e93811268161502c1a05824076b012d4025a40bb40074783a54044960e9200b0a8160f02c124f46b178ce12dac25b384b4f0969a12d2c25a384b459a4d72c9aa5133c62660949e12938252684a3f0947c3a5adc8b39194f172963a5245ca38e9431d282124fc249d8493709267144bc44968e92b072531049c44928e92307242161182c22058260b048160784dac3e3500969908d2025a23c3400b08812d96012706a4a0d48cf0908251f03929 15 32767 6 63 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ae991e488e47f2774e9740372c571c470c4695e67485fde552b534748ab47c34781474146c246c046033ca63c413a4830e626e81c6a1b8312a40a2207c9001f 0x8257a0bd7605c7a0bc768137a0db7604b5d06b5a06b5604b5504b4d05b4a07b4907b4805b4604b4504b448027a7f27604a5e04a5d04a4e04a4d04a4c06a3e06a3d0594d039490a9450394109939099310f92d039290f92503921058560584605826058240581e0bc6b0bc6707b6b04b6704b4f0bb4e04b4707b4307b4207a6b07a6a07a670da6604a4704a4605a3f05a3e05a3d0a96b0a9670a94f0a94b0a9470a9430793f0493b04937079330792f0792d0792b039290792708925079230392103e7e06c7d11c7906c7511c7111b7e05b7d0bb7c05b7a05b7905b7808b7605b7508b7405b7205b7105b7004a7d0fa7904a750fa710da6504a3d0aa3904a3505a31039690593d0393908935039310587e0587c05846058360381e08c6b0cc6a08c6708c660bb6b09b6703b4f03b4d0aa6b0aa6708a4f04a4d08a4b07a4908a4704a4508a4307a410aa3f09a3b09a370aa330396b089670594f0594e0594d0893f0893e0393b039330b9320892f0392b08927039230584e0584c0381e8546b0bc6705b6b05b6a05b67843668326b0da670da4f0ba4b0ba477e24305a3f04a3d05a3b7d23905a3704a3505a3305a310e96b7c1671194f0b94b0b9470e9430593f0593d0593b03939059377b13505933039310f92f0d92b0d9270e92305846058360581e0db4c07b4004a4407b480db440da7404a4c0582409b7403b4c099480894403b4c0893c099300584c06c6505b650da4f06a4b06a476f2430da3f04a3d7923b07a390da3704a357823307a310994f0694b06947099437713f0893d0993b03939761370893509933039310f92f0992b0d9270992304b5c07b5010a5c05a5804a5407a50058340582406c7506b7505b5e13b5d13b5c04a5d05a5904a557125106a496e24104a3d7423904a356c2310995d0395905955039510994d069450993d0393909935039310585e0584e0583e0583c0582604b7505b5e04b5d04b5c05b5904b5505b5207b5107b500db4e6d34204a7505a5e10a5d10a5c05a5a05a5905a5805a5605a5505a5405a5207a5107a5013a4e06a4a06a466c2420a95d0395905955039510f93d0d9350f92d039290f925039210585e0584e04836058260582407b4804b4404a4c07a480da4407a40058247146b06c6707b6b07b6a04b670db6604b4f06b4b06b4a04b4706b4607a6b07a6a07a670da6604a4f04a4e05a3f05a3e05a3d0996b0a9670994f0694b06947099430793f0493b099390493707933079310792f0792d0792b03929079270892507923039210483605826058246b27412a4c0582413c5c12a5c13a5c0582412c786b468058746f57a05d766e47a06c766d37a0db7604b5d05b5904b5504b4d06b4a06b4604b456c27a6a27605a5e12a5d12a5c04a4e04a4d06a3e06a3d0995d03959059550395109939099310992d039290992503921058760585e0584e04836058260582405b7c08b4e04a3d07a3904a3507a31039390584e0582603e7e05c7e05c7d05c7c08c7a05c7908c7805c7605c7505c746847205c716747006b7d09b7906b7509b7104a7d0fa7904a750fa710da6504a4d05a4904a450aa41039690594e0894d0894c03949059450594203941039400584e0583e0582609c6b06c6708b6b08b6a08b6709b6603b4f03b4e0aa6b0aa6709a4f06a4b06a4709a4308a3f04a3d08a3b07a3908a3704a3508a3307a310396b0996a08967089660394b0694a0694706946039430593705936059350892f0892e0392b08927039230992205c6b7546a05c6705c667336b06b677226b0da6705a4f04a4d05a4b05a4905a4704a4505a43702410da3f06a3b06a37692330996b661670594f6514d0594b03949059470594505943039410993f0693b06937099330f92f0992b0d92709923058660584e0583e0582613b4c05b4004a440bd750bc7504b4d6334a07b4907b4813b4604b4504b4407b4113a5e05a5a06a5605a5213a4e05a4d12a4c05a4a05a4905a4813a4605a4512a4405a4205a4105a400a94d039490a945039410592d039290c9250392104836048260be7e0bc6904b7d07b7904b7507b710ba7e05a7d12a7c05a7a05a7905a7806a7605a7506a7405a7205a7105a700ba4e05a4a06a4605a420a97d039790a975039710592d039290c925039210587e0587c048360482612b4e12b4d07a390893d039390893503931058360583405d6e12b6f06b6d12b6b12b6912b6706b6512b636036107a5904a3f07a3b04a3707a330a96f0896d0e96b039690a967089650e963039610a9550a93f0e93b0a9370e9330792f0492b0492707923 16 65535 6 63 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd7c0d295cadfc1e4b9a1b980b60ea7f9a40f9e578efe827274b76c6163a35bdf516a45ee3d62336833402fce24ec1b661a83135d0b6002250200018201020004 0x9c6d9f46a09c6609c6509b6e09b6d09b4e9f34d09a4e09a4207a3907a3103939039310392d039250583d1183a9e036058350e83409b5f09b5b09b5709b5304a5f04a5b04a5704a3f07a3e04a3d0395b03957039530393f0393b03937039330392f0392d0392b0392703925039230d85f0d8570983f098370482f048270381f0381709b5f09b5b09b5709b5307a5f07a5b07a5707a5304a3f04a3e04a3d0395b03957039530393f0393b03937039330392f0392d0392b0392a039270792603925039230e85f0e8570983f098370782f0782a07827078260381f0381709b5fa035b09b579d35307a5b04a5707a5304a3f9c23e07a3b04a3707a339b2320395b03957039530393f0393b03937039330392f0392d0392b03927039250e85f0e8570e83f098370782f048270381f0381709c6509b6509b4e9934d04a3d07a3904a3507a310393d0393903935039310583d0583509c6b09c6709b6b9836a09b6709b6603b4f03b4e03b4d07a6b04a6704a4f07a4b07a4904a4707a4307a4104a3f04a3d07a3b07a3904a3704a3507a3307a310396b039670394f0394b039490394703943039410393f0393d0393b03939039370393503933039310392f0392b039270e8670984f0e84d09847098450983f0583d09837058350782f048270381f0381706c6506b6503b4a06a4e06a4204a3d07a3904a3507a310393d0393903935039310583d0583506b5b06b5707a5b07a5704a3f03a3b03a330395b039570393f0393b03937039330392f0392b039270b8570683f068370782f078270381f0381706c6b9646a06c6706c6606b6b06b6703b4f03b4e03b4d07a6b04a6704a4f06a4e04a4d06a4b06a4904a4704a4506a4306a4207a419524004a3f06a3e06a3b06a3904a3706a3306a3207a310396b039670394f0394d0394b03949039470394503943039410393f0393b039390393703933039310392f0392b039270b8670684f0584d06847058450683f0b83d06837068350782f048270381f038170cc6b09c6704b6b07b6a04b6704b6604b4f04b4b04b4704b4307a6b07a6a07a670ca6607a4f0fa4e07a4b06a4a07a4706a4607a4307a420396b039670394f0394b03947039430393b0393a0393903937049360392704926039250c8670d84f098470483f048370782f0582d0782a078270782605825058240381f03817ac46b09c6707b6b04b6704b4fab34e07b4b04b4707b43aa34203a6b03a6703a4f03a4b03a4703a4303a3f03a3d03a3b03a3a03a3704a3603a350396d0396b0396a03967a1166039659a1640394f9714e0394b0394a039479414603943039420393f9313e0393d0392f0392e0392d0e8670e84f098470783f048370382f038270381f0381d038170581505b5705b5605b5506a5f04a5d06a5b07a5906a5704a5506a5306a5106a3f06a3b06a3906a3706a3313a310695f0695d0695b03959069570895506953039510693f0693b06937069330992f0992b099270992305b4f05b4e05b4d0da4f0ba4b13a490ba4713a4313a410da3f04a3d13a3b07a390da3704a3513a3307a311194f0b94b0b9470e9431393f0893d0e93b0393913937089350e933039310f92f0d92b0d9270e923058460581e04b4f07b4b04b4707b4307a4f0da4e07a4b06a4a07a4706a4607a4307a4205a3f05a3e05a3d0a94f0a94b0a9470a9430793f0493b04937079330792f0792d0792b039290792708925079230392105c7e06c7d06c7c05c7905c7505c720bc7113c7004b7d05b7904b7507b710bb4e04b4d04b450bb4205a7e0ba7d13a7c05a7a05a7905a7805a7605a7505a7405a7206a7106a7004a4604a450da3e0ba3d0a97d0397905975039710b92d039290c92503921058460581e05c7e06c7d13c7c05c7905c7505c7213c7113c7004b7d05b7904b7507b7104b4d0bb4a0bb4604b4505a7e13a7d13a7c05a7a05a7905a7805a7605a7505a7405a7207a7107a7004a4e04a4d0ba3e0ba3d0a97d0397905975039710d9390e9310c92d039290c925039210584605826058240581e08b5f06b5d08b5b0eb5908b5706b5508b5308b5108a5f04a5d08a5b07a5908a5704a5508a5307a510aa3f0aa3b0aa370aa330595705956059550893f0393b08937039330892f0892e0392b08927039230a9220381e06c7d05c7905c7511c7105b7e09b7d09b7c05b7a05b7905b7805b7605b7505b7405b7208b7108b7003b4e03b4d04a7d05a7904a750aa7104a3d0fa3904a350ca310897d0397905975039710b94a039490b946039410b9360b9350584605836058340381e06b6d05b6905b650bb618a26d05a6905a6507a610896d039690596503961058360381e05c7e06c7d06c7c05c7a05c7905c7805c7605c7505c7405c720bc7113c7006b7d05b7905b750bb7103b4e03b4d04a7d05a7904a750aa710ba4e04a4d0da4c0ba4904a450ba420fa41892400897d0397905975039710b94e0c94d0b93e039390b932039310584e0584c058360381e05b6f9136d05b6b05b6905b6705b6505b639036105a6f04a6d05a6b05a6905a6704a6505a638f2610da3f8e23b0da378d2330596f8c16d0596b03969059670596505963039618b13f0e93b881370e9330f92f0d92b0d9270e923058360581e04b4c05b400ba4406d7505c750bc7406b750ba598225104a4d0ba4904a4505a4104a3d8623904a35802311195d0b9550594d039490b945039411193d039391193503931058560584605836058340581e05d6e0bb590ba6f04a6d0ba6b07a690ba6704a650ba6307a610ba3f0ba3b0ba370ba330b96f0896d0b96b039690b967089650b963039610b93f0b93b0b9370b9330f92f0d92b0d9270e923058360581e04b750db5e8135204b4d07b4904b4505b4104a7513a5e06a5a06a568025205a4e05a4d05a4c05a4a07a4907a4805a4610a450ba4405a4205a4105a400594d039490a945039410f93d0d9350f92d039290f9250392105856058460581e07b480bb4405a4c058240bb7c04b780bb7405b70 16 65535 6 63 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8543830980c980427d0d7d007c437c407c40790d69fd668d5e225134510050044f434b8f412a356f26bb258423882341204c20401a19161010d505ad00160000 0x9d74b627404a4c09c6504b4d04b45b926504a4d0894d08945039390393109d6e04b6d04b6509a6e0ca6d0896d089650393903931b73740ca5cb72650ca4e0ca4d04a3e03a3a03a3604a320792d0392907925039210582d0582504c78b9468b7268b756e04b69b635904a6d04a6904a6504a610896d0396908965039610586d05865be46bbd46a09c67bc46604b6bb336a04b6704b6604b4f04b4d04b4b04b4704b4504b43bb26bba26ab8267b526604a4f04a4e04a4d04a3f04a3e03a3b03a3a04a3703a3604a3304a320396b089670894f0894d0394b0894708945039430493f0393b0393903933039310892f0792d0392b03929089270892503923039210d8670d84f098470483f048370d82f0582d0d827058250381f0881704b650ab4d0ab4504a4e04a4d0aa3a0aa360894d0894503939039310792d0792504b4f04b4e04b4b04b4704b43b334204a650aa4f07a4b0aa4707a4304a3f04a3e0aa3d0894f0394b08947039430493f0493e0793d0792f0392b0392903923039210d84f0d8470483f048370782f0a8270381f08817c546bc346704b6bc236a04b6704b6604b4f04b4e04b4bbf34a04b4704b4604b43b434204a6bb226a04a6704a6604a4f04a4b04a4704a4303a3f03a3e03a3d0396b089670894f0394b08947039430493f0493e9313d0492f0492e0392b039290392304922039210d8670d84f0d8470483f0583d04837048350482f048270381f0881709c7409b74b035c03b4c06c7409b7403b4c09c6509b6503b4a09a4e09a4204a3d07a3904a3507a310393d0393903935039310583d0583509d7509c7509b5e09b5204b4d07b4904b4507b4103a4d03a4903a4503a4103a3d03a3a04a3603a3503975a41740995e0395a0695603952af14e0394d9814c0394a0394903948ae14603945ad1440394203941039400c93e0393d0392e0392d0584d058450381d0581509c6b09c6704b6b04b6704b4f07b4e04b4d03a6b03a6703a4f03a4b03a4703a4303a3f03a3d03a3b03a3703a3503a330396d0396b0396a03967a3166039659c1640394f0394b0394a0394706946039430393704936039350392f0392e0392d0d8670984f098470483f048370382f038270381f0381709c6b09c6707b6b07b6704b4f04b4e04b4d03a6b03a6703a4f03a4b03a4703a4303a3f03a3d03a3b03a3a03a3707a3603a3503a330396d0396b0396a03967a2166039659b1640394f0394d0394b0394a039470694603945039430393f0393d0393b0393a03937079360393595134039330392f0392e0392d0e8670984f098470783f0783a07837078360382f038270381f0381709c7c9947006b7409b649947809c74a546809c6406b7c03b6803b640e83403a6409c6503b6503b6409b4e9934d07a39039390583d1183aa7036058350583409c6e06c6d06c65a546203b6e03b6d03b6c03b6a09b6606b6503b6209a4e09a4204a3d07a3904a3507a310393d0393903935039310392d039250583d0583503d6e06b6d06b6509b5909b5504a6504a5904a5507a3e04a3d0396903959039550392d039250d85503d6e06b6d06b6509b5909b5507a6d07a6507a5907a5504a3e04a3d0396903959039550392d0392a07926039250e8550782a0782603d6e09b6f06b6da936b9836909b6706b65a8363a6361a435909b5507a6b07a6907a5904a5504a3fa323e07a3b04a3707a33a22320396b0396903959039550393f0393b03937039330392f0392d0392b03927039250e86f0586d0e867058650e8550e83f098370782f048270381f0381709c6e09c6d09c659f46209b6609b6509b4e9f34d09a4e09a4204a3d07a3904a3507a310393d0393903935039310392d039250583d05835 16 65535 6 63 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf50ff24be3bbd86dd4cec737bb30b06ba3359f8e9c0e94dd8737864386017c2870ae66a858f754d045fc38f4388135cb35032aaa26cf1c6a136411870e4d0039 0xfd6e07b69df35904a6d07a6904a6507a6104a550896d0396908965039610586d058650f85507b4e07b4d04a6507a3d07a350894d089450493d049350392903921e046b09c670fb6b0fb6a0fb67de36607b4f07b4e07b4d07a6bdd26a04a670fa6604a4f07a4b07a4904a4707a4307a4104a3f04a3d07a3b03a3904a3704a3503a3303a310396b089670894f0894d0394b0894708945039430493f0493d0393b03939089370493503933039310392b039290492703923039210f8670f84f098470f83f0583d0f837058350782f048270381f0881706c6b06c6707b6b04b6704b4f06b4b04b4706b4306a6b06a6a06a670ca6606a4706a4606a4506a3f07a3e06a3d9523c0396b089670694f0394b06947039430393b04937039330692706926089250b8670684f068470783f048370682f0582d0682a068270682605825058240381f0881706c6506b6506b4a04a6504a3d07a3904a3507a310893d0393908935039310583d0583506c6bda46a06c6706c6606b6b06b6706b4f06b4e06b4d07a6b04a6704a4f04a4d03a4b03a4904a4704a4506a4303a4104a3f06a3b06a3904a3706a3307a310396b089670694f0494d0394b03949049470494503943039410693f0893d0393b0693706935039330392b04927039230b8670684f0584d06847058450683f068370782f048270381f088170cc6b09c6707b6b07b6a04b670cb6604b4f07b4b04b4707b4307a6b07a6a07a670ca6607a4f0fa4e07a4d07a3f07a3e07a3d0396b089670894f0394b08947039430393b039390493703933039310792707926089250c8670f84f098470783f048370782f0582d0782a078270782605825058240381f088170cc6b0cc6707b6b07b6a04b670cb6604b4f07b4b04b4707b4307a6b07a6a07a670ca6607a4f0fa4e07a4b07a4a07a470ba4607a4307a4203a3f03a3e03a3d0396b089670894f0394b08947039430393b0493a039390493704936039330393104927049260492507826058240cc6b0cc6707b6b07b6a04b670cb6604b4f07b4b04b4707b430ca6b05a6705a4f0fa4b05a470fa4303a3f04a3707a330796b0796a079670c9660794f0f94e0794b0794a079470f94607943079420393f0393e0393d0386b088670884f0384b08847038430383b0483a03839048370483603833038310882f0382b0482704817048160481509c6509b6504a3d07a3904a3507a310593d0593905935059310883d03839088350383109d6e09b5904a6d07a6904a6507a610596d0596905965059610886d038690886503861d535bd435707a5b04a5704a3f07a3b04a3707a330595b059570593f0593b05937059330392f04927059230385b088570883f0383b08837038330382b04827038230581f0381b04817e746be646707b6be536a04b67e436604b4f07b4b04b4707b4307a6be226a0ca67e12660fa4fdc24e07a4bdb24a0fa47d924607a43d824203a3f03a3e03a3d0396b089670894f0394b08947039430393b0493a03939049370493603933039310492704926049250f8670f84f0f8470783f048370782f0582dd702a0f827d602605825d30240381f0881709b7410b5c03b4c03b4c09d7509c7504b5e09b5204b4d04b4904b4504b4103a4d03a4903a4503a4104a3e03a3d03a3503a320995e0395a0695603952d114e0394d0a94c0394a0394903948d0146039450a94403942039410394004936039350392e0392d0584d058450381d0581509c6b09c6707b6b0ab6704b4f04b4e04b4d03a6b03a6703a4f03a4b03a4703a4303a3f03a3d03a3b03a3703a3503a330396b0396a039670a9660394f0394b0394a039470694603943039370a936039350392f0392e0392d0d8670984f098470783f0a83a0a8370a8360382f038270381f0381703d6e09b6f06b6d0ab6b0ab6909b6706b650ab6310b6104a6704a6504a5504a3f04a3e04a3b04a3704a330aa320396b03969039590393f0393b03937039330392f0392d0392703925039230a86f0586d0a867058650d83f098370482f048270381f0381709c6b09c6709b6b0ab6a09b6709b6603b4f03b4e03b4d04a6b04a6704a4f04a4d04a4b04a4704a4504a4304a3f04a3d04a3b04a3904a3704a3504a3304a310396b039670394f0394b039490394703943039410393f0393d0393b03939039370393503933039310392f03927039230d8670984f098470983f0583d09837058350482f048270381f0381706c6506b6503b4a04a4e06a4204a3d04a3904a3504a31039650393d0393903935039310583d0583506c6bcb46a06c6706c6606b6b06b6703b4f03b4e03b4d04a6b04a6704a4f04a4e04a4d04a4c04a4b04a4904a4704a4504a4306a4204a4104a3f04a3e04a3d04a3b04a3704a3504a3306a320396b039670394f0394d0394b03949039470394503943039410393f0393b039390393703933039310392f03927039230b8670684f0584d06847058450683f068370482f048270381f03817cf46b09c6704b6b04b6704b4f04b4e04b4b04b4704b43ce34203a6b03a6703a4f03a4b03a4703a4303a3f04a3e03a3d03a3703a3503a3303a320396b0396a03967cd1660394fcc14e0394b0394a03947ca14603943039420393704936039350392f0392e0392d0d8670d84f098470483f048370382f038270381f0381d038170581504a4404a4604a3e03a3a03a3604a320792d0392907925039210582d05825b62740ca5c04a4c09d7509c7504b5e06b5a04b59c135804b56be35204b51bd35004b4e04b4d04b4cc834a04b49c734804b4604b4504b44c634204b41ba34004a4d04a4904a4504a4103a3e03a3d0894d0394908945039410493e0c93d0492e0392904922039210584d058450583d0483504a4e04a3e03a3a03a3604a320493e0393904932039310792d0392907925039210582d0582509e7e09c6904b7e04b7d04b7c06b7a04b7906b7804b7604b7504b7409b7204b71c437004b4e06b4a04b4906b4804b4609b4204b41bc34004a7d04a7904a7504a7103a3e03a3d0897d0397908975039710493e0993d0492e0392904922039210587d058750583d0483504b6504b4f04b4b04b4704b4304a650ca4f0ca4e0ca4b06a4a0ca4706a460ca43ba24203a3b03a3a089650894f0394b08947039430493f0393b039330892f0792d0d84f0d8470483f048370c82f0582d0c827058250381f0881706c6504b4d04b450ca4606a450894d0894506d6e04b6506b5504a6d04a6904a6504a610896d0396908965039610586d0586506c6bc146a06c6706c6604b6b04b6704b4f04b4d04b4b04b4704b4504b4306a6b06a6a06a67c026604a4704a4604a4504a3f04a3e03a3b03a3a04a3703a3604a3304a320396b089670694f0894d0394b0694706945039430493f0393b039330692f0692d0392b03929069270892503923039210b8670684f068470483f048370682f0582d06827058250381f08817 16 65535 6 63 11 2047 20 1048575
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9258924091c28bd88bc08b038653864086408640864084c67c237c007c0072a669a45e6d5cc64e3b41344043400135e92aad212617a6139009a800a400020000 0x4b65055ad03ed581f69c0ab4202532c04978154b500256055293fc9380d49406a460552100e5281528c0393d01c9a80e4b4072520392501c908160b40b04a039380449a02ada81f6cc0fb5e025ae812d54156a40aa6a7e933012958094aafc24e0352501a918114840aa3e0551e80e5281528c0392d01c9480e494072420582d02c1282a5100727008934025ae82ad681f6ac04b55055353e8998094bc04a5d7c92702a8f81547a0394a054a300e4a40b05a0a82a054130160941d0480aa5a0652b00e4e80726c0392901c90bdd1a8138cc0ab6a07db3012d340d69406b46025a282a9a9ec4ccf525e0452d3d0958154a404a4e0252681a8f80d47a0394a034a300e4e4072620392d01c9500e4a4072500a92601c92bcc490072420582d0541502a0980b04a0e82478a2dbc115c0d6b606b57035a581a96c0d4ae06a4b01d1f80e8f80747a0a95b07cab83e53c152960f947054a181a4fc0d27c0693b0349b81a4cc0d2640692f0349581a49c0d2460b85705c2782e11c0d07e0683e0341b81a0c80d05e068270540f82e05e1a8b708457819ad826d5e04696fe25b07d2b83e93df64960fa477c12183e8fc1347609a377911980e56c072ae0394b01c9f80e4ec07274039377789b00e4bc072560392701c9183a15c1d09e0e8470741f8260dc1d05e0e82701c0f80e05c138d606c67045b5822da8116ce09b660553582a99c1349e06a4b0352382690c1147e04a3d0451d81e8e41146e04a350451981e8c4072d60396701ca580e5280729203947034a300e4dc0d26c0393501c9780e4ac0724e039230643382613c0d08e0883f02c1e8220dc0b06a0a82f0541380e07c0702e04b4c03da00329300f4900fa4403d203b11ac138ce07b6b03db5012d9c1f6cc04b4f07da701ed2c0968e07b4303da101e9ac0f4d407a6707d3301e93c1f49c07a4b0252501291c0948c07a4303d2100e8fc0747c03a3d01cb580e59c0729e0394b01ca380e4fc072760393901c9b80e4cc072620392f01c9680e4ac072520392701c9280e48c072420e8670742782611c0f07e0783d0241b83a0d40f05e0582d03c138160940703e038178ea3582719e366d60fb6707da7826d2c1368f1734301d3580e99c0749e03a4d01d2580e9280748f1524601d2280e8fc0747603a3701d1980e5ac072d403967870b300e555dc2a80394f768a700e5340727eeb13e01c9d80e4e80726e0493601c9980e4c80725e0392e01c9683a19c1d09e098470741f83a0dc0705e0382701c0f80e0740702e058156f9ba032d700f69807b4c04eba8271d40969a07b49025a281ed05c04bc06a5a0352b032949d249c0ca4d07d260329280f49207a48741230329141f4880ca4203d2081e9000747c03a3d044a680e5241128a039410249d00e4e40926c03931024930124940b09a0584502c168320a81904c058256a8120279f8138d204b7d03dbc812dd40f6e209a7e0653e83e9f00d4f407a790353c01a9d8134ea06a7404d3901e9c40f4e009a4e0352501a9181348403a3e01d1e8265f8112fa0897c01cbc8225d4132e40397101cb80124e8072720493601c988124980924a0587d02c3a8160b4190540c82602c12b500900f6ca07b4f6e9a701ed2c0f68e07b4303da10129940f49e07a4b03d2381e90c0747603a3a044a780e52c1128e039430249b8124d80926a0392b03c9500e4a40f24e0792601c9180e4841f09e0f84703c1f81e0e80f06e0783603c1781e09c0703e08817026b7012dbc096d604b67025b18129bc094dc0ca6d03d2c8328fc1f47c07a3b0651b81e8cc194640396b01cb481259c072c603961044aa8224fc072760893701c9981249c0924c049250243781219c1b07e0d83703c178320a81904e0c82601c0f82205c0f69c07b4d03d2481e9040947a07a390251a81e8c41129a089450449e80e4e41126a0393102c1e8160d4096ca04b4f03da5812d1c0f68607a6503d27b8c9380f49606a4a03d2381a9180f48607a4203d1f81e8f80f47a0894f01ca582251c072860393b0249b80e4cc0f24e079260449283e13c1f08e0783f0241b81e0bc0b05a0782a03c1381e0980b04a0582401c0f82205c0fadc0cb6f035b6832dac1f6d20cb67035b2832d8c196c203a6b01d3481e9640947e07a3b0251b81e8cc092ce04965044aa8224fc072760893701c9980e4ac0924e03923064378161b4190ce0586507c1f83e0dc0f05e0482701c0f82205dbe8e807b48 16 65535 6 63 11 2047 21 2097151
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd13749ad64cef09c85312242838bf65ae9eb53c025c749888e151a0a08b2e4c5030a0013c126064a0868b0d00198232045e1855a01a402040400002 0xed28072ab04154044a700e5341127c0393d0441f0220c80daea06c7504dacc68d440969a0ab49025a282ad04074ba03a5a0352b00e9540749a03a4a01d2480e9223e48c03a458f12200e5d6262e803965818b2026578072ba0c94e01ca6822531d827c0393a0249b00e4c80725c0392d02c268161140703a0581501d24022911fe2c80894c01ca401e510072800793c0249a0131d41f8bc0ac52025bac70d780d6b406b56055a900e974074b40aa5601d2a80e9340748a03a3d01d1c80e8d407462039657f0b202a578072ba0794e01ca681e530072940494601ca2812510072840793e01c9e81e4f0072740393901c9c02a4d80726a1093401c9900e4c4072600392e01c968160f40b06a0381d02c0abdc590092680c97c01cbc0325d0072e1101647b0aa01e4f0092680ab6a065b300e9280748c03a3901d1880e5a8192cc03955798aa0225380729a0793e01c990224b80725b1a57a04ebb02b1e81f8ec04c5d0362d01b158098aa0ab7a8c9bb012d78096ba06b4e035a680e974074b406a5601d2a80e9240748203a3d01d1d00e8e4074700aa3601d1ac608d0074620397a878bb00e595e42c80995e01cae81e5380729a0794c01ca50125180728a0494401ca101e4f80727a0793c01c9d00e4e4072700493601c9a8124d0072640393101c9800e4b80725a0583d0541d02a0d80b06a0e83401c0e816054136b609b570352d81a95c0747e03a33054ad83e55c1327e0993b04c9b8264cc0d25e0692b0349381a48c170ae0983f04c1b81a0bc0d04e0a81f05c0b81b1ac0d8ce06b6b035b380ed3c0769c03b4d0553583e99c0d49e06a4e0352581a91c0d48606a420351f81a8ec0d46e06a3301cb580e59c072aaef15401ca781a5380729b1614c01c9f81a4f80727a0392f01c9580e49c072460b8670342781a1380d08e068420341f81a0dc1505e0b82701c0f80e05c0947a04a3501c9d00e4e62826c0583d02c1a83edf00f6e004a7407d3201ede01f6e80fb640253e00e99007ac007b78025ba03ed90214f807a780653a01e9c2204c8039280649203a09007adc0cb6b045b4c4cd641f4de04a6d8913581e9a41f4ce04a658893181e9841f4aa0fa3f04d1d8268de1e4660396b01cb480e5640727e0393b01c9b80e4bc072560392701c9183a1bc0b0da0e86702c3283a1541d07e098370741783a09c0703e03817862b2c311941969204a4d05524812914154820394901c9d3c44d80b09a05845035b600e520072700893401c9d0224da18add0c4590c5b701adb4136d808b69035b2c2cd8a146c3093600253682a9a4094ca0aa6101cb680e5a4072ca0396101c9d3c04d80b0da0586501c9c00e8f0074740882e0441101b194198b406b650c5af022d6a0e6ad0635204d24bdc9040947a0aa390251a82a8c40729a0394a034a300e5140727a0393a01c9c80e4e20a26c039358209a0160f40b06a0cc6a04e33022da8196cc04a3d0551c8128d4114620394a034a30224d80726a1693402c1e8220e81106c058350741a00e5200727008934 15 32767 6 63 11 2047 21 2097151
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x95c29113817f81407d507d017c8278127800748e6e986d846d806c456c406c0165d965c065c05fd853f04a27431c3c1c2e772b4c241d1fd11a950f6d01390004 0x3b6c03d1c01f5b80d6da04b69035b2812d867c6b206a6903d2ccb08f80f4640896d01cb4822594072c20895503c968224940b0da05865a023581b19c0f6d607b6a025b3cfcd980969f2b34e035a581ad280968e06b4603da181ed080f4d607a6a03d33cf49980949e04a4e01d2580e9280d48e03a4603d218129080d47e06a3e0351e80e5ac112ce0894f01ca580e50c0f27e0793d01c9d80e4e40926e0893501c9980e4c40f25e0792d01c9580e4a40f24e0892501c9180e4841f0ce0b84f0342381e0fc0f07a048371581a81e0bc0b05a0782702c1280e07c1102e06c65035b2ce09940947a07a399d91a81e8c407292039410449e80e4e4072620b84d034228160f40b06a0583401db601e8e00fadc06b6d025b481ad96726c33835903d2ccb08f80f4640896d01cb4822594072c20895503c968224940b0da058659b1b5016d980969c06b4a02da302ed081127a0393902c9a80e4c40b08c0583e02c1700e07a746b606b5703d2dcdc95e5647e03a3b0351b81e8cc072b6089570449f80e4ec072660792f01c9582249c072468905705c1f81a0dc0f05f3502701c0f82205e648e9303480251e01e8c2608f132468025264b49001b09806a60055b5012d980d69404b46981354bc9980749404a420251f00e8e80747203a360251901a8c40d4600694e034a100e4e4072620792d01c94812494072420582d02c12812daa5a6cc06b4e025a681e9aa584cc03a4a01d2480e9180948203a3601d1a80e524072820493d01c9c8224d4072620392901c9082e1340d08a0483d02c1accd5e80daec03c5e01e2e812dea626ec06b5e025aecb8d700d69c04b4d0553d0129d8094bc04a5d0252e012964094aa06a5202528cac9400d49404a49025230129040946c04a35034af0265740d29c03949034a100e5040927a039390449a80e4c407252039210342f0161741b0b8058550342902e1340d08a0483d02c1a81b1ac0d8ce06b6b035b380ed3c0769c03b4d0453582299c0747e03a3e01d1e82a5ac152ce0694f034a701a52c0d28e06943034a101a4fc0d27606937034998224bc11256089270449182e19c0d09e0684e0342381a1080d07e068370441782209c1503e0a81702dad82ed5c0d4b606a5701d1f81a8dc0b4660495b054ab8164fc1526e049330349780e4ac0d24e0492301c2d82215c0b07e0883701c1981a0bc07056038230240f80e06c1102e0381302dad82ed5c0d4b606a5701d1f81a8dc0b4660a95b054ab8164fc1526e059330349780e4ac0d24e0692301c2d82215c0b07e0883701c1981a0bc07056038230440f80e06c1102e03813036358331a80d8ce06c6602db582ed9c0d4d606a6701d2780e9380749a03a3f0351b8168cc152d60a967034a781a5381529b2814c034a581a5240d28e06945034a181a508152832714002c9f82a4ec1526e059330349781a4ac0d24e0692301c3582219c0d09e0684e044268160fc1106e038330341781a0b8070560382901c1181a088070420881f01c0d82205c0702606b65035328169380b48c05a420249682a4a40924a0a9210441680e0a40704205b5b02dabc9496c0d4ae03a3f02d1b8168cc152b60d95702c9f8164ec0b26e0593306c9781a4ac0d24e0a92301c2d82215c0b07e0583701c198220bc07056038230440f80e06c1102e03813035ad81ad5c094b60aa570351f80e8ec0d46e04a3301cad82255c0d27e0393b01c998124bc072560892701c9181ad6c0d6ae0aa5b0552b81a8fc0747606a370351980e56c112ae0693f0349f00e4ec07272039330349900e4c41125e0392b0449380e48c0d8d60cc6a0363381b1980d6d606b6701da780ed380769a0aa6b0553381a93c0d49c0aa4d9192601a92c0d49206a470352281a90c0d4840aa419112001a8fc0d47606a370351980e5ac112ce0694f034a70225340d27e0693e01c9d80e4e4072660693201c988224bc072560892701c9181a1380b0980cc6ba723501b19e968cd4836b035b380ed3c0769c03b4d05535d1499c1549f4424e02526d089300d496db2490352381291415487412429e120cd09025447e06a3b0351b82a8cc072d608967044a7ca4539da29a0893f9489f00e4ec07272039338a89900e4c41125e0392b0449380e48d100ce0b84f93027016136480980684702c22c841081707e06837054178a809c0703e0881701da64505d20a2c80893c 16 65535 6 63 11 2047 21 2097151
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf5ebf01b3aeb380b302a7309d679c059ac59a8199068fe582f48107723c65b25ca45659521146ed4681440a3ae53652350528b21c32194b135806f204890012 0x1b5d40d8ea06b59ad9a8812d341569204b45055a081a978074ba03a5501d2900e9340748a03a41034ab00e5541928c03945064a25444f8072740493601c9900e4b80725a0584d02c2280e0740b02a0a9440263a83f178158a404b75ae9af01ad680d6ac0ab520552f00e974074aa03a5201d2680e9140747a03a3901d1a80e8c4152ac0395503ca700e5340f2980394a024a300e514092880394203c9f00e4f40f2780393a01c9c80e4e01526c039350849a00e4c8072620393001c9700e4b40b07a0583501c0e8160565e2e955164adabd01b5d8158f40fc760262e81b1680d8ac04c55055bd568dd8096bc04b5d035a701ad340d4bc03a5d01d2a80e9480749203a4101d1e80e8e40746a03a3101cbd5505d80d2ac0395503ca700e5280729203948024a300e50807282039400549b00e4d65c2680392e01c968160f4150740a83602c1a83a0d00703a058150363581b19c116d609b6701da780ed380769a0aa6b07d3381a93c0d49606a47035218228fc1347609a370451980e5ac072ce03947034a300e5140726e0993601c9ac584d00725e0392b01c9380e48c170ce0684f034238220fc1306e0a82f05c1380e07c0702e0fb7c03db80129d01f4c80e82403dbc03edd01f6c804a7c01d3201e940096f807b7007db24bc9d2aa4c80e82401eb701ad9c0d6ca06b5507d378129b6ae4d607a6907d33812996ac4c607a6107d2a83e8fc0d47606a37aa11980e5ac072d20395901c9f80e4dc072660392f01c9580e49c072460e86f02c3683a19c0b0ca0b83f0341b83a0bc1d04e0381f01c0b81b1ac198d406c670363301adac0d6ce0aa6b0553381a93c0d49c04a4d0252601a92c0d49206a470252281a90c0d48407a414a92001a8fc0d47606a370351980e5ac072ce0394f034a700e5340727e0693e01c9980e4c8072620392f01c9580e49c072460b8670342781a1380b09a0584c034238161140d0840683f0341b82a0bc1504e0381f01c0b81ed200968804a4c03d240329100f48005824a8a3581b19c0f6d607b6a025b383ed980969e06b4b035a5012d1c0d68c07b4303d3581e9a80f4ce0fa66025278129380d49606a4a0352381a9180f48604a4201d1f80e8f80747a0396b01cb380e53c0728e0394301c9f80e4ec072720393701c9980e4c40725e0392d01c9580e4a40724e0392501c9180e4841d0ce0b84f0342381e0fc0906e0782f02c1681e0a80f04e0782602c128160900703e03817af23581b19eb86d60fb6707da781ad2c0d68f5934301d3580e99c0749f5824e01d2680e91c0748a03a4301d2100e8fc0747603a3701d1980e5ac072d403967a98b300e51ea428c0394501c9fd404f8072760393a01c9b8124d8072660393201c9780e4b80725a0e86705c2781a11c1d07e0e83701c1780e09c0703e0381d01c0b8160540d8ca06b6501da580ed2a6649e06a4b0352382a90c1947e04a3d0551d81e8e41946e04a350551981e8c4112ca0894f01ca580e50c1127e0893d0449780e4ac1124e0392305c2781a11c1907e0583d0641b8160d41505e3202701c0f82205c0d69e0aa4f0552582a91c1548606a3f0351d81a8dc0d4660894f0349f80e4ec072660892f01c9582249c072460b84f05c2381a0fc0d06e0a82f0541380e07c1102e06a3f0351d81a8dc0d4660693f01c9d80e4cc0f25e0392b03c9380e48c0d07e0683703c1781e09c0703e08817036b701b1ba9a8d806b6f035b701adb40d4de06a6e025368129b00d4d606a69035338129940d4c606a6203d30d309800d47e06a3b0351b81a8cc0d2de0696e044b681a4fc07276039330449780e4ac1124e039230343781a1b80b0da0586c034338161940d0c40683f0341b82a0bc1504e0381f0440b81b1d00d8ca04a3d03d1c8128d40f4620694e034a100e4e40b07a058350363a80f178078ba06b75035af528d76926b806a5e0252ed0c9700d4b204a5503529500946744a004a3d0551c8128d4154620695e04cae81a538072920694201ca08224f407272039310342f0161764a0b8058550342902e1340d08a0583d02c1a812d380769403b46025a10129381548404a39044b282a5381f2840893d01c9c8124d4072620892d024928160f40b06a0fb5c0252e4e49401b0b8058340273f0131f80d8fa06c7c0263d0131e4098f004c760263a8131d0098e40ac71a3a3801adf4096f204b75a31b880ed380769a04a69025270129340949804a490252282a908094833f2400251f02a8c8112fa03979024ba80e5c4112ca0a94e054a682a4f8072720f93201c988224b40924a0587d0243a82a1380b09a0d84c02c2282a1080d8d60cc6a0363381b1980d6d606b6701da780ed380769a04a6b0553381a93c0d49c0aa4d4a92601a8fc0747606a370251980e5ac112ce0694f034a70225340d27e0693e01c9d80e4e4072660693201c988124bc072560892701c9182e19c0d09e0684e05c26ca01300d08e068450342148c1000d07e068370241782a09c0703e088170363281a9940947c04a3a0251b0128c81125a0392901c908160b40b04b4335b035ab81296c094ae04a3f01d1d8128dc094660395b044ab8224fc07276039330249780e4ac0924e0392306c2b82e0fc0d06e0482f0241380e07c1102e06c6b0663501b19c0d8cc06b6b035b380ed3c0769c03b4d0553582a99c0d49e06a4e055268129300d47e03a3b0351b81a8cc072d608967034a781a5381129a0693f0349f00e4ec07272039330349900e4c41125e0392b0449380e48c170ce0684f0342702e1364e098068470342281a10a440800683f0341b82a0bc1504e0381f0440b812d300f69004b4403da04f89d00949807a4807d2201e90009adc06b6d025b4812d96726c204a6e03d368128f8094640896d01cb4812594072c20895503c968124940b0da04865 16 65535 6 63 11 2047 21 2097151
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd64b5deb4c4b403b382b341aa64a6ce9c2b8d7b8bc6888d854d79ee764e6ca76b846b806a8464595a2951244f0846243d243b472eb32d841f3a1a530cb70032 0x6b57035ab01ad540d4be04a5d0352d81e9640d4ae04a550352981a9440d47e06a3b0351b81a8cc072b6039590349f8224f40d26e0693501c998224bc072560892701c9181a17c0b0ba0685702c2a81a0fc0d06e0a82f05c1380e07c1102e03e7e04e3e8231e8118f208c780463b0231d4118e808b7e04dbe81adf01169c08b4d0553e8229e4114ea0aa71055328128f41547204a350551880e5a41129a0894501c9cdb81f4110ea0583d02c1a82ad700f6980aa480252201ed30094780aa30b69ae0161100b07808b4f045a7022d36e849e09a4b04d2382a90ef847e04a3d0551d81e8e6f646e04a350551981e8c41129e0894d01ca582251c1128a0393b01c9c8224bc072560892701c9184613c1308f7a03f02c1ede40dc0b06a0a82f2081380e07c1102e07b4e03da681e9240f48204a3d03d1c8128d40f4620893d01c9c8224d4072620583d02c1a812d940969f7234e03da5812d1c0f68607b4203d3280e9900f49f7724e03d2581a9280f48e06a4603d2181e9080f47e07a3e03d1e82253c072960894701ca181e4fc0f27a0393b0249b8224d4072560392907c2783e11c0f07e0783d0241b8d80d40f05e0582d03c138160940703e08817026b78135b807ad603d69026b381358c09ac403d6101eb0012dbc096d604b67025b182ad7c116b608b57055a981297c094bc04a5b0252c81295c094a60aa52025288128fc0947c04a3b0251b8128cc154640496f024b700e5ac072d20496701cb1812588072c20893f01c9d8224dc072660492f0449680e4ac0924e0492501c918121bc090ce0a85f0442b8360fc1b06e0482f0241380e07c1102e04b4c03da401ed100968007a380251a01ad740f6b206b5503da8812994094c804a5d0252c812954094a20395902c2e8161540f69c04b4d0253280e9900d49406a460251b01e8d40927a0893501c948120f40b06a03e7e0363e82b1e40d8eb74471055bf012df6e66f804b7a025bc812de0116ec04b75045ba012dc8096e204b70055a7012d34094fc04a7d0253e0129e4094ea0aa7202538dc89c0094ca04a6404d250129240948c04a410251b0128d4072d20493d01c9c8224d4072620392901c908161f40b0ea0483d02c1a822d380d69406b46045a10129940949c09a420251e8128e40946a04a3101c9c8160f40b06a03e7e0263f0131f4098f808c7a0263c8231e0098ec04c750263a02b1c8098e370470035be826de40d6ea09b71025a7026d34094fa04a790253a8129c4094ca04a4e025268128f80947209a320251880e5a41129a03949024a280e5040b0fa0587502c26812116da8f009c7402dbe0160d0238f96d470035ba026d9007afc11b7d045bc822dd6dc6e205b6db61b4826d940b6c20aa7d0453c8229d4154e204a6d055348129940b4c20aa5501cac8161d80b0e80586602c1f0160980b02c03d6ebf9b7df8db4116d767369045b3d2cd96fa6c778361055378129b4114d6e226904533812994154c776261ba92adc48fc154776f2370551980e5641127e0393b0449b80e4cc1125e0392b0449380e48ed60de0586d04433816194f807e66037054178d409c0703e08817036ba8271d4138e803c5e01e2e81add40769403b4901da40129341349204a45065208128f41547204a350551881a568072b20695601ca881a5180d28a0993a01c9c80e4e01926c089350449a00e4c4230ba0985502c268161140b07a058350251e81e8e40946a07a31044a280e4e40b07a05835045b2822d3ed069c08b4d0552782692c1348e0aa430451f8128f41147607a390451b8128d41146607a3101ca582251c07286089370449b0224d41125e0392b0449380e48c2309e098470441f8160f41106e058350541782a09c0703e08817046b700edac076d209b5904d378129b4134d607a6904d33812994134c607a6104d1f8268ec1346e09a33044b381a594112aa0393b0449b80e4cc1125e0392b0449380e48c130de0586d04c338161941307e098370541784609c0703e08817025a600ed200768804b4001c9c0224d00b06804e7e0363e8131e4098eb65471025bf026df4136f804b7a025bc812de0096ec04b75025ba012dc8116e208b7001da700ed34094d204a4e055210128f80947a04a3c0251c8128d41146404a31065180125f8112fa0897c01cbc8125d4092e40397101cb80225941f29403949054a300e5041526c0a935044968124940b0fa0487502c1e8160d4136f807b7804dba022dc0158f409c7601e2f00f174096f56337604daf012d741169c04b4d03da600ed280769203b4801da3012d140768804b42025a0812d00154f404a760352d012964094ac04a51025268269280949209a48025230129140948804a410251b0128d40d2b403959034ab00e5440d28c069450249e8124e807272039380249b0224d4112680393101c9480e4841b0ba0985502c268161140907a0583503eb7012db4136d204b6504db0826d540f4d207a5904d1f01e8c8112da03969044b280e584112aa0792d044928161b40b0ca09c6b04e3381edac096ce04b4f04da701ed2c0968e07b4303da101e9ac0f4d407a67b093301e93c0749c07a4b0252501291c0948c03a4301d2101e8fc0f47c07a3d01cb582259c072960894701ca181e4fc0f27a0393b0249b8224d4072660792f0349680e4ac07252079270449280e48c072420f86704c2782611c0f07e0483703c178160b40f04e0582501c0f82205ed28d609c67045b5d9cda8136cf6636601da780ed380769a0aa6bb2133d8893c1349609a47055218228fc0947a09a3bb011c8268dc0946a08a336c11880e5ac112ce0394bac0a500e5241128f2914601ca180e5041126f29136a909a8224bc072560892701c91a2c19c2309e098470441f8160f41306e05835054178cc09c0703e08817 16 65535 6 63 11 2047 21 2097151
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8aca7fad7f417f407ec275e474c4740373c1708d708070806d4d6d016c826c416c40698b5bf75b815b415711540c4cdd3eb931f328e424911aa811a407a8001e 0x7d6e025b4e7cd640d4d207a59054b680e5a4152ca03961054aae851ac178ce07b6b03db5012d9f406cc04b4f025a681ed2c0f69404b4705da3012d140f4d607a6a03d33e789980949e04a4e0252681e8fc0f47c07a3d054b582a59c1529e0a94b054a382a50c0f27e0493b0549c8124dc0f2660793103c9781e4b40f2560a92903c9382a4940f2460792103c13016093366e99b26802c3e01f1e81b8ec04c5d03e2d02f158098ab9c37a02dbb012d780b69c07a7acd13b012978094ba07a4e03d2682a5240f2820a93d01c9c8164d4072620792d0549482a4940f2420587602c2f0161580b09c0484602c1f0160b80b0580581e02c0b01ed20096898f174024a601ade0096e81097c054228135b80d6da04b65024b701e5b72c2d80493e0249e80e1a4070c20a85503c0e82a057288d404c66025a701ad340929c0794dc98a60124f80927a0384901c2081e0741302b8e274035260125700f47007d6e025b4e3cd640d4d207a59c70ac82a1b4070d20a86501c3082a157308d79746703db581eda8096cf95366025a7812d340f69607b4a025a3e48d180968b9126b02d3381293c0b48f9024302d1f8128dc0f4660796b03cb501e59f1a2cc0494f024a70125340f27e0793e03c9e82a1ac150ce0a84f0542582a11c150860783f0241d82a0e40906e0783303c1882a0bc0b056058270541181e07c0f03a0781b0540c81e05c1502a0781303c088128d00f47806c65035b28128f71647407a3903d1c6288d80946a04a340249e8164e40b26a059310541e80e0e41506a03831036b701ad64094da06a69025328165b40b2ca0596104c3680e1a40d0ca03861c49ade20d5c0f4b604a570251f81e8ec0946e0595b02cab8124fc0b26e0593302c9781249c0b2460e85b0542b82a0fc1d0760a8370741981e0bc090560482703c1181607c0b0360581702c09f051af808ce07b6bdf9b5012d9f7a6cc04b4f025a681ed2f4669404b47db1a3012d140f4d7b526ad7933e9c9980949e04a4e0252681e8ff4a47da323dc28b582a59c1529f5914b054a3c5c50c0f27e0493b6709c8124dc0f266aa13103c97b604b4152560392905493e884940f24603921468339f813cd208e0783f0241b81e0bc0b05b9d02acc813e300980b04b870240e80f82a05c098ba09c5a04e2b013154096bc04b5d04da7026d34074ea03a4901d2080e8f40747403a3901d1c02a8d80746a0ca3401d1880e5d4132bc0395a034ab00e5480f29c0394a01ca480e5200928c0394201ca080e5000f27c0393d03c9e00e4e807272039380549b00e4d4192680393201c9880e4c00b07a0a83a0541b0160d41d0680381d02c0a80ed3c0769c03b4d04d2782692c1348e09a4304d1f8128f41347607a3904d1b8128d41346607a3101ca580e5240728e0394301ca080e4dc0726a0392f01c9580e49c072460984f04c238260fc0b07a0983702c1a83a0bc1d04e0381f01c0b81a8fc0747603a3701d1980e4fc072760393301c9780e4ac0724e039230341f81a0dc0f05e0782701c0f80e05c0769e03b4e01da681a93c0d49c04a4d0252601a92c0d49206a470252281a90c0d48407a41c192001a8fc0d47606a370351980e53c0729a0393f01c9d80e4e4072660393101c9780e4ac0724e03923034278161340d08e058450341f81a0dc1705e0b82701c0f80e05c0969e07b4b025a381ed0c0f49e0fa4e03d2581a9280f48e06a4603d2181e9080747e03a3e01d1e80e53c072960394701ca180e4ec072720393701c9980e4c40724e039250742782611c0f07e0483703c178160b40f04e0582501c0f80e05c1f69e09b4b04da3e14d0c074ca03a4f01d2580e91c0748603a3f01d1d80e8dc074660396501ca7e10538072960394a01ca3e08518072860394201c9fe044f8072760393a01c9b8124d807266039320742782611c1d07e0e83701c1780e09c0703e0381d01c0b81605407cfc08d7e04ebeda15f0116f408b79045bc022dd80d6ea06b7404db8822d58116aa0aa7d0453c8229d4154e20aa650252e82a964094aa09a5101cb480e5641127a0893508c3e8221d40b0ba05855 16 65535 6 63 11 2047 21 2097151
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xec8bd927d38bd380c915c900c881bd17a6ad9327918391809180918090037da57d807d017a06780475067481728460255a0c43ad3e0b29a909c00705008d0001 0x25b28128f80947a0396901cb082a5540f05a0782a03c130360972c04804d6e025b781adb4096d604b67025b28129bc094ddbe26d0251f8128f80947a0496f024b580e5a4092ce0496301cb082a5541527e0f93b0549b83e4cc0f25e0c92d0549582a49c1924a079230243781219c1b07e0d83703c17e800a81b04f9502606c0f82a05c0d8ca04b65035a56c89940949c04a4dd991e80e4e4072620b82aca0136cd1ab768cc04b4e025a6812d080f4d5b12660251f0128f4072920394103c968264a41324a0792103c1681e0a8170500782605c12e4c0901b0d9b935bdc1ab81a96c0d4ae04a3f0251982656c132ae0993f04c9d8264dc132660692f0349581a49c0d2460b85705c1f82e0dc0d05e0682704c0f82605c098d7bc46a026338131980d6d606b67025a7812d380d69a07a6bd813381293c0949dba24ddb9260128fc0947c04a3d04cb582659c0929e0494b01ca481251c09286039410349f81a4ec0d26e0693303c978264ac1324e0792305c3381213c0908e0683f0341b81e0bc170540b827c901302607c1302e04b4f03da5812d1c0f4ca07a4f0852701e9340f47e07a3e03d1e82a53c152960a947054a181e4fc092760493703c9981e4bc0f25a0792b01c9481e49c1124a0792301c90a0013cd808e0783f0241b81e0bc0b05a0782a03c1381e0980b04a058240540f82a05c0f6919f028c78126cd1e3648d1b124c03f3f0131e7688d207b7a035bc81ade00f6d207b68025a681ed2b6068c04b4503d3481e9a00949c04a4d03d1f01e8f4152fa03979054ba80e5c4152ca0a93903c9881e4b4152520a92503c908161f40b0ea0782d03c156780a00f04d9a025c681201e8f35c47407a3903d1c6b48d81527a0a9350553e00e9c0112e80a96401d3c02a9d0154c80897c03cb201e4f00b0e99b57c09dbe012dc00b0d807d6e025b5812da7586b207a6b0353481e9640947e07a3b0251b82a5bc112dbab16b01cb482a59c112cbaa16301cb082a5541527f5a13b0549bc644cc0f25e0492b0249381e48f520de0586dd4033816194fe07e6a03703c1781209c4003e0a817036b7012d940d6aa04a590251f0225b4072d20896501cb08265540b0da058650363581b19c096d604b67025a7812d380969a04b47025a281a9ac0d4d406a67d313301291c0948c04a4504cb582659c0d29e0694b034a381a50c0927e0493b0249b8124cc0d25e0692d0349580e4a40d24e089250349180e484170ce0684f034238120fc0906e0682f02c1681a09c0b04a0981f04c0b81b5b8096ca06b5503d2a8128f80947a0396901cb08265540f054078260363581b19c0d6d606b6a035b3e90d980968e04b46025a281e9ac0f4ce04a4f02527012934132d609967034a781a52c0d28e069430349f81a4ec07272069370349980e4c40f25e0792b03c9381e48c170ce0684f0342381a0fc0d06e0782f03c1501e09c0f04c0981f04c0b8331ac138ce07b6b055b5012d9c196cc04b4f03da5812d1c114d60ca6a045338229980949e04a4e01d2580e9281148e03a46045218129080f47e06a3e01d1d80e8e80747204a3701d1b01e8cc0f46408a314a91800e5ac192d408967044b302253c1129c0394b044a380e50e302840793f03c9f00e4ec072720493701c9981e4c8072620792f03c9701e4b4190ce0f84f04c2381e0fc0906e0882f02c1682209c0b04a0381f0440b81ed20096899f2740252601609009adc06b6d025b28129b80f4da04a3e0251e80e5a4072c20a95503c9682a4940f04c07a38 16 65535 7 127 11 2047 21 2097151
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xdbd16de036a0ba2a5c8525c106aa6d452097d5c729a1c3b090a8440c1a11e64ef10478803ae2da368b6374e99228991302848a3b4e16cdc846440041f020a2ac28520028 0x6e7e0363481adf8096fbdf37c035a7012d340d4f404a790353c0129d8094ea04a740253881a9280949204a46025208128d80946a0997d01cbc81a5d4072e20493d01c9c8264d4072620492904c908161f40b0ea0483d02c1af748e80946c04a3502c1e8160d409adc10b6b03db4f70d64094ce04a650252a8128ec0946e04a33084b78225b41f2d603969084b38225941f2c603961b189f83e4ee6226e0f933024978124ac0924e0492306c378161b41b0ce0586506c2a8360fc1b06e0482f0241383607c1b02e04b4f03da7012d34094ca07a4b0352504291c0d48c07a430251b8128d82146a0a94f07ca582a51c1f2860493f0249e8124ec0926e0a9350249981e4bc15256039290549381e48c072420d84f06c238120fc0906e0782f06c1383607c1502e0cc6b04e33822dac196d408b67045b3022d3c0f69c03b4b01da5022d1c0768c08b4307da10129ac154d404a670253301292c0948e04a430251f8128f80947a04a3c0251d80e8e40946e04a3501d1980e8c8074620396b044b382253c1129c0394b044a380e50c1f2840493f0249f0124f40925e0392b0249500e4a40924e0492601c9180e484190ce0d84f04c238220fc1107c0583d02c1e0220dc0b06a088320241781209c0703e08817f0235f7919c096d604b6a025b3f6cd980969fcc34e025a68129afb44d404a670253301292fac49404a49025238129180948604a410251b8128d80946a0f96bb88b3d8853c1f2972a14707ca18124fc0927a0493b01c9c8124dfb226a0493301c988124bc09256049290249381248d562420d86706c2783611c0907e0483d0241b8160d40905e0482706c0f83605c0daea06c75035af012d74096aa06b52025a6812d140f68204a560252a8429180d48a10a44e791f01a8f40d2b20995104ca680e5241328a039410349680e4a41324a0392105c2e81a1540b09a0584502c168160940d8d606c67025b5812d9c0969e06b4e025a681a9ac0d4d406a67e993301291c0948c04a450251b8128d80d46bb723404cb582659c0d29e0694b034a381a50c0927e0493b0249b8124cc0d25e0692b01c9481a49c0d2460392105c3381a13c0d08e0483f0241b81a0bc0d04e0981f04c0b812d3c0d69c04b47035a181ad080d4ca06a470352301a9140d47e07a3e0351e81a53c0d29606947034a181e4fc092760493703c9981a4bc0d25a0692b01c9481a49c1124a0692301c9081a13c0d08e0783f0241b81a0bc0b05a0682702c1282607c1302e06e7e0263a81b1940f6f207b69035a7012d340968a06b420353481a9a00948c04a4503d1f01a8f7484780997d01cbc8265d4072e209965034968264a41324a0692102c3e8161d40d05a0b825036b7012d940d6aa04a650252a81a8f80947a0396901cb08265540b0e80bd7c025be04edc00b0d806d6e025b3812d940d6aa07a6b03d3481e9640947fd323e0251b81e8cf484640a96f044b68265ac072d20a967044b282658c072c20a95504c9f81a4ec0d26e0993303c978124ac0924e07923e90378161b7a20ce0586505c1f81a0dc0f05e0482704c0f82a05c09689ce274025260160900fadc04b69e71ac812964112da03969044b280e584152aa0586d02c32f3d1ac0d8ce04b6b03db5012d9c096cc04b4f025a6812d1c0968c04b4503d3581e9a80f4cfcd266025278129380949a0996b054b382653c0d2960694704ca18124fc09276049390249b8124cc0f2620792f03c9681e4ac07252079270449281e48c072420d86705c2781a11c0907e0483703c178160b40f0540782703c130160940b0480981f0540b8271ac0d8ce07b6b025b3812d3c0968e07b43045358269a8114ce08a660452780e9380d49604a4a025238129180748603a4203d1f81e8f80747603a3a0251b80e8d80f46607a3201cb582259c1129e0394b034a501a51c0d28c0394303c9f81e4f8072760493701c9981e4c80d25e0692e0349683219c1309e0684703c1f8120dc1105e0582d044138160940703e08817eba3581b19c0f6d604b67025a7f58d380969a04b47025a281ed0f4668406a6bea93575099fa04cc04a47025230129140f47fcc23ed191e8265ac152ce0994f034a581a51c132860793f0249d8124dc0f2660692f6d8968264ac0725209927e589281a48c072428e06705c2781a11c0f07e04837034178160b41704e0582504c0f82a05c0d8ca04b65035a581ad28094ca04a4f0252701292c09487bc2420251f8128f41329e0694b034a382650c2127e0893d04c9d80e4e42126e0893504c9980e4c40925e0492b0249381248c1709e0684706c1f8160f41b06e058350241781209c1303e0d8170363a01b1940949c06a420251c8224f4072720893501c988160f40b06a06c750262f01b1740d6ea04b5ee41aef1cd70094bc04a5d025270129240d48404a410251e8128e4094620995d01cac812554072a20993d01c9c8264d4072620585d0242a8160f40b06a08c6b0463502319c138cc09b6b035b381ad3c0d69a03b4b01da481ad1c0d68a08b4301da08129ac094ce04a4f0252680e92c0749204a470252281290c0748204a3f0251d8128cc072d608967024a38125180928a0893f01c9d81a4e80d26e0693601c998124bc072560492a02493812498072460c867044278161341108e0584504c1f81a0dc0905e0482701c0f82205c098d7c946a0263381319b8c6d606b67025a7812d3b4a69a04a6b0253381293c0949c04a4d0251f8128f80947604a3902519ed88c8094620996bb78b381253f8a29a0494b01ca481251c0928a0494301ca08264fc0d2760693704c998124bc09256049270249183619c0909e0584d024238121141707e068370241781209c1303e0d817025a26b89d0094998b02403da66b49d0094798a024036ba81b1d4096ba06b5a035ab012d540969bc334a03da481ed238468c04b45025a26d09d7584e804a5e0252e8129380949a04a4c0351f01a8f6b62b31a151054a680e5241528a0394104c9c8264c41925a039290649280e485040ba6e05502c268161140b05ba102acc0130160971204806e7e03634812df40d6f406b79035bc01add8096ea04b74025a681ad280d68c04b450353f0429f4214f804a4e0252681a8f80d47a0997d01cbc81a5d4072e20694904ca08264e4132620992d01c94826494072420587d02c3a82e1340d08a0582d05c1565c0980b04b88024025b281ed3c0f69a07b4b035a501ed1c0d68c07b4503d3281293c0949c04a4d03d1f81a8f41529e0a94b054a382a50c0f27e0793b01c9c81e4dc0f2660393103c9781e4b40f256079270549281e48d0209e6d04703c1f81e0dc0f05e0782a03c1381e0981503e0a817 17 131071 7 127 11 2047 21 2097151
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4a8a480a3c3a381a341a340a340a2839926915f899f802676a66ca863a459e7564e4d25422c3867368734c7320b2f8a25e71ba9106d0f440e830c490364000d 0x7d9195f636578093dd724b71891dc12439308fc04a3d9188ee452399108dc04a358c08cdb52315a453d5e14b52051d1d1438a04fd6713d8844ec039398684de1913582c4cc0393139c4bccf12b31449cac12321413c730478140fc0583d7fc0dc058351880bc5502708c07c08017738df1fd35c7ec92007b6c7ecd3004a7c042971f802401a9bc06a6b01a99c06a6301a93c06a4b01a91c06a437f08fdfa23b7e48ddf723301a5bc0696b01a59c0696301a53c0694b01a51c069430264fc0993b0264dc099330264bc0992b02649c0992301a1bc0686701a13c0684702e0fc0b83702e0bc0b82702607c0981701b9f804e7d01f9f006d7e01ada406b5901a9e804a7901a9e004a760129d404a740129c404a6601299406a3a0128d80997d01a5e4069750265c40496d00e5a40996500e584049290264840b87d01a1d40486d01619406e7e01b1a404b7d01ade806b7901ade006b76012dd406b7401ad2806b460129f804a7d0129f004a4e01a8f806a3d0265f40697901a5d4099710264e4099310264b4039290264940392102e1f4068750160b405825012d3c06b4b01ad2804b4701ad1804a4f01293806a3f01a8f806a3d02653c0694b01a51c0994301e4fc0493b0264e40493701e4cc0793101e4bc0792d01e4ac0392901e49c0892501e48c0392102e13c0684701e0fc0483701e0bc0582d01e09c0582502607c0a81700edac03b690229bc04a6d0229ac07a6902299c04a6502298c07a610268fc06a3b01a8dc09a3301a59c0696601a5940393b01a4e80693701a4d8039330224bc0892e00e4ac0892700e48c099220221bc0586d02219c058650260fc0683702a0bc0a82700e07c088177d95b9f63597d49bc04a6d01a9add526901a99c04a657d098df32617788fc06a3b01a8ddc02330265bdf216d01a5ac0396901a59d4b16502658c039610264fc0693b01a4dc099333984bc0992b30c49c0992302e1bc0586d01a19c0586502e0fc068371840bc5302702607c1181701ed3c07b4e01ed3407a4b01e92404a4701e90c07a410128dc04a3502a53d5d14b02a51d1c14302a4fc0893d0424ec0393902a4dc089350424cc0393101e4bc0492b01249c0792304e13c138470420fc0583d0420dc0583501e0bc0482704e07c0a81701ad3c06b4e01ad3404a4f01a93804a4d0128fc06a3e01a8ec06a3901a8cc06a3201e8c40694f0225340694b00e5240694701a5140694300e5040693f01a4ec0693701a4cc0792f0124ac0492701e48c0684f016134068470161140683f01a0dc0782f01209c0981f02605c08a4e02293407a3e00e8e803a3601e8c80894d0225140792d00e4a40792500e4840582d01609404b65012d3c07b4b012d1c07b4302293c08a4e02292c06a4a02291c06a4602290dee24200e8ec03a3a02253c0394b02251c0394301e4fc0793e00e4ec0393301e4c80792f01e4b80792d03e13c0f84701e0fc048370220bc0582d02209c0582500e07c08817012d9404b4f768d3807b4b012d1c07b436fcd0804a6504293df024e01e92dd524a04291def24601e90db524202a53d5c14b02a51d1b14301e4fce513d0124ec049372c84d40793301e4bce212d02a4ac0392902a49ded12501e48c0392120c13c7204701e0fc0483701e0bc0582d04209c0582508807c0a817012d5c04b56012d5404a5b01a96804a590128fc04a3e0128f404a370128d404a3301a8c80695f01a5740695b00e564069570225540695300e5440693f01a4ec0693701a4cc0492f0124ac0492701248c0685f016174068570161540683f01a0dc0482f01209c0981f02605c0fb5c00ed300f9480225101784803e1100d83400ed3004a4c4e49000893c03e4c01783803e0d004b4e012d3404a4d01291404a3905e4f40f93905e4d40f9310360d805834012d0404a4e0129340494d0125140492903e0b40e82903e0940e821012d3c04b4e012d3404a4f01293404a4b01291c04a450128ec04a3959453c0f94b51851c0f9437a84fc0893d03e4ec039397a44dc0893503e4cc039310124bc0492b01249c0492303613c0d8470360fc0583d7a00e80d83779c0d8058350160d00482f01209c0d81f03605c08b6f01adb408b6b03eda408b6701ad9408b63022d8403a6b00e9a404a3f0128ec04a370128cc04967012598049650224fc0893e00e4ec0893700e4cc0f93200e4ac0492a01249c0492600e48c0886f0161b40886a02219c08866016194058640360fc0d8370120bc0482700e07c088170135b804b6f7acdb404b6b012da404b67012d9404b63798d8404a590128fc04a3e0128ec04a370128cdbd2320125bde516d0125ac0396901259c0496501258c039615d45556413f03e4ed4513703e4cc0492f3904b40492b01249c0492501248c0486f0161b4048670121940d83f0360dc0482f01209c0d81f03605c07b48012d11ce274016091dd47401ed2004a3401ed3804b4d01291804a3601e8d40392900e4840483d0160d406d750131d5dc47473d17804c5d01add404b4a78cd2407b4801a96804a5901295804a5101291804a457888e804a397848e004a360128d404a340128c40494d00e5240c94500e5040a93d00e4e40a93500e4c4049290264840484d0161140583d0160d406b6901a96804a5901a8e804a3602257403959022554039510124a40992101617405855 16 65535 6 63 11 2047 22 4194303
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x85850b02044bd8c6b40af9d5e02b425194a3013a3274049949301201a3c146847c44ec3156128884c1492191442184277046207850e041b042e20017 0x21f34c03613007b4c00ed2004b44026d0004a3c8748c00894c00e5000d83c02719409a6500e8f805a360168c80d92d02a4a40d92502a4840882d00e0a4038210275d403c5a026dd403b4e00ed3403b4c0129340ca49012916202418788f40aa398708d40aa310325791f1520325380c94d0324f80893d0224f0039398504c8039318484c00c84e0161361b04c0161140c8428180f60003500ed2c03b4a02a93c09a4b02691c0aa430228fc04a3d0228ec07a390228dc04a350228cc07a3102253c0894e00e52c039434785080893f0224f80893d0224bc0392b02249c0392304613c098470220fc0883e0160f40583c0220dc058350220c80a82f02a09c0381f02205e111648604d003a380328d21016401e5300494401e4f0039380324d00393003a0d003b4c4505d20f1640325721514c0224f00396500e5560e1540265380394d0324f80393d84c4f00c83e0320c8039280324900e82400e8f00c82e03208809c6503316809b65032d680fa3d8448e40fa358408c40393d00e4e80393900e4e20f13600e4d60e13403a0f40e83503ed3007b4003293007a4801291007a400275d409c7503ed361734903ed161634100e93403a4a00e92403a4885091803a458489100397544c5d0039658345900995e00e5740c95c0325380394d0225320c13e00e4e80493600e4c80392e00e4b40e84d03a1140381d01605413c5c012d3005b4004a91013c5c01ed2004b4401293005824036d3007b4001291003b4c00e520089440160d011b4c0161300bd7502f1d405b7502edd013b5e016d7413b5c0369360a249036916092410128f6082390128d405a3181c5340e9498185140e9410164f4039390324d403931016158058460161100583601607807b48036d1004a4c01609004b4c01ed0004a440160d00582404a93005824046d3003b4c0224f0039300161300bd7502edd404a4d01692404a458109040da3d80c8e40da358088c40c94d00e5240594500e5060113d03a4e60013503a4c40585e0161380583e0160f005826 15 32767 6 63 11 2047 22 4194303
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8031c1c11afc2ba16e41b31acc0b206c41ab1aa81a9066507789cc47301b85662194165017c6407ce083608d803114ac6241c1dd001c000 0x8f88f007b488f4d1010a5c6b88f2390288d409004b4c01291004b446b89d010a5c0129323302401e8e007b4804ed123927404297004a4c0160923713c01e8e007b488d8d12351740425700494c8cc4f004a3401e8f1f84657e0d9404a3d8cc8e807a3901e8e2322360128d40da340124f4059350164c40a83d03a0e40a83503a0c5f75757dd1d404b4d8e8d2807b4901ed2242346012d163f3448f09d5ac27404297810a5d04297004a4e01293404a4c8ec8fa3a23d02a5362614902a516161410324b40392903249403921824136020450160b63802a8d0098058258c409009d7400edd00994802251009c658b8d962514a0325180894501ed3003b48026d1004b408a892004a4400e4e008934860d322a34c01ed0009a4c01e92004a4400e90009d750271d409b75026dd22f35e032d762d35c00ed3803b4d00ed322c24d02a9262b24502a90404a3d8a48e404a350328c62414a00e5262314803251808945022510039410324d80c93581c136010450160f40583500e8e00ca3401e5300494401e4f0039380324d00393087c4d00e834026dd22535c00ed30089448544d009b65026d380cb4d0324d80393584c4d007b4803ed1004a4c01e9200ca4401e900058240275d409c7503ed362734903ed162634102697803a5289093803a4d88c93003a4500e90803a4100e90006956032518039450225122213e00e4e80493600e4c80392e00e4b40e84d03a1140381d01605407b48874d113e27401293003a4802691007a40 14 16383 6 63 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf16bc0af02a07897e240831a0428101e09597cce6147c5000e182c30b0000b 0x7f55d1ce37492492004a440160d1fd46593cd964b24a01291804a4504e0ea4e0367f15d5fc475012dd5dc374940d7804b5d934d71e334e012d3407b4c92892804a4991c92004a4601291404a4401290404a360128d62c14d03e5261e14503e5040493d00e4e40c93500e4c40d84d0361140483d0160d5fb474774dd24b35c01ed3004a4490c8d007b640160d1fb465012d964934e012d3404a369208d6402340120f4058357e95d5fa475788d79c3352928d3804b4d91cd3004b458e8d0807b4101ed0004a5601291804a45012911e323e8e88f40a94d89c5240a94585c5040c92d00e4a40c92500e4860a04d80c1146303d15c0d40582d01609404b4f784d3804b4701ed0c07b4201291c04a4601e8fc07a3e01e8f40a94f02a52c0a94702a50c0793f0124ec0493701e4cc0792f01e4b40792b00e4a4079270224940792300e4848604f1d011c0783f01e0f4048371580d40782f0160b4078270160940a81f02a05df957501b169f9375012d3a3b34d01ed3004a5e70894804a4e01293404a3e0128f404a3c0128e6422320128c63f23003253403949012514039418ac4f40f9398704d40f931016134048450360f40d83504e0b40482501ed31ad2740429724324c0128f2320248f8990138288dc0923d26504293810a4d0128fa4123d9008f00582d04e0aa360260160940d824 14 16383 6 63 11 2047 22 4194303
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_18 (Nat.sub p 576)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0x126b5e939b2c9c0da4d6b8ffa3f92dae48ed3a4869d2423591da63fe8edff472ffa3790d26462d1a4047b2023c8c5a247c8f23d68918a758c51f4628f6394e91882a8dc9e46ad12352e9188268c91d4648da31048ffa338a5af45cd96296b914a4d8a522c54d3229472ff93f889a4c44d06256b91124e889264444f9ff2770da4187da64368f61d4610da3586c263fe4ddff26b0c134831a4c18d06152990624684c9e4189120e473072318389b41c4d20c2c90613e7fc99c0c9260648303239818a6c0c515ff07f002418011cc008c60027b001357fc1b802d6dfd6b8fba3f7eda63ee8edf746efc0247dd19be4d65f24def92637c930be45b4016aef6a4e7b5233dc909ed24a00a5b795b6bce4fde726ef383a79c1b3cad85e52da00a57785a4bc28e9e1470ecc6b77dbe3b319ddd474ee359765b33b29a9d926a00a3f72e35b96d39cb4d4e5a677451f3a21bdd10cee5a6673635b9cd65cd4cce5a3e72c928028edc58d4e3b5d71dae38adadc529a00a37709a5384d19878d6c3c6761db537c9b5876ccdbc6a6ee3336e935b86b6dc3576dd2630ed19874d4d84696c63c3631a1b1498d834661d33b5a8e9ad46cd43596a0b5b5058da80ded406761d3334c9998747cd236661d1eb0e4959e8d6cf36667dacb3c99987054cd37a66d343349d98704ec6c6b63633b2c5b18d6ccc9c6a64ca631ad198d4d6c6a43639acb1c5658d2ccc38266291d3148d9886b6c435761c120028cd81686c094e60d203025198127c0095b5adb7ad6db56b6c6bca3f5e51baf20fd7906eb5b615dd272d69856b4aab94715c9be2e49c16b47eb84705ad1bad8dc56d8e0b63695ac3780255d608d6b434e581b52c0d99658e2b026758dbb2c093d614ccb02390049faa11ad5d6bca836b56abd2b4dd950686a824e55135aa898d554c8aa233540b32a0519518d6a813e0049da431a94c8d8a626048633292d75496b890b6b51a3828cdc5214ce90a4e50dada42931214849ec6b4f5b327cd653d4cc90a414ed1aa6ad6d386c29c3594d52ba6cda93504e90a404aebd2651a12b6ec97a6a4bd33256d712c6cc962664ad282428fd2127c9394c49ca0242139254b69084c4892624490121084009374792323c910eb8d68e35e3adb5a315e9186ec8c2343ada1a2c530eb48c8a13643daca1e9ad0f4c68826443d199d6598ef8b684c59425b1212d85096c077c57411ab208d490426c821343bdad9ded2cff4bc7fa563fd271de96cfc4cc7e24e3bd259f2998f949c77a433ce351e6998f34bc79a563cc921de8ccf08b6784573bc9b1d6550eb29c7646b3ac9f0024cce849c7424634e359a719cd36d469b6638d271a69a8d34cc6ec6b37dac9bad98dd4d469a4e34d251b51a8d348c69a4234c151a6098d46b66a35734c120024bcd029c6814632a35994d08ca2cc6514e32e35194518012566334a319a418cd08b28d6623702ca33964da8c08d4602662c9a516b1acb58d45ac662d53596a9a8b98d05aa672dab716cd64b54cc593422cda11649a80124e5835c2b4a715a518ad28849c6b24da7126d08a26d65136329c1b144d84a58c4513592891f1448c8932cc4db5b279a693c0d89b6a64da3e26d191265909969a4c36a24ca712b1a8954804994624c9f00248c886da44361221309108ec884664416d2209f9149b489480441370042b90c8e47b8d63db661ed358ff5e87f6f43fa7a1fd3b0f690c7b4723d9671ec9a8020fc764763b2331d89f8ec4dc658d43a239195b58ca9ac718d632a411aabd0d51e86a6f43527a1ae340d49d86546633c7219e380ca59c6529a0083718da50b91ac5c8ce30361171330b89385c48c2e125004178acd28566902b342159250ac920298d62a3700a633852da8514cc14b4a1123589c930444d62623d1113508899c47adc2423811dac8889984425e221270a5a1084d20368e22024e0d9b80751c03a4f81d2700eda8074990366841c2640dda106c9c0292ce1a37a0a4a78575e82b6f41726a0be3605c9982b6a01636a0ad2805251c2927a0082709dae0485382428c1214402a35814dac212f80f37607d3503c4d00a6860a36b051b1828d84144d60a2630553e02a9d0154c80a233028b3024d34106d40826b028a701b1a80d4d60514602e358144f80103e0146b0093500c5980249402166009210048c80102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 fullMask g_32 ep_32 593 bds_32 (dagTraceF fullMask rootStock 10 f_32) (cur_32 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 593 (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 593 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 593 → (dagCheckNodeV4 fullMask g_32 ep_32 bds_32 593 (dagTraceF fullMask rootStock 10 f_32) cur_32) i = true := nj_32_18
theorem lb_32 : LowerBin fullMask rootStock g_32 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def wg : List Gate := [⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3974668288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3974668288)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3974668288) = g_32 by decide]
  exact lb_32

end PEqualNP.Outside.L_meta_92096

theorem PEqualNP.Outside.L_meta_92096 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3974668288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3974668288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92096.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3974668288) 12 PEqualNP.Outside.L_meta_92096.root_lb PEqualNP.Outside.L_meta_92096.wg 17 rfl PEqualNP.Outside.L_meta_92096.wfits PEqualNP.Outside.L_meta_92096.weval
