import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87909_aux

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

def case0Mask : Nat := 0xaaaaaaaa
def case0Goal : Nat := 0x220222
def case0Stock : List Nat := [0xaaaa, 0xaa00aa, 0xa0a0a0a, 0x22222222]
def case0Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case0Known : KnownBin case0Bounds := by intro b member; simp [case0Bounds] at member
theorem case0Sub : ∀ b ∈ case0Bounds, case0Mask &&& b.1 = b.1 := by intro b member; simp [case0Bounds] at member
theorem case0Goals : ∀ b ∈ case0Bounds, canon b.1 case0Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case0Bounds] at member
def case0Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case0Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case0States := dagTraceF case0Mask case0Stock 2 case0Forest
def case0Check := dagCheckNodeF case0Mask case0Goal case0Bounds 0 case0States case0Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case0Roots : dagCheckRootsF case0Mask case0Goal case0Bounds
    (dagRefF 0 case0States case0Links 0) case0Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case0Nodes : ∀ i, 0 ≤ i → i < 0 → case0Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case0Lower : LowerBin case0Mask case0Stock case0Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case0Known case0Sub case0Goals case0Roots case0Nodes

def case1Mask : Nat := 0x55555555
def case1Goal : Nat := 0x15555555
def case1Stock : List Nat := [0x5555, 0x550055, 0x5050505, 0x11111111]
def case1Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case1Known : KnownBin case1Bounds := by intro b member; simp [case1Bounds] at member
theorem case1Sub : ∀ b ∈ case1Bounds, case1Mask &&& b.1 = b.1 := by intro b member; simp [case1Bounds] at member
theorem case1Goals : ∀ b ∈ case1Bounds, canon b.1 case1Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case1Bounds] at member
def case1Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case1Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case1States := dagTraceF case1Mask case1Stock 2 case1Forest
def case1Check := dagCheckNodeF case1Mask case1Goal case1Bounds 0 case1States case1Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case1Roots : dagCheckRootsF case1Mask case1Goal case1Bounds
    (dagRefF 0 case1States case1Links 0) case1Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case1Nodes : ∀ i, 0 ≤ i → i < 0 → case1Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case1Lower : LowerBin case1Mask case1Stock case1Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case1Known case1Sub case1Goals case1Roots case1Nodes

def case2Mask : Nat := 0xcccccccc
def case2Goal : Nat := 0x4444444
def case2Stock : List Nat := [0xcccc, 0xcc00cc, 0xc0c0c0c, 0x44444444]
def case2Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case2Known : KnownBin case2Bounds := by intro b member; simp [case2Bounds] at member
theorem case2Sub : ∀ b ∈ case2Bounds, case2Mask &&& b.1 = b.1 := by intro b member; simp [case2Bounds] at member
theorem case2Goals : ∀ b ∈ case2Bounds, canon b.1 case2Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case2Bounds] at member
def case2Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case2Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case2States := dagTraceF case2Mask case2Stock 2 case2Forest
def case2Check := dagCheckNodeF case2Mask case2Goal case2Bounds 0 case2States case2Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case2Roots : dagCheckRootsF case2Mask case2Goal case2Bounds
    (dagRefF 0 case2States case2Links 0) case2Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case2Nodes : ∀ i, 0 ≤ i → i < 0 → case2Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case2Lower : LowerBin case2Mask case2Stock case2Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case2Known case2Sub case2Goals case2Roots case2Nodes

def case3Mask : Nat := 0x33333333
def case3Goal : Nat := 0x11331333
def case3Stock : List Nat := [0x3333, 0x330033, 0x3030303, 0x11111111]
def case3Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case3Known : KnownBin case3Bounds := by intro b member; simp [case3Bounds] at member
theorem case3Sub : ∀ b ∈ case3Bounds, case3Mask &&& b.1 = b.1 := by intro b member; simp [case3Bounds] at member
theorem case3Goals : ∀ b ∈ case3Bounds, canon b.1 case3Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case3Bounds] at member
def case3Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case3Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case3States := dagTraceF case3Mask case3Stock 2 case3Forest
def case3Check := dagCheckNodeF case3Mask case3Goal case3Bounds 0 case3States case3Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case3Roots : dagCheckRootsF case3Mask case3Goal case3Bounds
    (dagRefF 0 case3States case3Links 0) case3Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case3Nodes : ∀ i, 0 ≤ i → i < 0 → case3Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case3Lower : LowerBin case3Mask case3Stock case3Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case3Known case3Sub case3Goals case3Roots case3Nodes

def case4Mask : Nat := 0xf0f0f0f0
def case4Goal : Nat := 0x10705070
def case4Stock : List Nat := [0xf0f0, 0xf000f0, 0x30303030, 0x50505050]
def case4Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case4Known : KnownBin case4Bounds := by intro b member; simp [case4Bounds] at member
theorem case4Sub : ∀ b ∈ case4Bounds, case4Mask &&& b.1 = b.1 := by intro b member; simp [case4Bounds] at member
theorem case4Goals : ∀ b ∈ case4Bounds, canon b.1 case4Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case4Bounds] at member
def case4Forest : Nat → Nat × Nat :=
  unpackForestF 0x7e892141c9941a8663905a1580f 4 6
def case4Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xb162c4a910604072e0701 0x26485194392be7c96a4989a1580f 7 3 6 4 4
def case4States := dagTraceF case4Mask case4Stock 4 case4Forest
def case4Check := dagCheckNodeF case4Mask case4Goal case4Bounds 11 case4States case4Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case4Roots : dagCheckRootsF case4Mask case4Goal case4Bounds
    (dagRefF 11 case4States case4Links 0) case4Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case4Block0 : treeBlockF 0 11 case4Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case4Nodes : ∀ i, 0 ≤ i → i < 11 → case4Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case4Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case4Lower : LowerBin case4Mask case4Stock case4Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case4Known case4Sub case4Goals case4Roots case4Nodes

def case5Mask : Nat := 0xf0f0f0f
def case5Goal : Nat := 0x5070707
def case5Stock : List Nat := [0xf0f, 0xf000f, 0x3030303, 0x5050505]
def case5Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case5Known : KnownBin case5Bounds := by intro b member; simp [case5Bounds] at member
theorem case5Sub : ∀ b ∈ case5Bounds, case5Mask &&& b.1 = b.1 := by intro b member; simp [case5Bounds] at member
theorem case5Goals : ∀ b ∈ case5Bounds, canon b.1 case5Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case5Bounds] at member
def case5Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case5Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case5States := dagTraceF case5Mask case5Stock 2 case5Forest
def case5Check := dagCheckNodeF case5Mask case5Goal case5Bounds 0 case5States case5Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case5Roots : dagCheckRootsF case5Mask case5Goal case5Bounds
    (dagRefF 0 case5States case5Links 0) case5Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case5Nodes : ∀ i, 0 ≤ i → i < 0 → case5Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case5Lower : LowerBin case5Mask case5Stock case5Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case5Known case5Sub case5Goals case5Roots case5Nodes

def case6Mask : Nat := 0xff00ff00
def case6Goal : Nat := 0x15005700
def case6Stock : List Nat := [0xff00, 0xf000f00, 0x33003300, 0x55005500]
def case6Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case6Known : KnownBin case6Bounds := by intro b member; simp [case6Bounds] at member
theorem case6Sub : ∀ b ∈ case6Bounds, case6Mask &&& b.1 = b.1 := by intro b member; simp [case6Bounds] at member
theorem case6Goals : ∀ b ∈ case6Bounds, canon b.1 case6Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case6Bounds] at member
def case6Forest : Nat → Nat × Nat :=
  unpackForestF 0x31f818edd298e94074263a1000c6ed5286a92350a1a8480633029f814ed7498ba405c262e1000a6ea53c529a29061482805334c14260900a5e8c18460a014ac0a4e82340291810fc0876664c332019530ca800437281e140d0a05850240219914a08a48042f1c160e09008560427169a0108c42782134020f850f02868041b020b824900826000f 7 10
def case6Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x8608608608608608607e47e07e07e07e07647607607607607607606e46e06e06e06e06646606606226206205e25c15c05a15a05a05a05a05a05a05245205205205204a44a04a04624604604224014003e13e03e03a23a03a0362341340321038001 0x3d531e280ec4c7420384a1ba48d8286a12319318480bc4c5c202c4f15a68a818520a270a130489018460a204810468724c37201a530ca805c3c2c1a150b0a048492822920f0b070482c20169a094f04268183c0a1a020401248fe3f7d1db98dda466cd3f649dad4dd4266952f4495a149cfa46783f3a1d980dc9866402f1a158c09c50461c1f080d8305c0826000f 12 5 10 7 6
def case6States := dagTraceF case6Mask case6Stock 5 case6Forest
def case6Check := dagCheckNodeF case6Mask case6Goal case6Bounds 64 case6States case6Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Roots : dagCheckRootsF case6Mask case6Goal case6Bounds
    (dagRefF 64 case6States case6Links 0) case6Stock 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Block0 : treeBlockF 0 24 case6Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Block24 : treeBlockF 24 48 case6Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Block48 : treeBlockF 48 64 case6Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Nodes : ∀ i, 0 ≤ i → i < 64 → case6Check i = true := by
  intro i hi0 hi1
  by_cases before24 : i < 24
  · exact treeBlockF_at case6Block0 (by omega) before24
  simp only [not_lt] at before24
  by_cases before48 : i < 48
  · exact treeBlockF_at case6Block24 (by omega) before48
  simp only [not_lt] at before48
  exact treeBlockF_at case6Block48 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case6Lower : LowerBin case6Mask case6Stock case6Goal 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case6Known case6Sub case6Goals case6Roots case6Nodes

def case7Mask : Nat := 0xff00ff
def case7Goal : Nat := 0x770077
def case7Stock : List Nat := [0xff, 0xf000f, 0x330033, 0x550055]
def case7Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case7Known : KnownBin case7Bounds := by intro b member; simp [case7Bounds] at member
theorem case7Sub : ∀ b ∈ case7Bounds, case7Mask &&& b.1 = b.1 := by intro b member; simp [case7Bounds] at member
theorem case7Goals : ∀ b ∈ case7Bounds, canon b.1 case7Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case7Bounds] at member
def case7Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case7Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case7States := dagTraceF case7Mask case7Stock 0 case7Forest
def case7Check := dagCheckNodeF case7Mask case7Goal case7Bounds 0 case7States case7Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case7Roots : dagCheckRootsF case7Mask case7Goal case7Bounds
    (dagRefF 0 case7States case7Links 0) case7Stock 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case7Nodes : ∀ i, 0 ≤ i → i < 0 → case7Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case7Lower : LowerBin case7Mask case7Stock case7Goal 1 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case7Known case7Sub case7Goals case7Roots case7Nodes

def case8Mask : Nat := 0xffff0000
def case8Goal : Nat := 0x15770000
def case8Stock : List Nat := [0xff0000, 0xf0f0000, 0x33330000, 0x55550000]
def case8Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case8Known : KnownBin case8Bounds := by intro b member; simp [case8Bounds] at member
theorem case8Sub : ∀ b ∈ case8Bounds, case8Mask &&& b.1 = b.1 := by intro b member; simp [case8Bounds] at member
theorem case8Goals : ∀ b ∈ case8Bounds, canon b.1 case8Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case8Bounds] at member
def case8Forest : Nat → Nat × Nat :=
  unpackForestF 0xcfa2490141993050654326392087442a00f 4 9
def case8Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xb162c4a910604072e0701 0x4c92028c1439254f9e64b2a493107442a00f 7 3 9 4 4
def case8States := dagTraceF case8Mask case8Stock 4 case8Forest
def case8Check := dagCheckNodeF case8Mask case8Goal case8Bounds 11 case8States case8Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case8Roots : dagCheckRootsF case8Mask case8Goal case8Bounds
    (dagRefF 11 case8States case8Links 0) case8Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case8Block0 : treeBlockF 0 11 case8Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case8Nodes : ∀ i, 0 ≤ i → i < 11 → case8Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case8Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case8Lower : LowerBin case8Mask case8Stock case8Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case8Known case8Sub case8Goals case8Roots case8Nodes

def case9Mask : Nat := 0xffff
def case9Goal : Nat := 0x5777
def case9Stock : List Nat := [0xff, 0xf0f, 0x3333, 0x5555]
def case9Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case9Known : KnownBin case9Bounds := by intro b member; simp [case9Bounds] at member
theorem case9Sub : ∀ b ∈ case9Bounds, case9Mask &&& b.1 = b.1 := by intro b member; simp [case9Bounds] at member
theorem case9Goals : ∀ b ∈ case9Bounds, canon b.1 case9Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case9Bounds] at member
def case9Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case9Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case9States := dagTraceF case9Mask case9Stock 2 case9Forest
def case9Check := dagCheckNodeF case9Mask case9Goal case9Bounds 0 case9States case9Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case9Roots : dagCheckRootsF case9Mask case9Goal case9Bounds
    (dagRefF 0 case9States case9Links 0) case9Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case9Nodes : ∀ i, 0 ≤ i → i < 0 → case9Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case9Lower : LowerBin case9Mask case9Stock case9Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case9Known case9Sub case9Goals case9Roots case9Nodes

def case10Mask : Nat := 0xffffffff
def case10Goal : Nat := 0x15775777
def case10Stock : List Nat := [0xffff, 0xff00ff, 0xf0f0f0f, 0x33333333, 0x55555555]
def case10Bounds : List (Nat × List Nat × Nat × Nat) := [(case0Mask, case0Stock, 3, case0Goal), (case1Mask, case1Stock, 3, case1Goal), (case2Mask, case2Stock, 3, case2Goal), (case3Mask, case3Stock, 3, case3Goal), (case4Mask, case4Stock, 5, case4Goal), (case5Mask, case5Stock, 3, case5Goal), (case6Mask, case6Stock, 6, case6Goal), (case7Mask, case7Stock, 1, case7Goal), (case8Mask, case8Stock, 5, case8Goal), (case9Mask, case9Stock, 3, case9Goal)]
theorem case10Known : KnownBin case10Bounds := by
  intro b member
  simp only [case10Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0Lower
  · exact case1Lower
  · exact case2Lower
  · exact case3Lower
  · exact case4Lower
  · exact case5Lower
  · exact case6Lower
  · exact case7Lower
  · exact case8Lower
  · exact case9Lower
theorem case10Sub : ∀ b ∈ case10Bounds, case10Mask &&& b.1 = b.1 := by
  intro b member
  simp only [case10Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem case10Goals : ∀ b ∈ case10Bounds, canon b.1 case10Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b member
  simp only [case10Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def case10Forest : Nat → Nat × Nat :=
  unpackForestF 0xcf099989173526660450169f8717b0e2ee415cc36ad8c4d30da761a35c306a02d2ea5a754b49a94bd52976a52e54a52ba2b974542a4af5a14eb42856c132d0275a042a92b960572c0a85805ca90bd52176a42e5525caa4a154572a42900b47a76b90315a95ae40c55816bd02d7605a740b4d81475028da051acdb4a9b68d028d260944c1248126d1cd3639a5473468e68b1c4aa38934702a8f0291c09a049a452388a469144d2041d43128862490c092041b408358269504d1a041a00b437b692fa571f42e3db457b08a0293dc1aeb83517049ce0179c02eb805c714b8e4531c40a380520148eb9169722b2e35e6b068b8d6971ab3393467068b8d49712f3123463248c4051701d2e0365c06abad2975a32e0340147e99179322d2b25c562b8ac171322b29934530689914931ad263564f6a098959311f2604d0146e8cd25212e2415c4668a8c91404279db5d3b6a276978ed2e9da5c3d2487c050f42e1da523b09c0211c9e2d13c56276bc6c8d09dad13b5632468644d09da9171242f0285c0d09d1d13a362746a52928a52313a34270bc020fc5e2f0bc5a214b842570842e0bc561e4683c4d05e290bb5a176ac2e93465a80b8561707c020dc09af0135a124b82417009ab0724c0e4881c49009a905a340b06804d3824920134a0268c04d08092b0124e020ac0413804138001f 8 11
def case10Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x2ba0ae06b80ad869eca7069a1a682943a5028e3a3828e09bc26e09b826839a02680981260098025849586560958254195024c493024c093024639182460918246091823e483e20e08192060808a02080060007e8df247a91ea07a81ea07989e607981da67681da07681da07681d817601d807585c687181c607181be46f81be06f81b646d81b606d81b2262d18a062818a0610d8215c257005b856c15b016c05b016a15a81681588d48d51854415101440508540150014004e8d3814d853604d052e34b812e04b812e04a890cf43010c043010c043010634181060400d00040010003f84fe03f04e6b3980e603980e033784cc93300ca13280ca03280c813200c61300cc0029b4a412884a202880a0127849e02780983258496025048e323808e023808e022888811abc6a01a806a01a806a0190c64019005e317805e017045c016845a0112c44011004401100402100040010003a30e803a00d883600d043400d003400d003400d001cc00b4001 0x6784ccd4998b17a8a2ee535ac96b382d5a89a8e0b46c768ab493739229284dcc08b4ed1295aa2c25cc82b8421713d1a63134190699517b262ee0455a08a58ed5b01aae2b4ea069adc9354522b523dc446a7213470229a83dc306b76572c82e56050584b974572c42e55850bb2b974542c02e55050b60996c132e0a75b942b509d6810ac8ae58950b00b958972ad285515c210b98117a862ee0b5ea36bb82d3b01a4d3342a46837e97af92edea5c554ab78949b51ea8235b92bd66572bc2f5705dad0b840156a4291c03d1b06b4ed726d1a4a134820694ad724c9a4b1349c4692a4d20c1a27a3499269180e2201a4e24c98249160a21c124e34a9b68d2c97255264c92898249140a21812478148f0292cd3655a54a3469368b244aa44934802a8e04d188e22d1a4513419069069322094439248604906d2a09a35145da08b54d15a922ad1b5ea26bb42d3a81a6b323d9f4753c8da751acd2349726d1a4d0c41ec483a8506d080d6041a2c25c7e2b8fa1704d262d34d7f692f8d1599a0bba567748cca8f85426bd8454f468e6141c80a3914c734b824171c40a3cb5d6a6b2aad55e1a8bba5e7749c9c8d9d82f3a85d740b822155c029028255e088ba0d1ac1a2c25c4f468d04d19c1a2c24463028c6491911a0583462028bcd2975a33745a6d8acd8d79a9ad34b56666a4ca979352326a360a07ac20e9801b2f8355c06808095612e2b95c560b89e8d1509a298344f6a0189116a2f2cc5a558aca514945ad283564e4ac9a939351f2604d0708a9297120ae1085c120b84ad3529a4a3b45316822a93519229d8563b08c4e0f8641a1f04c3e02826970fc921e85c446ba6ad6481aaa1b51424bc82975012e08a553c4a476178ec270c0360304c54910a51a1b234210b8668d0c89a0c8342f0485e050311a181242e06854928a52310a44398b471158ddaf1ab5a346ac62d48291e96a3a2c46c568d4a11a1385e1708c2e0d8081311a5c222b8421707d1a0f13419068160d065a812c5e248b44115876290e35a1b6ac349341d228c0561709c2e0f84d2e0905c104981e9103892062340b0681249055af0a35a116ac1ad4829a70434a0768c0cd08152b0224e030ac0413b2da7e134ba868f00d0de927b7a475b47e968dd14279d0472607e2c0dc04138001f 14 5 11 8 6
def case10States := dagTraceF case10Mask case10Stock 7 case10Forest
def case10Check := dagCheckNodeF case10Mask case10Goal case10Bounds 208 case10States case10Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Roots : dagCheckRootsF case10Mask case10Goal case10Bounds
    (dagRefF 208 case10States case10Links 0) case10Stock 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block0 : treeBlockF 0 24 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block24 : treeBlockF 24 48 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block48 : treeBlockF 48 72 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block72 : treeBlockF 72 96 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block96 : treeBlockF 96 120 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block120 : treeBlockF 120 144 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block144 : treeBlockF 144 168 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block168 : treeBlockF 168 192 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Block192 : treeBlockF 192 208 case10Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Nodes : ∀ i, 0 ≤ i → i < 208 → case10Check i = true := by
  intro i hi0 hi1
  by_cases before24 : i < 24
  · exact treeBlockF_at case10Block0 (by omega) before24
  simp only [not_lt] at before24
  by_cases before48 : i < 48
  · exact treeBlockF_at case10Block24 (by omega) before48
  simp only [not_lt] at before48
  by_cases before72 : i < 72
  · exact treeBlockF_at case10Block48 (by omega) before72
  simp only [not_lt] at before72
  by_cases before96 : i < 96
  · exact treeBlockF_at case10Block72 (by omega) before96
  simp only [not_lt] at before96
  by_cases before120 : i < 120
  · exact treeBlockF_at case10Block96 (by omega) before120
  simp only [not_lt] at before120
  by_cases before144 : i < 144
  · exact treeBlockF_at case10Block120 (by omega) before144
  simp only [not_lt] at before144
  by_cases before168 : i < 168
  · exact treeBlockF_at case10Block144 (by omega) before168
  simp only [not_lt] at before168
  by_cases before192 : i < 192
  · exact treeBlockF_at case10Block168 (by omega) before192
  simp only [not_lt] at before192
  exact treeBlockF_at case10Block192 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case10Lower : LowerBin case10Mask case10Stock case10Goal 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case10Known case10Sub case10Goals case10Roots case10Nodes

def case11Mask : Nat := 0xaaaa0000aaaa
def case11Goal : Nat := 0x2200000222
def case11Stock : List Nat := [0xaaaa, 0xaa000000aa, 0xa0a00000a0a, 0x222200002222]
def case11Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case11Known : KnownBin case11Bounds := by intro b member; simp [case11Bounds] at member
theorem case11Sub : ∀ b ∈ case11Bounds, case11Mask &&& b.1 = b.1 := by intro b member; simp [case11Bounds] at member
theorem case11Goals : ∀ b ∈ case11Bounds, canon b.1 case11Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case11Bounds] at member
def case11Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case11Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case11States := dagTraceF case11Mask case11Stock 2 case11Forest
def case11Check := dagCheckNodeF case11Mask case11Goal case11Bounds 0 case11States case11Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case11Roots : dagCheckRootsF case11Mask case11Goal case11Bounds
    (dagRefF 0 case11States case11Links 0) case11Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case11Nodes : ∀ i, 0 ≤ i → i < 0 → case11Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case11Lower : LowerBin case11Mask case11Stock case11Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case11Known case11Sub case11Goals case11Roots case11Nodes

def case12Mask : Nat := 0x555500005555
def case12Goal : Nat := 0x155500005555
def case12Stock : List Nat := [0x5555, 0x5500000055, 0x50500000505, 0x111100001111]
def case12Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case12Known : KnownBin case12Bounds := by intro b member; simp [case12Bounds] at member
theorem case12Sub : ∀ b ∈ case12Bounds, case12Mask &&& b.1 = b.1 := by intro b member; simp [case12Bounds] at member
theorem case12Goals : ∀ b ∈ case12Bounds, canon b.1 case12Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case12Bounds] at member
def case12Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case12Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case12States := dagTraceF case12Mask case12Stock 2 case12Forest
def case12Check := dagCheckNodeF case12Mask case12Goal case12Bounds 0 case12States case12Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case12Roots : dagCheckRootsF case12Mask case12Goal case12Bounds
    (dagRefF 0 case12States case12Links 0) case12Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case12Nodes : ∀ i, 0 ≤ i → i < 0 → case12Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case12Lower : LowerBin case12Mask case12Stock case12Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case12Known case12Sub case12Goals case12Roots case12Nodes

def case13Mask : Nat := 0xcccc0000cccc
def case13Goal : Nat := 0x44400004444
def case13Stock : List Nat := [0xcccc, 0xcc000000cc, 0xc0c00000c0c, 0x444400004444]
def case13Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case13Known : KnownBin case13Bounds := by intro b member; simp [case13Bounds] at member
theorem case13Sub : ∀ b ∈ case13Bounds, case13Mask &&& b.1 = b.1 := by intro b member; simp [case13Bounds] at member
theorem case13Goals : ∀ b ∈ case13Bounds, canon b.1 case13Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case13Bounds] at member
def case13Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case13Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case13States := dagTraceF case13Mask case13Stock 2 case13Forest
def case13Check := dagCheckNodeF case13Mask case13Goal case13Bounds 0 case13States case13Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case13Roots : dagCheckRootsF case13Mask case13Goal case13Bounds
    (dagRefF 0 case13States case13Links 0) case13Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case13Nodes : ∀ i, 0 ≤ i → i < 0 → case13Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case13Lower : LowerBin case13Mask case13Stock case13Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case13Known case13Sub case13Goals case13Roots case13Nodes

def case14Mask : Nat := 0x333300003333
def case14Goal : Nat := 0x113300001333
def case14Stock : List Nat := [0x3333, 0x3300000033, 0x30300000303, 0x111100001111]
def case14Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case14Known : KnownBin case14Bounds := by intro b member; simp [case14Bounds] at member
theorem case14Sub : ∀ b ∈ case14Bounds, case14Mask &&& b.1 = b.1 := by intro b member; simp [case14Bounds] at member
theorem case14Goals : ∀ b ∈ case14Bounds, canon b.1 case14Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case14Bounds] at member
def case14Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case14Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case14States := dagTraceF case14Mask case14Stock 2 case14Forest
def case14Check := dagCheckNodeF case14Mask case14Goal case14Bounds 0 case14States case14Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case14Roots : dagCheckRootsF case14Mask case14Goal case14Bounds
    (dagRefF 0 case14States case14Links 0) case14Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case14Nodes : ∀ i, 0 ≤ i → i < 0 → case14Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case14Lower : LowerBin case14Mask case14Stock case14Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case14Known case14Sub case14Goals case14Roots case14Nodes

def case15Mask : Nat := 0xf0f00000f0f0
def case15Goal : Nat := 0x107000005070
def case15Stock : List Nat := [0xf0f0, 0xf0000000f0, 0x303000003030, 0x505000005050]
def case15Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case15Known : KnownBin case15Bounds := by intro b member; simp [case15Bounds] at member
theorem case15Sub : ∀ b ∈ case15Bounds, case15Mask &&& b.1 = b.1 := by intro b member; simp [case15Bounds] at member
theorem case15Goals : ∀ b ∈ case15Bounds, canon b.1 case15Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case15Bounds] at member
def case15Forest : Nat → Nat × Nat :=
  unpackForestF 0x7e892141c9941a8663905a1580f 4 6
def case15Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xb162c4a910604072e0701 0x26485194392be7c96a4989a1580f 7 3 6 4 4
def case15States := dagTraceF case15Mask case15Stock 4 case15Forest
def case15Check := dagCheckNodeF case15Mask case15Goal case15Bounds 11 case15States case15Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case15Roots : dagCheckRootsF case15Mask case15Goal case15Bounds
    (dagRefF 11 case15States case15Links 0) case15Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case15Block0 : treeBlockF 0 11 case15Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case15Nodes : ∀ i, 0 ≤ i → i < 11 → case15Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case15Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case15Lower : LowerBin case15Mask case15Stock case15Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case15Known case15Sub case15Goals case15Roots case15Nodes

def case16Mask : Nat := 0xf0f00000f0f
def case16Goal : Nat := 0x50700000707
def case16Stock : List Nat := [0xf0f, 0xf0000000f, 0x30300000303, 0x50500000505]
def case16Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case16Known : KnownBin case16Bounds := by intro b member; simp [case16Bounds] at member
theorem case16Sub : ∀ b ∈ case16Bounds, case16Mask &&& b.1 = b.1 := by intro b member; simp [case16Bounds] at member
theorem case16Goals : ∀ b ∈ case16Bounds, canon b.1 case16Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case16Bounds] at member
def case16Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case16Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case16States := dagTraceF case16Mask case16Stock 2 case16Forest
def case16Check := dagCheckNodeF case16Mask case16Goal case16Bounds 0 case16States case16Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case16Roots : dagCheckRootsF case16Mask case16Goal case16Bounds
    (dagRefF 0 case16States case16Links 0) case16Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case16Nodes : ∀ i, 0 ≤ i → i < 0 → case16Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case16Lower : LowerBin case16Mask case16Stock case16Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case16Known case16Sub case16Goals case16Roots case16Nodes

def case17Mask : Nat := 0xff000000ff00
def case17Goal : Nat := 0x150000005700
def case17Stock : List Nat := [0xff00, 0xf0000000f00, 0x330000003300, 0x550000005500]
def case17Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case17Known : KnownBin case17Bounds := by intro b member; simp [case17Bounds] at member
theorem case17Sub : ∀ b ∈ case17Bounds, case17Mask &&& b.1 = b.1 := by intro b member; simp [case17Bounds] at member
theorem case17Goals : ∀ b ∈ case17Bounds, canon b.1 case17Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case17Bounds] at member
def case17Forest : Nat → Nat × Nat :=
  unpackForestF 0x31f818edd298e94074263a1000c6ed5286a92350a1a8480633029f814ed7498ba405c262e1000a6ea53c529a29061482805334c14260900a5e8c18460a014ac0a4e82340291810fc0876664c332019530ca800437281e140d0a05850240219914a08a48042f1c160e09008560427169a0108c42782134020f850f02868041b020b824900826000f 7 10
def case17Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x8608608608608608607e47e07e07e07e07647607607607607607606e46e06e06e06e06646606606226206205e25c15c05a15a05a05a05a05a05a05245205205205204a44a04a04624604604224014003e13e03e03a23a03a0362341340321038001 0x3d531e280ec4c7420384a1ba48d8286a12319318480bc4c5c202c4f15a68a818520a270a130489018460a204810468724c37201a530ca805c3c2c1a150b0a048492822920f0b070482c20169a094f04268183c0a1a020401248fe3f7d1db98dda466cd3f649dad4dd4266952f4495a149cfa46783f3a1d980dc9866402f1a158c09c50461c1f080d8305c0826000f 12 5 10 7 6
def case17States := dagTraceF case17Mask case17Stock 5 case17Forest
def case17Check := dagCheckNodeF case17Mask case17Goal case17Bounds 64 case17States case17Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Roots : dagCheckRootsF case17Mask case17Goal case17Bounds
    (dagRefF 64 case17States case17Links 0) case17Stock 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Block0 : treeBlockF 0 24 case17Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Block24 : treeBlockF 24 48 case17Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Block48 : treeBlockF 48 64 case17Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Nodes : ∀ i, 0 ≤ i → i < 64 → case17Check i = true := by
  intro i hi0 hi1
  by_cases before24 : i < 24
  · exact treeBlockF_at case17Block0 (by omega) before24
  simp only [not_lt] at before24
  by_cases before48 : i < 48
  · exact treeBlockF_at case17Block24 (by omega) before48
  simp only [not_lt] at before48
  exact treeBlockF_at case17Block48 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case17Lower : LowerBin case17Mask case17Stock case17Goal 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case17Known case17Sub case17Goals case17Roots case17Nodes

def case18Mask : Nat := 0xff000000ff
def case18Goal : Nat := 0x7700000077
def case18Stock : List Nat := [0xff, 0xf0000000f, 0x3300000033, 0x5500000055]
def case18Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case18Known : KnownBin case18Bounds := by intro b member; simp [case18Bounds] at member
theorem case18Sub : ∀ b ∈ case18Bounds, case18Mask &&& b.1 = b.1 := by intro b member; simp [case18Bounds] at member
theorem case18Goals : ∀ b ∈ case18Bounds, canon b.1 case18Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case18Bounds] at member
def case18Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case18Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case18States := dagTraceF case18Mask case18Stock 0 case18Forest
def case18Check := dagCheckNodeF case18Mask case18Goal case18Bounds 0 case18States case18Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case18Roots : dagCheckRootsF case18Mask case18Goal case18Bounds
    (dagRefF 0 case18States case18Links 0) case18Stock 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case18Nodes : ∀ i, 0 ≤ i → i < 0 → case18Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case18Lower : LowerBin case18Mask case18Stock case18Goal 1 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case18Known case18Sub case18Goals case18Roots case18Nodes

def case19Mask : Nat := 0xffff00000000
def case19Goal : Nat := 0x157700000000
def case19Stock : List Nat := [0xff00000000, 0xf0f00000000, 0x333300000000, 0x555500000000]
def case19Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case19Known : KnownBin case19Bounds := by intro b member; simp [case19Bounds] at member
theorem case19Sub : ∀ b ∈ case19Bounds, case19Mask &&& b.1 = b.1 := by intro b member; simp [case19Bounds] at member
theorem case19Goals : ∀ b ∈ case19Bounds, canon b.1 case19Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case19Bounds] at member
def case19Forest : Nat → Nat × Nat :=
  unpackForestF 0xcfa2490141993050654326392087442a00f 4 9
def case19Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xb162c4a910604072e0701 0x4c92028c1439254f9e64b2a493107442a00f 7 3 9 4 4
def case19States := dagTraceF case19Mask case19Stock 4 case19Forest
def case19Check := dagCheckNodeF case19Mask case19Goal case19Bounds 11 case19States case19Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case19Roots : dagCheckRootsF case19Mask case19Goal case19Bounds
    (dagRefF 11 case19States case19Links 0) case19Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case19Block0 : treeBlockF 0 11 case19Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case19Nodes : ∀ i, 0 ≤ i → i < 11 → case19Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case19Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case19Lower : LowerBin case19Mask case19Stock case19Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case19Known case19Sub case19Goals case19Roots case19Nodes

def case20Mask : Nat := 0xffff0000ffff
def case20Goal : Nat := 0x157700005777
def case20Stock : List Nat := [0xffff, 0xff000000ff, 0xf0f00000f0f, 0x333300003333, 0x555500005555]
def case20Bounds : List (Nat × List Nat × Nat × Nat) := [(case11Mask, case11Stock, 3, case11Goal), (case12Mask, case12Stock, 3, case12Goal), (case13Mask, case13Stock, 3, case13Goal), (case14Mask, case14Stock, 3, case14Goal), (case15Mask, case15Stock, 5, case15Goal), (case16Mask, case16Stock, 3, case16Goal), (case17Mask, case17Stock, 6, case17Goal), (case18Mask, case18Stock, 1, case18Goal), (case19Mask, case19Stock, 5, case19Goal), (case9Mask, case9Stock, 3, case9Goal)]
theorem case20Known : KnownBin case20Bounds := by
  intro b member
  simp only [case20Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case11Lower
  · exact case12Lower
  · exact case13Lower
  · exact case14Lower
  · exact case15Lower
  · exact case16Lower
  · exact case17Lower
  · exact case18Lower
  · exact case19Lower
  · exact case9Lower
theorem case20Sub : ∀ b ∈ case20Bounds, case20Mask &&& b.1 = b.1 := by
  intro b member
  simp only [case20Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem case20Goals : ∀ b ∈ case20Bounds, canon b.1 case20Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b member
  simp only [case20Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def case20Forest : Nat → Nat × Nat :=
  unpackForestF 0xcf099989173526660450169f8717b0e2ee415cc36ad8c4d30da761a35c306a02d2ea5a754b49a94bd52976a52e54a52ba2b974542a4af5a14eb42856c132d0275a042a92b960572c0a85805ca90bd52176a42e5525caa4a154572a42900b47a76b90315a95ae40c55816bd02d7605a740b4d81475028da051acdb4a9b68d028d260944c1248126d1cd3639a5473468e68b1c4aa38934702a8f0291c09a049a452388a469144d2041d43128862490c092041b408358269504d1a041a00b437b692fa571f42e3db457b08a0293dc1aeb83517049ce0179c02eb805c714b8e4531c40a380520148eb9169722b2e35e6b068b8d6971ab3393467068b8d49712f3123463248c4051701d2e0365c06abad2975a32e0340147e99179322d2b25c562b8ac171322b29934530689914931ad263564f6a098959311f2604d0146e8cd25212e2415c4668a8c91404279db5d3b6a276978ed2e9da5c3d2487c050f42e1da523b09c0211c9e2d13c56276bc6c8d09dad13b5632468644d09da9171242f0285c0d09d1d13a362746a52928a52313a34270bc020fc5e2f0bc5a214b842570842e0bc561e4683c4d05e290bb5a176ac2e93465a80b8561707c020dc09af0135a124b82417009ab0724c0e4881c49009a905a340b06804d3824920134a0268c04d08092b0124e020ac0413804138001f 8 11
def case20Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x2ba0ae06b80ad869eca7069a1a682943a5028e3a3828e09bc26e09b826839a02680981260098025849586560958254195024c493024c093024639182460918246091823e483e20e08192060808a02080060007e8df247a91ea07a81ea07989e607981da67681da07681da07681d817601d807585c687181c607181be46f81be06f81b646d81b606d81b2262d18a062818a0610d8215c257005b856c15b016c05b016a15a81681588d48d51854415101440508540150014004e8d3814d853604d052e34b812e04b812e04a890cf43010c043010c043010634181060400d00040010003f84fe03f04e6b3980e603980e033784cc93300ca13280ca03280c813200c61300cc0029b4a412884a202880a0127849e02780983258496025048e323808e023808e022888811abc6a01a806a01a806a0190c64019005e317805e017045c016845a0112c44011004401100402100040010003a30e803a00d883600d043400d003400d003400d001cc00b4001 0x6784ccd4998b17a8a2ee535ac96b382d5a89a8e0b46c768ab493739229284dcc08b4ed1295aa2c25cc82b8421713d1a63134190699517b262ee0455a08a58ed5b01aae2b4ea069adc9354522b523dc446a7213470229a83dc306b76572c82e56050584b974572c42e55850bb2b974542c02e55050b60996c132e0a75b942b509d6810ac8ae58950b00b958972ad285515c210b98117a862ee0b5ea36bb82d3b01a4d3342a46837e97af92edea5c554ab78949b51ea8235b92bd66572bc2f5705dad0b840156a4291c03d1b06b4ed726d1a4a134820694ad724c9a4b1349c4692a4d20c1a27a3499269180e2201a4e24c98249160a21c124e34a9b68d2c97255264c92898249140a21812478148f0292cd3655a54a3469368b244aa44934802a8e04d188e22d1a4513419069069322094439248604906d2a09a35145da08b54d15a922ad1b5ea26bb42d3a81a6b323d9f4753c8da751acd2349726d1a4d0c41ec483a8506d080d6041a2c25c7e2b8fa1704d262d34d7f692f8d1599a0bba567748cca8f85426bd8454f468e6141c80a3914c734b824171c40a3cb5d6a6b2aad55e1a8bba5e7749c9c8d9d82f3a85d740b822155c029028255e088ba0d1ac1a2c25c4f468d04d19c1a2c24463028c6491911a0583462028bcd2975a33745a6d8acd8d79a9ad34b56666a4ca979352326a360a07ac20e9801b2f8355c06808095612e2b95c560b89e8d1509a298344f6a0189116a2f2cc5a558aca514945ad283564e4ac9a939351f2604d0708a9297120ae1085c120b84ad3529a4a3b45316822a93519229d8563b08c4e0f8641a1f04c3e02826970fc921e85c446ba6ad6481aaa1b51424bc82975012e08a553c4a476178ec270c0360304c54910a51a1b234210b8668d0c89a0c8342f0485e050311a181242e06854928a52310a44398b471158ddaf1ab5a346ac62d48291e96a3a2c46c568d4a11a1385e1708c2e0d8081311a5c222b8421707d1a0f13419068160d065a812c5e248b44115876290e35a1b6ac349341d228c0561709c2e0f84d2e0905c104981e9103892062340b0681249055af0a35a116ac1ad4829a70434a0768c0cd08152b0224e030ac0413b2da7e134ba868f00d0de927b7a475b47e968dd14279d0472607e2c0dc04138001f 14 5 11 8 6
def case20States := dagTraceF case20Mask case20Stock 7 case20Forest
def case20Check := dagCheckNodeF case20Mask case20Goal case20Bounds 208 case20States case20Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Roots : dagCheckRootsF case20Mask case20Goal case20Bounds
    (dagRefF 208 case20States case20Links 0) case20Stock 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block0 : treeBlockF 0 24 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block24 : treeBlockF 24 48 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block48 : treeBlockF 48 72 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block72 : treeBlockF 72 96 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block96 : treeBlockF 96 120 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block120 : treeBlockF 120 144 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block144 : treeBlockF 144 168 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block168 : treeBlockF 168 192 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Block192 : treeBlockF 192 208 case20Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Nodes : ∀ i, 0 ≤ i → i < 208 → case20Check i = true := by
  intro i hi0 hi1
  by_cases before24 : i < 24
  · exact treeBlockF_at case20Block0 (by omega) before24
  simp only [not_lt] at before24
  by_cases before48 : i < 48
  · exact treeBlockF_at case20Block24 (by omega) before48
  simp only [not_lt] at before48
  by_cases before72 : i < 72
  · exact treeBlockF_at case20Block48 (by omega) before72
  simp only [not_lt] at before72
  by_cases before96 : i < 96
  · exact treeBlockF_at case20Block72 (by omega) before96
  simp only [not_lt] at before96
  by_cases before120 : i < 120
  · exact treeBlockF_at case20Block96 (by omega) before120
  simp only [not_lt] at before120
  by_cases before144 : i < 144
  · exact treeBlockF_at case20Block120 (by omega) before144
  simp only [not_lt] at before144
  by_cases before168 : i < 168
  · exact treeBlockF_at case20Block144 (by omega) before168
  simp only [not_lt] at before168
  by_cases before192 : i < 192
  · exact treeBlockF_at case20Block168 (by omega) before192
  simp only [not_lt] at before192
  exact treeBlockF_at case20Block192 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case20Lower : LowerBin case20Mask case20Stock case20Goal 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case20Known case20Sub case20Goals case20Roots case20Nodes

def case21Mask : Nat := 0xa0a0a0a0a0a0a0a0
def case21Goal : Nat := 0x2000200020
def case21Stock : List Nat := [0xa0a0a0a0, 0xa0a00000a0a0, 0xa000a000a000a0, 0x2020202020202020]
def case21Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case21Known : KnownBin case21Bounds := by intro b member; simp [case21Bounds] at member
theorem case21Sub : ∀ b ∈ case21Bounds, case21Mask &&& b.1 = b.1 := by intro b member; simp [case21Bounds] at member
theorem case21Goals : ∀ b ∈ case21Bounds, canon b.1 case21Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case21Bounds] at member
def case21Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case21Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case21States := dagTraceF case21Mask case21Stock 2 case21Forest
def case21Check := dagCheckNodeF case21Mask case21Goal case21Bounds 0 case21States case21Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case21Roots : dagCheckRootsF case21Mask case21Goal case21Bounds
    (dagRefF 0 case21States case21Links 0) case21Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case21Nodes : ∀ i, 0 ≤ i → i < 0 → case21Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case21Lower : LowerBin case21Mask case21Stock case21Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case21Known case21Sub case21Goals case21Roots case21Nodes

def case22Mask : Nat := 0x5050505050505050
def case22Goal : Nat := 0x1010105010505050
def case22Stock : List Nat := [0x50505050, 0x505000005050, 0x50005000500050, 0x1010101010101010]
def case22Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case22Known : KnownBin case22Bounds := by intro b member; simp [case22Bounds] at member
theorem case22Sub : ∀ b ∈ case22Bounds, case22Mask &&& b.1 = b.1 := by intro b member; simp [case22Bounds] at member
theorem case22Goals : ∀ b ∈ case22Bounds, canon b.1 case22Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case22Bounds] at member
def case22Forest : Nat → Nat × Nat :=
  unpackForestF 0x18e863614e992414d843a249082410d800f 4 10
def case22Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x1a2d58b12a44890e8701 0x192430919242090d24209263a88d9d3a54d903a10d800f 7 3 10 4 4
def case22States := dagTraceF case22Mask case22Stock 4 case22Forest
def case22Check := dagCheckNodeF case22Mask case22Goal case22Bounds 10 case22States case22Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case22Roots : dagCheckRootsF case22Mask case22Goal case22Bounds
    (dagRefF 10 case22States case22Links 0) case22Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case22Block0 : treeBlockF 0 10 case22Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case22Nodes : ∀ i, 0 ≤ i → i < 10 → case22Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case22Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case22Lower : LowerBin case22Mask case22Stock case22Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case22Known case22Sub case22Goals case22Roots case22Nodes

def case23Mask : Nat := 0xc0c0c0c0c0c0c0c0
def case23Goal : Nat := 0x4000404040
def case23Stock : List Nat := [0xc0c0c0c0, 0xc0c00000c0c0, 0xc000c000c000c0, 0x4040404040404040]
def case23Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case23Known : KnownBin case23Bounds := by intro b member; simp [case23Bounds] at member
theorem case23Sub : ∀ b ∈ case23Bounds, case23Mask &&& b.1 = b.1 := by intro b member; simp [case23Bounds] at member
theorem case23Goals : ∀ b ∈ case23Bounds, canon b.1 case23Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case23Bounds] at member
def case23Forest : Nat → Nat × Nat :=
  unpackForestF 0x18f863214f9a3014c843e28c093010c800f 4 10
def case23Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x1a2d58b12a44890e8701 0x193030c1a3020c0e3024c263e88c9d3e54c903e10c800f 7 3 10 4 4
def case23States := dagTraceF case23Mask case23Stock 4 case23Forest
def case23Check := dagCheckNodeF case23Mask case23Goal case23Bounds 10 case23States case23Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case23Roots : dagCheckRootsF case23Mask case23Goal case23Bounds
    (dagRefF 10 case23States case23Links 0) case23Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case23Block0 : treeBlockF 0 10 case23Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case23Nodes : ∀ i, 0 ≤ i → i < 10 → case23Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case23Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case23Lower : LowerBin case23Mask case23Stock case23Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case23Known case23Sub case23Goals case23Roots case23Nodes

def case24Mask : Nat := 0x3030303030303030
def case24Goal : Nat := 0x1010103010301030
def case24Stock : List Nat := [0x30303030, 0x303000003030, 0x30003000300030, 0x1010101010101010]
def case24Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case24Known : KnownBin case24Bounds := by intro b member; simp [case24Bounds] at member
theorem case24Sub : ∀ b ∈ case24Bounds, case24Mask &&& b.1 = b.1 := by intro b member; simp [case24Bounds] at member
theorem case24Goals : ∀ b ∈ case24Bounds, canon b.1 case24Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case24Bounds] at member
def case24Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case24Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case24States := dagTraceF case24Mask case24Stock 2 case24Forest
def case24Check := dagCheckNodeF case24Mask case24Goal case24Bounds 0 case24States case24Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case24Roots : dagCheckRootsF case24Mask case24Goal case24Bounds
    (dagRefF 0 case24States case24Links 0) case24Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case24Nodes : ∀ i, 0 ≤ i → i < 0 → case24Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case24Lower : LowerBin case24Mask case24Stock case24Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case24Known case24Sub case24Goals case24Roots case24Nodes

def case25Mask : Nat := 0xf000f000f000f000
def case25Goal : Nat := 0x1000100010005000
def case25Stock : List Nat := [0xf000f000, 0xf0000000f000, 0x3000300030003000, 0x5000500050005000]
def case25Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case25Known : KnownBin case25Bounds := by intro b member; simp [case25Bounds] at member
theorem case25Sub : ∀ b ∈ case25Bounds, case25Mask &&& b.1 = b.1 := by intro b member; simp [case25Bounds] at member
theorem case25Goals : ∀ b ∈ case25Bounds, canon b.1 case25Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case25Bounds] at member
def case25Forest : Nat → Nat × Nat :=
  unpackForestF 0x0 1 1
def case25Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x0 0x0 1 1 1 1 2
def case25States := dagTraceF case25Mask case25Stock 2 case25Forest
def case25Check := dagCheckNodeF case25Mask case25Goal case25Bounds 0 case25States case25Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case25Roots : dagCheckRootsF case25Mask case25Goal case25Bounds
    (dagRefF 0 case25States case25Links 0) case25Stock 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case25Nodes : ∀ i, 0 ≤ i → i < 0 → case25Check i = true := by
  intro i hi0 hi1
  omega
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case25Lower : LowerBin case25Mask case25Stock case25Goal 3 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case25Known case25Sub case25Goals case25Roots case25Nodes

def case26Mask : Nat := 0xf000f000f000f0
def case26Goal : Nat := 0x10007000700070
def case26Stock : List Nat := [0xf000f0, 0xf0000000f0, 0x30003000300030, 0x50005000500050]
def case26Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case26Known : KnownBin case26Bounds := by intro b member; simp [case26Bounds] at member
theorem case26Sub : ∀ b ∈ case26Bounds, case26Mask &&& b.1 = b.1 := by intro b member; simp [case26Bounds] at member
theorem case26Goals : ∀ b ∈ case26Bounds, canon b.1 case26Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case26Bounds] at member
def case26Forest : Nat → Nat × Nat :=
  unpackForestF 0x3db43a3635340f 3 5
def case26Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xe78c70c30341 0xb4b4dd9a7655340f 6 3 5 3 4
def case26States := dagTraceF case26Mask case26Stock 4 case26Forest
def case26Check := dagCheckNodeF case26Mask case26Goal case26Bounds 7 case26States case26Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case26Roots : dagCheckRootsF case26Mask case26Goal case26Bounds
    (dagRefF 7 case26States case26Links 0) case26Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case26Block0 : treeBlockF 0 7 case26Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case26Nodes : ∀ i, 0 ≤ i → i < 7 → case26Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case26Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case26Lower : LowerBin case26Mask case26Stock case26Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case26Known case26Sub case26Goals case26Roots case26Nodes

def case27Mask : Nat := 0xf0f00000f0f00000
def case27Goal : Nat := 0x1010000010700000
def case27Stock : List Nat := [0xf0f00000, 0xf0000000f00000, 0x3030000030300000, 0x5050000050500000]
def case27Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case27Known : KnownBin case27Bounds := by intro b member; simp [case27Bounds] at member
theorem case27Sub : ∀ b ∈ case27Bounds, case27Mask &&& b.1 = b.1 := by intro b member; simp [case27Bounds] at member
theorem case27Goals : ∀ b ∈ case27Bounds, canon b.1 case27Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case27Bounds] at member
def case27Forest : Nat → Nat × Nat :=
  unpackForestF 0x3ebc393231300f 3 5
def case27Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xe78c70c30341 0xbcbcde997251300f 6 3 5 3 4
def case27States := dagTraceF case27Mask case27Stock 4 case27Forest
def case27Check := dagCheckNodeF case27Mask case27Goal case27Bounds 7 case27States case27Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case27Roots : dagCheckRootsF case27Mask case27Goal case27Bounds
    (dagRefF 7 case27States case27Links 0) case27Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case27Block0 : treeBlockF 0 7 case27Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case27Nodes : ∀ i, 0 ≤ i → i < 7 → case27Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case27Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case27Lower : LowerBin case27Mask case27Stock case27Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case27Known case27Sub case27Goals case27Roots case27Nodes

def case28Mask : Nat := 0xf0f0f0f000000000
def case28Goal : Nat := 0x1010107000000000
def case28Stock : List Nat := [0xf0f000000000, 0xf000f000000000, 0x3030303000000000, 0x5050505000000000]
def case28Bounds : List (Nat × List Nat × Nat × Nat) := []
theorem case28Known : KnownBin case28Bounds := by intro b member; simp [case28Bounds] at member
theorem case28Sub : ∀ b ∈ case28Bounds, case28Mask &&& b.1 = b.1 := by intro b member; simp [case28Bounds] at member
theorem case28Goals : ∀ b ∈ case28Bounds, canon b.1 case28Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b member; simp [case28Bounds] at member
def case28Forest : Nat → Nat × Nat :=
  unpackForestF 0x3ebc393231300f 3 5
def case28Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xe78c70c30341 0xbcbcde997251300f 6 3 5 3 4
def case28States := dagTraceF case28Mask case28Stock 4 case28Forest
def case28Check := dagCheckNodeF case28Mask case28Goal case28Bounds 7 case28States case28Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case28Roots : dagCheckRootsF case28Mask case28Goal case28Bounds
    (dagRefF 7 case28States case28Links 0) case28Stock 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case28Block0 : treeBlockF 0 7 case28Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case28Nodes : ∀ i, 0 ≤ i → i < 7 → case28Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case28Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case28Lower : LowerBin case28Mask case28Stock case28Goal 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case28Known case28Sub case28Goals case28Roots case28Nodes

def case29Mask : Nat := 0xf0f0f0f0f0f0f0f0
def case29Goal : Nat := 0x1010107010705070
def case29Stock : List Nat := [0xf0f0f0f0, 0xf0f00000f0f0, 0xf000f000f000f0, 0x3030303030303030, 0x5050505050505050]
def case29Bounds : List (Nat × List Nat × Nat × Nat) := [(case21Mask, case21Stock, 3, case21Goal), (case22Mask, case22Stock, 5, case22Goal), (case23Mask, case23Stock, 5, case23Goal), (case24Mask, case24Stock, 3, case24Goal), (case25Mask, case25Stock, 3, case25Goal), (case26Mask, case26Stock, 5, case26Goal), (case27Mask, case27Stock, 5, case27Goal), (case15Mask, case15Stock, 5, case15Goal), (case28Mask, case28Stock, 5, case28Goal), (case4Mask, case4Stock, 5, case4Goal)]
theorem case29Known : KnownBin case29Bounds := by
  intro b member
  simp only [case29Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case21Lower
  · exact case22Lower
  · exact case23Lower
  · exact case24Lower
  · exact case25Lower
  · exact case26Lower
  · exact case27Lower
  · exact case15Lower
  · exact case28Lower
  · exact case4Lower
theorem case29Sub : ∀ b ∈ case29Bounds, case29Mask &&& b.1 = b.1 := by
  intro b member
  simp only [case29Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem case29Goals : ∀ b ∈ case29Bounds, canon b.1 case29Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b member
  simp only [case29Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def case29Forest : Nat → Nat × Nat :=
  unpackForestF 0x4249169ec918521945e24bc494851d801f 4 11
def case29Links : Nat → Nat → Option Nat :=
  unpackLinksF 0xc2791e71c7131c1 0x8492490511c924a648c9178d2f1252769ea90c51d801f 6 2 11 4 3
def case29States := dagTraceF case29Mask case29Stock 7 case29Forest
def case29Check := dagCheckNodeF case29Mask case29Goal case29Bounds 9 case29States case29Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case29Roots : dagCheckRootsF case29Mask case29Goal case29Bounds
    (dagRefF 9 case29States case29Links 0) case29Stock 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case29Block0 : treeBlockF 0 9 case29Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case29Nodes : ∀ i, 0 ≤ i → i < 9 → case29Check i = true := by
  intro i hi0 hi1
  exact treeBlockF_at case29Block0 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case29Lower : LowerBin case29Mask case29Stock case29Goal 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case29Known case29Sub case29Goals case29Roots case29Nodes

def case30Mask : Nat := 0xffffffffffffffff
def case30Goal : Nat := 0x1515157715775777
def case30Stock : List Nat := [0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555]
def case30Bounds : List (Nat × List Nat × Nat × Nat) := [(case20Mask, case20Stock, 8, case20Goal), (case10Mask, case10Stock, 8, case10Goal), (case29Mask, case29Stock, 8, case29Goal)]
theorem case30Known : KnownBin case30Bounds := by
  intro b member
  simp only [case30Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact case20Lower
  · exact case10Lower
  · exact case29Lower
theorem case30Sub : ∀ b ∈ case30Bounds, case30Mask &&& b.1 = b.1 := by
  intro b member
  simp only [case30Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide +kernel
theorem case30Goals : ∀ b ∈ case30Bounds, canon b.1 case30Goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b member
  simp only [case30Bounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide +kernel
def case30Forest : Nat → Nat × Nat :=
  unpackForestF 0xaa097eacb6cab2912a825baac916ab244aa0966a8257aa0956a925caa2d92a825300317e94d6fa9715aa636ca9715694d6ea9119aa4465a535b69f36ea7cdb2a236ca7c58a9f160a80db2a0160a7c18a9f060a5319a9a346a68d129d344a6852a9a148a6cd129b148a6812a9a048a5317a94a4fa62d7294a4ba5292694a47a529169624ca54d5295244a5290c00c5b90317e40c5e90316e9256e9031669035ea40d3a90349902dba8f34ca2b17e8e45ca2ad7e8ab4fa2ad2e8aa5fa2a96e8aa57a2a94e40b6ca26df240a6fa1cd3a87349a1c9ba8726c9029ba40a6da1117e8435fa10d3e8434b9029b2832649f51f27d37ca069b27d244a02db27d23c9fcdb27f26c9f44a27db6c9f69b27d0289029ae7937c9ef5b27936c9eadb2791709e6db27907090299e75c7c9d8db27626c9d8582760609d6dd240a639c717a71c599c6dba71b6c9ca9b271a6e9c69b640a629029866e45f9b916e6f2449b896e6e24b9029826245e9891666236e988db26b26c9889ba6226d9889b267a4499e8f26792499e0a262269996db26596c99618262265990db26426c98898a6226198b17a6226090258a5945f96516e6015c96456e5f16c96452e5912f9644ae5d03096449e5996c9665925995c96655259944966062591239025824a45e9291664a36e928db25626c9289ba4a26d9289b252a4494a8f25292894a0924a269942db2509609421b24a26593cdb24f26c92898a4a26193717a4a26092edb24ba6c92e9824a16292b17a4a16090218a4145f90516e4805c90416e4706c90412e4102f9040ae4513090409e4186c9061924185c906152418449060b24102390218000c578f51f23d37c8f49f23d2708f45c23d0706c159e31d6d8c71ba31c6d8e2d7a38a5e8e294a389528e214a31c6c8dedb231b6e8dadb231a6e8d71b231a628d11b2342608c658a3246c8c8982321608c6189b056689f5b627c6e89f1b62d35e8b497a2d2528b454a2d05289f1b22c36c89edba2b36c89e9ba2a46c89e98a2946c89e58a2846c89e189b05656c11be264566c11ba255666c11b6245746c117e234648895b6224656c117a1f56687d5962045487d1ba1f46d6c11761e36c86f59a1d36c86f5961bb6d86ed75b034682f17e0bc5b86715a0bc5a85adb216a6c85a9821696085a1820bc5784517a1145d844d7a1125e84494a1325084454a11a508465421105282f15a1045482ed7e0f46482ed3e0ba3f82e8ee0cc588331420ba3782e8cdb034482ad3207b5481ed120934481e5220834481e121b024f8131520534481452205048812d71b024b80f1b1fe56680b1b1fe5657f91b5fe45d7f8d19ffc5a7ff159fe3447fa8d1fe2466c0929b02497e117df845b7e8db1fa2607e8581fa0607e115df82537e2911f82436c0921f73446c091df636c7c5599f536c7c5595f136d7c4d75f134e7c48d9f1c5a7c7159f12346c0919b02457af17debc5b7b4db1ed26c7b4581ed0607af15debb5f7aed3db02447aa931e44547a6931e43547a2911e424479ed11e423c798d11e62447904a1e4b44792911e40286c090de346c757599e246c757595d5c6d757175d5b4677d169df456756d11dd344774511dd048756935dbb4476e911d5a4a756925d5a487668d1d5a46756915d5a44758911d623c758491d6028756905b014a72f17dcbc5b746db1d1a6c746981d1960746181cbc57742551cb95373e591cb94372e4bdcb92b7360c1cb927730511cc01872e48db014872b1b1bad667271b1bad656eb1b5bac5d6ead19c6c5a71b159bab44712d11c4948712111baa4d70cd11c32446ea929baa496ea921c12346ea919baa456ea911bda446f68f1bd9286f6091baa416eed11bba486ee911ba94a6ea521b004a6c317db0c5b6dadb1b6a6c6da981b69606da181b0c576d6151b08536d2191b08436c20bdb082b6ca4c1b08276c4111b102c6c208db004800314daf2586771bd9dc6b6b0df1ac2706b05c1ac07067719da9b446a6921a99486a61219dc636a29519dc5f69f5b19dc5b6975b9a63446975899dc5967715da2c5e68ed11a2c5268a9b99dc556871b19e5646831519e34467f1519e2446785219e04867714c00a5f5b75bd9c3545b75ad9b2646651f19937c6645c1990705b759d96c5465ad519695865a1616dd635b6dbd94455650959942555b6db992a6664a9956db6d5b69996da5f63b5a98ed6663f1518ea6e63a9296da5e62cdb18b254632d718b24c62c4a18b0285b696d6da576251a9894665b69598825c61ad9186a5461a9316da536169517fb6e6129917fb6d5fed297fa5e606931819286060a17fa5a5fe9598024c5fe9496da455bb17d6ec5b5eed817ba6c5ee9817b9605ee1816ec575e6911799485e61216ec535db1b176c605da9b1769605da1816eb575d0921742445d0521740485bad3d722385c84e1720385bad2d6eb475c31516eb435ba97d6f26c5ba8ed6da445b68f800a5b53b1bd4ec6d5af5f14ec6b5a6df1699705a61c14ec6759f1b16796059e18166d7459ad114ec6358ad1962b4458a9256423458a9196324458a9054ec61586d116157c53b17d5e57c57ed115e5705789215e24453b16d5746c572d115746055cdf15b35055c9f1572705651b15946055c5c157c6c55f1815707053b15d5447c550d11542485505215404853b14d4ea5f546d8552350546d154ea5e5429114ea5b53cdb94f24553a96400a57536d9127d6f53295127d6b5271f149b7c5269f1499705261c127d6751d1514735451c5614705849f58d4627c49ed9d4356d50d1854326e50c9b54326c49ed9940b6d5029b940a6d5029b127b6549e9bd3f25649e9b93e36649e9b527a5f4ef5b93c3444ef58927a5e4e8db13a24c49e96d27a574d91b9383444d9189373604d89993625249e9593525c4c6d91342544c6951332544c6931319284c60a127a534c0dd13035449e8fd2f2644b4db52d2654b49152d24449e8f9283664a0d952835e4a0d152a2544a09b92826d4a29312825649e8f400a533eb5bd262483eb5ad23b7c48e9c12397048e1c0fad67484d1121248484521210483eb58cfac6f47d1a51f4613eb1b91dd7c476910fac6b4711751c2463eb1a91b37c3eb19d1756e45d1651745145cdb91736c45e9b11726e3eb1991646c44d5d1133444531911324444c521130483eb18d0ac6d42b1751135c42ad190ab4443e8d10aa46438d110e24442a5290a94842ed110ba4442e5210a84a42a120fac624215a1085644211f1084743ea9bd0345a40d1590345540cdb50336640cd950335a40cd59033553ea9b9022443ea9acffd7c3ff5c0ffc6c3ff190faa673ea98cfe2443ed1a8fb4663ec9b4fb2563ec918fb2453ea98800a4f3e6d90c656f3195acf6c7c3dadf0f69703da1c0c65673d1150f43543d0560f405831958cc636f3c89b0f2254318daceea5e3ba974eea553ba914ef2443ba8d4c636a318d9cebd6e3af184eba6e3ae9b4c63663aa9b0c6363318d7ce7c6a39f198e7a4639e914c635e398958e6255318d74e4b78392da0c626f37d1b4df46537c9a8df26937c984df25a37c958dfb6437ed50df24e3189b8db37c36c990db254372db0db24c36c4a0db0283189acd3a5534e914d3a44362d10d3a3d35c910d723c34e4a8d3928352910d4a3c3524a0d382a34e0a0c626a34ada0c626733f5b8cfc5d33f154cfa5933e944c626633a9b0cd374334990cd24c31898cc936a32e9b0c9366324d78c926d324954c923d318988c625631a978c6a4531a910c623e00292c83d6f30d158c345530c958c325520f5b8c1e7c3071b083d6b20f5a8bf37c2fc5c0bf07020f59cb4d6e2d31b8b4c6d2d2db8b4b6c2ee9b0b4a6e2d29b4b4a6c2e31b0b8b6c2e29b0b49622d2580b5c6c2d6db0b5a6c2d6580b48622d218083d662cf1b0b2e742cb1b083d632b51b4ad45e2bed10af9482be120ad4522ba910ad2492b4918ad24120f588aa5782a95c0aa5682a89a0aa26420f1bca946c20f1aca45702915a0a4560290df0a64502909f0a42702905c0a407020f19ca146c284d10a1248284520a104820f18c9e5782795c09e5682791a09e46420e9bc9ca6c27291083a6b25f5b897d6225e99897a5e25e97497a5c25e9389825c25e8d483a6a2495f09536c254580950602495d0925702495a0925602491f09247020e99c8bd6e22f1888bc6122f1808bc5e22f1648e36c22f1488bc5122edb88bb6222ed8483a662289b08a23c20e98c83a4f21b5b886d6221ada88745021ad9883a4e20e92c8436a210d988435e20e92400a4720a9900156f206930813540055ac7e47c1f8df07e27c1f85c07e07000559c7d24c1ed1507b3541ec5607b05800558c7a264004dbc77c551de95877a551de9500136e1d4d907624c1d4d507534c004dac7427c004d9c73364004d8c6fb6d1bed747125c1bed586fb551be8d8013621ba9b0013571b69506ad6e1ab5886ac5d1aa9786aa5d1aa970013561a0d746825e1a09746825c004d54673700049bc63c6918f18463c5918e9a463a6118e9640126e17cdf05f26c17c9505f24c17e9105f92817e0a05f23c0049ac5936e164d885d25c164d58592661649785925d164914592441648f85923d0049a85737c15cdc05736000499c4bd6e12f1b45436c1505805406012f1944bc6112f1644bc5112e9b44ba6512e9884ba6112e9804ba5e12e9644e26c12e9484ba511311804c45012e9180126612a9b0463741189b0462541229904624c11e9104623c1184a04602800498c3ba6e0ee9b43ba5e0ee9744325c0ee9143ba440ee8f8412440ee8f43ba3c0fc9103f23c0ee4a83b9280f29103ca3c0f24a03b82a0ee0a00126200497c33c6e0cf1a83936c0cf19836b440da910369480da12033c620d6d5033a6e0d291033a620ce9180125e0c6db831b620c6d580125d0c295028b6e0a2d882f25c0a2d582e25c0a2d5428b4a0a29b82c24c0a29a828a660a6930299280a60a028a620a29740124504717c11c5b092db024a6c0929802496009218011c57084d2021344084920212440845202104804714c11b5f046d6c1cc6c0731801ca6c0729801c96007218011b57068d701a2380684e01a038046d4c1824406052018048046d3c11a5f0589301624404696c11a570509701425404694c11a4f04691c122540468ec01244040d90102540048fc0936a024d980e254024d740926e02e9100b92802e0a00926a02499809262024958092550048f801b6e01e8d001b62006d5801b550168d001a6a0109b00425c0069980324400697801a5d0069140123d00290c0003f 11 11
def case30Links : Nat → Nat → Option Nat :=
  unpackLinksF 0x36785d9d076740d99136640d99036250d860f5e0ed78035dc1d7217555dd520f5480d52035441d4a1f5280d4a0350c7d3f134fc0d3f034ec4d3b034ec0d3b034dc4d37034856d1c174682d1a034584d16034580d16034484d12033f16cf7173d81cf30f394ece20f350ecd40334c1cd3033346cb07729c9c9c2f24c9c9303220bc880321c1c86071c55c71031c01c70031bc1c6f031bc0c6f031bc0c6f031bc0c5e471780c571f1581c55071483c52031051c2f4b0b81c2d070b40c2d03084cc21030744c19130640c14170500c10130400c100302c5c0b0302c0c0616fe8cbf516fd40bf112fc40bec16fb00be716f6ccbdb02f6c0bdb02f6c0bdb02f5c4bd01ef343bcc06f243bc902f240bc512f140bb446e892ba202e880ba202e802b9f06e50bb910ee401b8d0ee340b8d02e283b8a02e280b8a02e280b8a02e280b8612e180b8602e180b8116e040b8102df44b7d02df40b7b0ad9d4b6702d9c0b6702d981b6602d941b6502d940b6502d901b6402d900b6402d900b6402d900b5e1ad351b4a0ed241b460ed180b4602d0c3b4302d0c0b4302d0c0b4302d0c0b3f12cfc0b3f02cfc0b3a16ce80b3a02cd84b3602cd80b340acd00b3402cd00b3012cc00b2e0ac694b1a02c680b1a02c641b1902c601b1802c600b1802c5c1b1702c5c0b1702c5c0b1702c5c0b111ac011ad99eb505acf16b285ac516b005abb16ab8daad06a9c6aa216a880aa202a880aa202a880a9d16a740a9b0aa6c0a990aa640a9512a540a9406a404a9002a3c1a8e06a284a784a9e00a73169b85a6e029b80a6e029b80a6e029a45a69029a01a680299c1a67029981a66029941a65029901a53469289a4a02900aa40028d4ba34068ac9a2b028a81a2a02880aa1e0a8741a1d028701a1c02840ca100282c5a0b028242a080680c59ee567b419ec067b009ea0a7a809ea027a809ea027a809e41a79009e40279009e40278829e20278029e00278009de0a75c79d70275819d60275419d50275409d50275409d30a74c09c04e70009bb166d859b6026c459b1026b059a03268009a00268009a00267049951e65409930a64c099206644198f0a62c498b0262c09890a6240985125d119624a588096202588096202588096202574595c06570095a0a538c94e0251c7947025142945025101943065042941024f4493d024f4093b0a4a919184a46009180246009180246009180244c59120644419062e41809011640408fd123f408f8163e008f4123d008f4023bc58ef023bc08ea16378c8de0237028dc0236c18da0636028d41235008d40234828d20234808d20233848ce0233808cb0e32c08cb0232c08c80e32008c80232008c80232008c80231048b0522c008b0022c008b0022c008b0022c008ab162ac08aa062a808a9062a408a9022a408a8062a008a80229828954625408930a24c089206244188f0a22c488b0222c08890a2240889022240885122140885022083882022080882021fc387f021fc087f021fc087f021fc087b121ec087b021ec08780e1e0086452190086402190086402190086402190085f1617c085e06178085d06174085d02174085c06170085c0216828494608a78210606488160e058081602058081602040680e0a038080e0203808032e00c07fd19ff017f619fd807f601fd417e739f8077e001f8007de09f7807c955f2407c60df1807c409f1007c305f0c07c301eec879c7de60479705e38978e01e30278b05e28178905df4c77c05dec177a05de417721ddb8476c09db0076b05d7cc75f01d78175621d20e74021d00073f05cfc073d09cf4072855c98272505c94072309c88172105c6097111dc44071101c0ce70301c08170105c0406f921be406f805be006f705bdc06f605bd806f601bd806f211bc806f201bc416e23db8806e201b8806e201b8806e201b8806dc19b7006dc01b7006d715b5c06d701b5c06d701b5c06d215b4806d201b4806d201b3846ce01b3806ce01b2c36ca05b2806c905b2406c901b2016b649aa0e68785a046673399c8166c199b0066a099a0266021980066001980065c1197006542194c16510994406510194016500193c16385d8e00636098cc3633018cc0632058c41631018a486270989c06231188c062301888162201888062201880262001880061e0984cb6120584806120184806120183066081181826060181025fa297e805f5157d405f4057ac95cc7d72c15c32170815bf0d6fc05bf016f815be016f805b8196d825b6016d805b6016acb5ab016a035a80169825a60169805a60166cb59b0166c059b0166c05941d640459001610c584015f08576195d80576015d415673959815660158065591d56405590155c2557015542555015015540014f4353d014ec253b014e8153a014e80532214c41531014b0552c014ac152b014ac052b01474e51c05470051a0946415190146015180146005160942cb4ec7d3a434e80538084e00138004e00138004da1936804da0136804da0133cb4c91932404c9012ece4ba052e804b4192d004b4012a8a4aa0128884a20128804a10528014a001280049f052217488012182486012180485052140485011f4847d011f0147c011e04478011e004750d1d40475011c83472011c80472011c8046f0d1bc046235188046201188046201160a4580116004570515c0456051580455051540455011111444011004440011000440011000436290cc3433010c81431050c40430050c0043001094b4067d01413fd20fe833fa00fe803fa00fe803ef2cfbc03ef00fbc03ef00fa463e60cf9803e600f6cb3da04f6803da00f6413d900f6013c648f0c33c300f0813c200f0803b72cedc03ad28ea833a904e9c23a700e9c039c2ce70039c00e54739500e54038e1ce38038d04e30138c00e30038c00e2c138b00e2c038908dd1537208dc8037200dc8037104dc4037100da4836900d98336600d9803630cd8c036300d80336000d80036000d80035d0cd74035034d40034a18d28034a00d28034a00d28033c38cf0033b04cec033b00cd4633404cd0033304cc8133200cc8033200ca0a31b34c6c031b00c6c030c3cbb5f2e718b9c02e604b9802e600b70a2db04b6812d418b18e2c600b1802c600af882be00af022bc00ae432b900ae402b60cad802b600ad802b600ad802b210ac802b200ac802b200ac802ae10ab802a134a84029f08a7c02981ca60029800a60029800a60029314a4c029204a480292009f5527d009f4027d009f0127c009d08273049c0326f049bc026e049b8026e009b4126d009b4026d00988b2610498402610098402610096c625b0096c025b0096c025b00944a25100944024d10930124b04928124a0092412490092012480091c123b308ec023b008ec023b008dc4237008dc0237008dc0237008b4a22d008b4022d008b4022c048b0022c008ac122b008ac022b008a8121944864021804854321110840120e08834120d0082c2202247f841fe007f801fe007dc71d87c75c11d31074c01d20472491c80471c11c50871011c3046f071bc006e821b9046e011b7046acc1ab0069c41a60469801a50469401993066401990065c219604628c18a006184185045e8b17a005e8017a005e41179005e401674859c01631058c016204580216000580015f0457c01533054c015300548115200528814a0050c71430050c01430050c0143005081134384cc1133004cc0133004cc0133004cc012f1049c812604494112500490112304488112200488012200488012200458c11504450111400430810c00430010c00430010c0041c51050841401040441001040041001040041001030440c01030040811020040801020040020eb543ac00e9083a010e8003a000e60839800e50439010e30436890da0036800da0036410d90035440d50035400d50034830d20034800d20033c30cf0033c00cf0033c00cc0c33000bf342e850ba002e800ba002e020b8002e000b8002e000b4102d000b3042cc00b2042c800a72c29c00a70029c00a01c280009f04278109e00274109d00270109c00270009c0026c109a04268009a0026800951425400863c2180086002180086002180086002180081142040081002040081002040081001ec607b001ec007b001ec007b001ec007b001ec0075181d40075001d40075001c44071001c40071001b8306e001b8006e001b0206c001b0006c001a8206a001a8006a001a410584415c10570014850510414010500013c104e04138004e00138004a10128004a00128004a000fcb03d080f4003c040ec103b000ec003a040e8003a000e02038000dc1037000dc002e240361001300001 0xabd7c0295b1a4454ab49a0c3a64aa4952ad36c324d80c3264ab2911af36e4e8d88cd35a2aad584526e2b89a85126617c988c7a5e02c968ab25658a94aaba45aac9100a23e3248f463d6c30e972a8a500d95b8ae56a1455983a5622f5174c7c5925315562c516a29b94da6230e97896a5d3e6928aa246aa4970c9368aa2d90e3a7c25a9b138a5489b5be99d6e8935b6a746ba951aaa3c69a4f19e9346689b18e24c61a4f15e93456a7b155aea6f6729ad60a6753498eada5f30a976ac25baaa966aa257aa6956a825332294526a4f3e492ca9a4720890e9257487d5c23fc64a98db23c56e87d5b626466a49196a6c56a9715638454a4959a22565a9319aa44658b319230c5e87d17672a6ca02982a2160a82182a236c9909b268a60a80182a0b6c93c9b253a60a805822256e2c55b62646e1571b62645e88916621452891146a336ea8adb27226e2ea9b4ba26c02c9a494a65a009885026113e982a1962a845829f862a7c1821535c79e8e1fea34a744e29b83885516a19c56a74d11d724876e9129b048a6ed11bea4870c9129b1488c35b63c56a88559a245651571ba30c6d2c517a3c45da78d1a9db440d8935e724a106924402487f89189424523e9105f241a7252a9c148a6a12a9a0484671d15f46c11d17298a5847095296244a62d705935027c95186b6a57ad992635e184d4851a6e02c9a80aa662b49884425e59296809a5617c9484723e1648f459c5c47093295a401471b8b2c6a253198ad4620d917964c5a027158654526709a95e2664769788125247093839a4da5893059358a56d5052a746429b039a5ca54912a756fa955baa3d6da4b59e91d6588f58e1ed62a4b19e9ec66a4719623c5fa6717a1ec5d6b89bd9ba6b57699d4c26349697cf8a5b2a295c80a53a6493d1ba4da6092e97a49a5c91e96a45a5290c58a4188b9f22456ca491a225460a34df284a7c9c09c2611709241c29256e87f5b453c6e1571b62145e89517690b6ea229ba74a629b458a5806287f5f29256c8835822145ca32df28427c9be9c2609709221c29256e88b5b453c6e2c51b62445e8831769036ea209ba742629b258a57862154db05536ca411ba8cc6da42dba8d36da44d7a90b4ea40d26373428aed0687a6ea269b68726ca0a9a67b2659ce98a782619cc9826c1629ae5825706295a1828f34ca391728ec5fa36d7e8d34fa32d2e3f343a3097e8ba5ba2c95e8aa536b693d9aa4b56e91d4ba434948fcf823b29a8dc802331419f289b7ca089e0bb2749c69c26a1709541c035b6c0d6db280d6c9ac58256060a015ba71d6d13f5b28846ea111b688b6ea12db688b4ea20d26363428aad0687a6ea1c9b26a9629a65825586295218039d6d2b55a438d6514758496c6d58b1a4c446531f184bb26625299503a5e6689695aa5652c9490324e3de928a5a461fe9095b34c29917285c5f52d16d1745740f14e8535f1fed6da2b5740cd4e84b4fa10d2e723478fad0e83264a028f27f9289f80a277264a068d27f1289f60a05536ca069b0d8a609a458254060a02db035a6c9a2582538609fedb27f26c35c9805496094c1827e36c9f69b0d526099e58054060a0b1f28237c360dc094a7434299189254a049128023c99c5c27e9289481c27d028155580bba6c9de982669609461827bd6c9ca9b27a9609e61827ab6c2e29b276a60152582510609e6db0b626c9d8982659601501800b67c29f5f15d47c9f0df27b36c9c89f0bb26c9d69827a1709945827907094018277b6c9dc9b2769609d81827847c9c6df0d83789d6dd0baa7c98c5c24e07001f1b26296093618007c6c9ca9b26496093e18007d6c9ca9b26416093c1827456e9bf5b674c6e9c11b674c5e9d1166354528a714673b6e9ccdb27226e9c69b4ba26c98e58a6216093a18a4d0606b4db98c36a568d986fb62492d78dc35a294d5857b521469b84726a170998ad26231e9780a25a2a095962a5202c8f8d823d6329726f2443729b27045f9bf16e3e4536b497e6ea5b14295c6fa5349293e6e24b4d891c57a431531b262a6092a18054c6c9ac9b264a6093218268d6c9ac9b24c0609a491268a3c9a0492678285671b266b6c9909b26616c99618262c6c992db26426c92e18262c5e8d114a6cd6e9835b66d46e9851b66d45e9b316633c528a31466c36e9aedb26aa6e9a89b669a6c99c9a66526598e98a632619889824b0629281826015c97c5b25d0309705b25b96496c5725a9549685125981898517e60c5b8f714daca5f66696d58a5752894d2424f3dc92ca4a471fa90e5f95b97a52e5e12f9764ae5c92796448c5446c9369824a9601511b25626c93e9824c96094f5b25626c9305825424494e8f25312894a0915846c946db24f26c9445825086c9371b24fb6c93c9b24b96093717a32c5292b1b24cb6c9309b24ba6092b17a3245295f5ba48d6d9611ba4946d96117a57c598c714a27c5195cdba56b6c9569ba5526d9529b2522699409964ea629389864d26092c58a4a1609201724706c9144c24406c90e1924305c90a152420449060b24945f92316e3d4536b097d9925b55c95d49a5348e93cf6a4b29091c7e24391e16e4684b9180be4582b91209e41023a4b5be91d6e8875b693c6fa4d1ba25c6da4f17e9345ea4b16e91c598f314e3145289d1468fb6ea28db28926fa1a9ba8626da0e9b27ca6b34c9a678a672d0996752639c498a70a619b6981aba5f66296d56a5752494d2324f3d892ca3a471f690e619629625824986290218218b6c7ba9b1fb260748581b6860862db1fba387b88d1d39386e20e1eeb6c37ed921823474c4e1b803885ed11fb248132911d29486de122173447ea921eda44748521b704885ad11fa2487b4911d19486da1222556c8835a23fc7c8fcdf2163448fa9f23e2707e6921eca448f65c1d11488f41c1b6048854d1237b6c852d7236a6c8d6982349608cc1821e34480e921f624478c521ca8488ead7a3a25e8e694a391528e214a37b6c852d7236b6c8508d235c6c84ed12341608ca182133448d31b212b448d098232060848d1211b448cd1b2113448ca982321608835ba3c56d8ef1ba3b46d8e11b22645e8951763736e876d1a10b448d89ba3526280c929f5a468ce589e294a8c6189ca04a8b0db22b26c8a8982291608a01821d34480a921f5244788521c98488bcd7a2ea5e8b894a2d9528b414a2c36c8acdb22a46c8a51b22846c8955ba30d6d8c11ba2fc6d8b31b22245e8831762bb6e872d1a2aa6e8a698a0224a7d291a2896278652a2786272412a1f5788955d22156487f1721ab447f2921efa44752521b98482bd5ba1fc6a88b1a62646689915853c5525a97463a5930c9540a25189559a24565157198af46588b17a1f45d870d1a01a4a7d0919e114a72212a2346c87d9f220e748915d222c7c868d11fc2487bc911d41486e41222346487f5ba22d6d88959453c66889194af45e0e693459a4927c914472418811b219b44856d122045488559a20d6587f1ba1f46d2c5158af45586ed1a19344804929f3a46782529c804a878db1ffa387c68d1df13871a0e21d36c856d70b0b642c2d52002387c88d1df93871c0e21c56d86f5aa1dd668735961ab6e870db61a35e86ed761935c8288f600a3a81a8e5ff2387ca8d9f72357c48d1ea2317804e9de93871e0e9c603886715215d6486715a15c5585716218b6c8609b217a6085c5821686084c5421205084c942118508489421195085717a1545d852d7a1425e84e94a1295284414a1045483d1920d4588331421ac5f86916e1945a85915e10c5683ed7e0eb4f6ac97d9825b55695d48a5348a93cf5a4b28a91c7ca438388fe0da3b8308de0ba33698d720ab4c7fa8d2091388200e0b0b448188e10fa347784e1c5838824d1205a48438910b0148714122083448149210c244774520af84847d1f1a5c6c17d1720a354826d1204a5843c951fe2447725620894871016207848818d11e9a448165220504881b15204b5c7ccd5040b50250951da95870816203c6c7fed1202c6c01719005c54800d120035c7fa8d1dc13870e0e20045a7ff15805b4c7fa8d1db93870c0e201d6d8055aa03566809595fcc6e8071b5fc45e80517600b467fcd11fe2467cc9148fa4476c529da14870a129c18486aadb8eeb6a554d9932b62488d78e4b5a288d58483520349b8ae26a1449980a26216e97964a5a0269584725217c8f840a3d7eedb0dfa6c7ec981fa9607e818133254122991f8a447f317dfc45b7e715de745338497ceea5b55495df925363a93ce4a4b28891df8243107171f734443c931f32487a4901d8948700121f636c7c68d1f536c0ded9037b547c88d1f225c79e8f1d99287040a1f245a7c7159f456d7cf5a9f5d667d3595efb6e7d0db5ef35e7ced75f334e79cd344034c7ca8d9f12347644e9d81387020e9bf83825b1b8ae46a145198c1c620e717964c5a0271585345267c9b997a6a24299948262450978f525a2409587c25243c9383624d7badb04cb607b89b1ed9607b41819fc54453191efc5f7bd16decc577b0d7d97b5b242d5cadb537aed3cf534b240d1d63b434f0971eaa4c79e8f1e69287940a1e9a4c7a28d1e61287920a0b0b44104921e8a4475e521bf04879ed1037a4475c521be84879ad103f248798910b01486f8121e53440f4921e4a44758520af8487a915040b587a4d5065a7c4ee9b03625c7a0911e723c756561e59286f4161e402878d1b1df3447891b0b04642c1151dfb4477ed71dc2387668d1bc83877f169df456778d11dba44776511dd048770d11dba446f0121d734c7668d1bb83875e911d723c75a491d60287855b5e0d6a78b599e1d657531b9e146d751179e0c5d780d19deb44772935db24a76a925da248764919d8a45760911d5a416ec129ba84874edb1d326c74a981d2160746181d095473e591cd830732511cc01875317dd445b74515daa25f65c96d54a5751e94d21a4f3d292ca1a471ee90dd015373c50dce92f7384adcd12772e48dcac6c71ad11c9c6c2bf190afc5471cd11c735c70e8e1c12346f24e1c745a71b159c5b4470c911c5148712111c3b4470c911bc1486fad31c12346ee4e1bf2446fa8f1be1286f6091bcb446f0921bba447235b5c856a729599c95656e71b9c8c6d6e5179c845d71ed19c6344710935c2a4a708925c1a48702919c02456fe911bd2416ec529ba9486e2db1b826c6de981b71606da181b58546d2191b29306c6111b102c6e717db945b6d915da9a5f65a96d5425751c94d2124f3d092ca12471ec90db50536d010db382f6cc0adb20276c208e26d6f8935b623d6b87b5aa3cd678c559a2756589b1be25c6e8931b623c5f88717a1ec5d86cd1a0b3446a49bd9626b54e99d46a6348297cf3a5b28295c7aa5381c93d0a24d81092dfda4a7f4925f7a487da91df0a467c0915eb24478e90c3b241754529cb1486e8129b004832e9503656c0295a04556425b581a6c68691191af2586a29514ac644109305e2405335f1adb7c40e9f1ad2706b25c1ac070699161a3c546975a1a356425b1b05f468035190364606acd11aaa4867c911aa1486a61209fd7c0d95b1a7c683131908f2646a2951a1c5469f5b111d603111910725c41093058240698d11a6d6e6975884546e2c51a853c6617d1883645e44717509a5d27a95439a4d5929249f24558a9046557c313171a145040e9f05827054695106a4c68ed119fa442c55b40a56914f5940d5613131b896c6d691179a345268a9b8baa6d2e89b164a692529947926258a9859525a5469590624e4249349e2451e4909a1c6c682d119fa44445161a0c5467f15111d6868559108c7c25b1b1a034467c9119e9486781213fd6f5b75b93dd6d6bb1bdae46b6af19da94636a117cc2c5d69d16da545969315da245567714d0a4516569ad93a6a6489a5532675449993fa634f69855325754495991a5541e93d02a4e3cc92c9da471e690c7724226edb0cc3605589917ea443f893186b58670d5190a6c62699039a5c02c960b2a5411c9417e2440e49b19b2645f48d17c2445ee9119ac7c668df18c3700e29f00b2782529d047270640971892545ec911999706641c161a445ea8d17a2445e6911984543bad6197b545849517924465c5619685853edd1293705189916fa4437e9b18fa4c6168d14556e4a55b49bc5d6551553f26653e99594a566509554325463c9385e2426148d584a4453ed992e36564c99992a65502991842455088f92923d4b95b8ae56d2f51b439c69253194534614fc9b851a6d4fc9792e2594b094930a5103a9289aa463c2da0eeb58228d518da6816c980ab25460c9112b23c6329818fc5437ed5190d6a64159855c6e0e71a838c662bd1884745e16d1758f26e4ac988f125a3ca96498a56188944c7a4d63a92841a4910092098a460269145f2416209518ca3c2ba9118cb5c5f2d11822446069118db6c368d91813543409d18d2546309304723c62e4a18b028330da08a3643c0d605ba6c36896187a5060291055d6e2cb5a894d662bd58989c6a625198da45e02d174c7a5d02896409a5518e944dda491da9058825c2ba9105b36c61ed917fb54176d304ea7461c95186a4c02c8f185a54612990ef24860a9317ca3c6084a1818286009318536e610db54f3654aad88efb5a25ed5983b4a5429994f26560c9798125a6029597fa524c08f92aa3d0e4db17db605f49b17ca605f05817b860586d10ef2485ea9117a1485e612178c6c5e118177a6c5dc581768605d6921752445d2521740485cc8e1729385c80e170b405c31516f26c5fb17d7e45b5ed15d794535d8d5d73b4f5c6d2d713475c0d0d6fa5f4b696d50a574c094d0224f3c892c9ca471d690d6ea3b508db54536a4b0d9930b650d0d78753521469b94226d1109780a25a2a09585f2522b88f94523d6735bd9bd6b66359d96563656dbd93b6e648db55036753ad952fb6349ed8901b5f3c6d6cee35a270d5c973561d2d4d502676469994ea6564497d8e25e62a96cd325a62895d88a5661894c58a525fc9156e2444be8fd6da3e49e8f45357c5af1e0bdc7423c9700ea50232910af56e02d5a80ad661575896046a575198bdc5625315496a5d58a964c32555929450124d24a91568c545af5f11cd702531d0ffc644109f15e2442e71b1684602dd1b167c600e79f093d7c2f71b1674605aadf15aa7c5a85c1698705a31b15b26c5a0581678604735e1675742f51f166b4454a9f08c25403a92090a445908d15fc5a5731596423458c9115f56a57159855c6e11d1a85c4662bd18839c5e47317565b46594d1152a6e51298900a5d3b29688ba562489543624d3b292964a4958e9189424523e91162a41586d1037a445855f08f25c32c9415fb441389b16057c57d5c00ac7c0e71e094c7411d1c15ea48578911599605601815cb4456c9b15916055e1815b3505671b1594605611b157c600e79f00b6782539d05c6705751b15c46056edf15aa7c5689c15897055c1c005a505591f155b4455492090a44552521540484bb9f130d6c53e9a13e26054915004b540135815235053f5b929d6d1451b851c6d4b11793e45d410da552b6123cd3551b454a6df14fb6c4aed8150a444b08f0aea6c53edb92eb6d3b4d68913561449b8ae26d53c91530a3e4ae8f55056f53b5b92cd6d5b31bd6c46d5ad1ad1bc695a519cb446559918d6246158317d5dc5b55b15d53c5354c9bd5126e4fa9b55325f5449795025b53a96545a5350a949402513fc93ceda4b3ac92891a4722c91873a432389713a368536d9096a6c17c9a03a2640289813ca5c4e295007a403f6d705db5053295035a6c52f1f14b37c1bedc14aa7c5285c1498704f09713825452315132b58520d513ba6c4de9903625c028960c1a5417c9414795851c1613e36c4aeda14627c4dc9504ca444af5b94556d3f71a544c615109b943a6d50c9b13f25e4f8974cb24a4da9193e36e508db541a6e5049b540a6c4b88f92ba3d4a4de13e3744b0d9129a3c2b55b896c5d195164c44550d914529a6a4ba9a53f2664fc958512550d4938582424f8d9930b653f2d7872352146998ad2654ba8f92923d1c6d803435c176d413aa6810e980a82544f0d113cd6e4ef5883a46e2c51a853c660d91885f45e10f174eaa59126944c7a4d16692409a4511c905352544eadb0c9b64330d30e1a7c4e89305f23c0d0db06fb601c0d404426c32696134a504a08f1383444cc9204cc604dcd8096d6e2c55a853d6630758938c6e4df188c9c5e0291752826a4da998fc25e31e9740b259026955362521409444fa503f0938cda491c2908732414d4971342444cc8f04325c4d09513325410edb134b641909f133a544ca9300a23c4c84a1318284bc9b12947c4af1d130b744c0d512ea7c4bc99129b6e4badb52e36503cd688a3561449992e26516e9780b25a2ac958472524b69152d2442b48f92a26c4a295034a442ba8d12a2540d297128a4c4b0d992bb654acd785db524aad1529a6e4a49b4cc25a4a0958ae2362b48d54d56f5315ad4956751b58d3fb6f4f6db52fb6b49eda945b6750ad99403653fad7cfab5e3a8d6c89b571cad4c6f3524fe9bd3ea6e4f69b53d25f4ec97939a5b322969392574d6959312530ec9492fa3f4b28f927a3d1fd19088a6c32a9805d24447f5f119d740d91704745811115039c504989211da4420b1f12537c40c9f124a704905c12387047d5f1195740e71705f45816f1503645048ad1122248450911219484841211e4784491c038c644169f088a6c0d09803656e4495b51fc6947d18455c5d11116453c5517d14508a6d40099496a5d2b8964c32552b4945164644795f11a5744031b03645c21e9511da440e31991a46514d1791cc5d4109b8fda623a496887a564709189f2450e91f11a4684571811b37c40c9f0342704129b086a4445291117a6c45e9b11a56e0e75b455c6d11d1a453c6516f18519c5946514518b6e460db11726e2ea9b4ba26c2b89a494a653f4988ad2614149790825d3fe954fd2523a292886a464591b114a444531911257c4575d109c6c0e7171153444509111394844c12111344444d710fa3443a4e10c83843e8d10e1384300e10eb444389110b848432d110c24442e5203a46e4491b46545e44717510b46440d110f2462509148fa444365290d14842c1290a8484275a1095644231f10847425b1b039c682eb190364603f29c032a501b6db0fe46c0d6d503456e3f35b488c5d41d16906c5641915505b6d410da905366412d9488b5d410d6903b5640cd54ba354160d3832b4d228d508aa544089103423c4055f100d7030d1f039c782531d0364704011b0ffc640d49f09aa443f2df032360274950fe2440d69b007b5c3f71a8fd4661d51783245d0d49b8fca6d32a968fc2563ee918fb24526491126d6f4975ad2356748358d2046f47b1b91d46b46f1a91ac6745b19912c634291883ac5f3191783145d41e9bd02a6e4069acff2673fa98cfaa623a696ce725a396964892572189583aa530c494489247218918c82451b6970cd3683e6d90e3a7c3449d096a6c02c9a0bd264028980e935c014d40a32543e11f0f7b7c370dc0c427c02c9e094a740289c0e326c342990f71703da1c0f5c54392d60f53542a4950f49583d01600eb641d09905823c3b51d085464388df0d03743ca9b0dda643c89500a23c11c8e041a3402c8c05d2443bc8d0ef24438adb8e536d34ad94cc362228d588535503a998ed2653c4978f0a5d3c0954052523be914cc23d0148e8e4a363ba8d4402343b4da084b541e89f037a443b55b80f56d3a51a4ecc613b09b8eba6d1de9b0e0a5e32c9489aa46212914e1b7c33edd07534c3aa9b0cda6403c9300b23c17c8e059a340288c084364008d806ea54206910dfa6c380970e946a3a31986c45e009174df26e32a98833a56210954e824639e9146aa44210d580935539a958e62551a095069a3e0088f4e5378392da00eb643789e0ca27002a9900823c372980cba540171b0e036437ed500a56e3295b4e3c6d38d19496c5d2c5164c44552bd144e2a6a3889a4e0a6638698451a5d38496841a59100960e0a561449545f25137c9380824233a990dca3c372db0de37c346dd0dda64374950dc24c0288f0db92836c0a0d8a3c35e4a0d5828362d10d71383540e0d7a4435c8f0d4828356910d523c3524a00aa66346994ab256368954d9a453649105023e3608f44fa3c35a4a8d61283500a8d3828014de00eb7434ada00d27c3469a0ce2603475b80b56d2f51b4b1469253194af461345174d0c551469b44726914499459a61340964cfa5133a9b0ca37c338dd00734c336990cd24c02c8f005a3432e9b071244330da8cb36632ad78073520349b8ca26d2a0958c9a5518e8f8c923d25b5b8b2d6a253598c1d620251788a26a26a99833a5e31e97433a4e02492406a420429045836e1d4d8869b5d1b0d6806b56042d544526e11c9a85c26617c988c7a5e1a6974c724531a9106c23d3e55bcf8d6b3d959cf3d633ccdbcf1b6b3b8da8edb673acd98ea3633a6d7ce735e396d7485b5720ed540fb53004d48e426f37a9b8daa6b34c9a8d226733c998cca6332298885a5732095883a5503e8fcc623e0048f4c25782c75c094d64279190aa26422297035a6c3075b8b1d6d313158c445526e9a88f26630e958c32552229386d2422cf19037a443099f0be6743071b08ea7421e9308a2402b15b4a7d65253198be4652bd1780b45a2ad158b14522809b493a650e6934ad24927c914ae24125b5f0be5682cd58092c7c300df0a5a7c2fe5c0bf0702e6580b70602ee9b0b91602da180bba6c2e2580b60602e71b0b936c2e29b0b58602dd1b0b6b6c2d89b0b59602f95b8b2d6d2f71b8bd46d2f2db8bc36c2ec9b8baa6d2e89b0b81622de580b50622d2180b3c6c2989b0b1e7c2cd9d0b2c6c2349d08826c228920902442c2d1005a480de910b01482be120aea442af5b4a756525b1b8b1c6d2c51780a45a2a1158af45227e9b49b26a236998932652209786ca520d89349b24a2b8924ada462509148fa442b49047125c2b15e0abd7025b5b0ab5682535900a5602aa9a0aa2640de910a946c21e9305ca4001e940a626c29914096d7c02d5e094d742a15c0a7d6829d580a6b7c2969f0a52702925c0a4070016900a346c28ad10a2248240910a1948284120a057827f5c096d6c27d5a094d640d95809ec682791909aa640d497091374214d609d26c2729108e2540de91037c602608d005b5c2609709bd6e26d5888545e03d1749aa662449949a25e2669749925c2629385ca4225e8d49636c0d69b09596025418096d7c0e75e094d742515c093d6824d58092c7c2491c09126821292037c6c238db081b5c2455b88a56d23d1b887c692431889046123f1808f45e23b1648dc522351448cb6e21eda48c36222ed8484b4e03ad3434a5c0d0db08aa6c2288f00dd6c043170842580c694035b5421d19034b440ded7034c6021d14088d6e2215888445e00b17487b6a21ad9809b5e01ad3831b4d00adb08435c018d4006a3c214da884b66210d780db5d02697810a3e0188f4c556f30b5b8c156b3035a8bed672d1598b25632b3588a9c6f2a31aca3c6728318c85c5f20f17808c5d2769bc9c26b25c9a891a6722c99889a6322497c8625e0cc9748924f21893885a4b20e9246e2431a890867a4101e9406d36c01cd8082a6409e91081a4c184d60813541989f052a740e69705f2581949504725009c91026a6c0988d026b6c0d69b0252440929108047c1fedf057b701fc9f0242441fa5c07e0701f4930232440888d021a440849107cc54120d607c3541969f0522740d89704725814c9505f2500829107b9581ec160723700cad707a26405c91035a6c0c28d07556e1c95b46d45d1e51545e26a13c99878a561e095477a540d493832a4d0c08d47624c05891007a34188db076b641d6d507534c1929f04ea740569500f24c02c8f05f23818e8d047230160df07427c0549100ea3c0509107247c0c91b049b6c1ccd906427c1349d013a540288f0472381408d05f2301c49705836e1c8db471b5d01cd6870b561c0d546726d1769a84da6615c9943425e0c89742fa4501c8f45da3a1be8d857a3513e8d031b5c018d606ea6c04a9106da541309904ca440bc8d06d56e1b35880645e1b11745ca6a12e9986ba5e1ac9746aa5c0ce93831a4d0ba8d42e2440c6d7869b5d1a497868a5d1a09702da450248f80623d19cdc05836c01cd8062a781129c05c2640b29101624417d5b844d6d1991a465c611571746545914f154364511929a46426114697463a591449540a25112a99060a440168f06012817e0a062b7c158dd02bb54014d306226c1869506124c17c8f04e25401e8d05d25c01e98005a48178db85db62014d685cb561709985626516e9785b25d16a9145a2441668f85923d01295025a44160df057b7015cd804527c1589a04a2600ac91003a3c154db035a6c01e98054960150180233440de91048a4801f1b04e26c1331804c4501595b84756d1571b439c6914f1945346114b1645245113c9b851a6d02c9a4512651429885026113e9804f25e13a9644da5213494403a4a12e9184aa6c1228f014a4412299022a4411e9102a2440a691044b7c128dd0293541269b0492541209304723c11a4a04602810c9104325c1048f03f9280f60a0412440fc4a03d0280fe9103f23c0f20a03da440f48f03c9281149b844a6d11097843a5d10a914422441068f840a3d1008f03e92a0f84a03c02a0ee0a0023680c6d9006b5404c91002a3c0e4db035a6c0e0d1037a440dc520368480d6d5034a440e91b839c6a0e3198364620d49b83426200a9680da590ce95833a4602691432b6e0c8d8831b56042d5428a450368f80223d0c295025a340bc9702e25c0b093025a600529702aa4c08a8f02a1280a60a03036e0bed8828b5d006d682eb560b6d542d34a0b29b82ba6a0ac9982926204c97828a5d0408f801a3d09adb02626c0969802516009218023b4808cd1022a48088910219480841201f46c07b1801e26c0769801d1600721801bb5c06c8e01a9380680e0192440625201804805a930162440529701425404895027c5f09d16c2445708314c2035f07ed6c1c357066d4c17b4f05c97c15a5b05495c13a5304c93c1024b04a91c11a3b0389700246c01919010b640369b0102540168d004a6c03895005a5803291007a3c0304a00b82803cda80eb6600ad780db5d024d540d26e02c9a80aa6602898809a560249540426401295007a3400c97005a340129b00425c00c9100836e01cd8806b56018d540526a00e99802a5e00897401a452095bc80d6b1f759c7ad631e6dbc7736e1d2dac73b671cad8c6f3620ead7c3135d03ed6c0135a1b8d5c6a35619ed5466a6f18c9b85ea6b1629a856a6712c99845a630ec9883aa5f0cc9783125d0a09141124403e8fc08a3e0048f6a7c5fa5116e404576bf14d9d25f5b496d4e25749c94cfa24f31692c8324700290c0003f 18 6 11 11 7
def case30States := dagTraceF case30Mask case30Stock 9 case30Forest
def case30Check := dagCheckNodeF case30Mask case30Goal case30Bounds 1372 case30States case30Links
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Roots : dagCheckRootsF case30Mask case30Goal case30Bounds
    (dagRefF 1372 case30States case30Links 0) case30Stock 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block0 : treeBlockF 0 24 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block24 : treeBlockF 24 48 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block48 : treeBlockF 48 72 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block72 : treeBlockF 72 96 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block96 : treeBlockF 96 120 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block120 : treeBlockF 120 144 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block144 : treeBlockF 144 168 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block168 : treeBlockF 168 192 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block192 : treeBlockF 192 216 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block216 : treeBlockF 216 240 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block240 : treeBlockF 240 264 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block264 : treeBlockF 264 288 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block288 : treeBlockF 288 312 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block312 : treeBlockF 312 336 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block336 : treeBlockF 336 360 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block360 : treeBlockF 360 384 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block384 : treeBlockF 384 408 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block408 : treeBlockF 408 432 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block432 : treeBlockF 432 456 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block456 : treeBlockF 456 480 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block480 : treeBlockF 480 504 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block504 : treeBlockF 504 528 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block528 : treeBlockF 528 552 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block552 : treeBlockF 552 576 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block576 : treeBlockF 576 600 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block600 : treeBlockF 600 624 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block624 : treeBlockF 624 648 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block648 : treeBlockF 648 672 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block672 : treeBlockF 672 696 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block696 : treeBlockF 696 720 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block720 : treeBlockF 720 744 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block744 : treeBlockF 744 768 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block768 : treeBlockF 768 792 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block792 : treeBlockF 792 816 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block816 : treeBlockF 816 840 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block840 : treeBlockF 840 864 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block864 : treeBlockF 864 888 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block888 : treeBlockF 888 912 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block912 : treeBlockF 912 936 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block936 : treeBlockF 936 960 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block960 : treeBlockF 960 984 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block984 : treeBlockF 984 1008 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1008 : treeBlockF 1008 1032 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1032 : treeBlockF 1032 1056 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1056 : treeBlockF 1056 1080 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1080 : treeBlockF 1080 1104 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1104 : treeBlockF 1104 1128 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1128 : treeBlockF 1128 1152 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1152 : treeBlockF 1152 1176 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1176 : treeBlockF 1176 1200 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1200 : treeBlockF 1200 1224 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1224 : treeBlockF 1224 1248 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1248 : treeBlockF 1248 1272 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1272 : treeBlockF 1272 1296 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1296 : treeBlockF 1296 1320 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1320 : treeBlockF 1320 1344 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1344 : treeBlockF 1344 1368 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Block1368 : treeBlockF 1368 1372 case30Check = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Nodes : ∀ i, 0 ≤ i → i < 1372 → case30Check i = true := by
  intro i hi0 hi1
  by_cases before24 : i < 24
  · exact treeBlockF_at case30Block0 (by omega) before24
  simp only [not_lt] at before24
  by_cases before48 : i < 48
  · exact treeBlockF_at case30Block24 (by omega) before48
  simp only [not_lt] at before48
  by_cases before72 : i < 72
  · exact treeBlockF_at case30Block48 (by omega) before72
  simp only [not_lt] at before72
  by_cases before96 : i < 96
  · exact treeBlockF_at case30Block72 (by omega) before96
  simp only [not_lt] at before96
  by_cases before120 : i < 120
  · exact treeBlockF_at case30Block96 (by omega) before120
  simp only [not_lt] at before120
  by_cases before144 : i < 144
  · exact treeBlockF_at case30Block120 (by omega) before144
  simp only [not_lt] at before144
  by_cases before168 : i < 168
  · exact treeBlockF_at case30Block144 (by omega) before168
  simp only [not_lt] at before168
  by_cases before192 : i < 192
  · exact treeBlockF_at case30Block168 (by omega) before192
  simp only [not_lt] at before192
  by_cases before216 : i < 216
  · exact treeBlockF_at case30Block192 (by omega) before216
  simp only [not_lt] at before216
  by_cases before240 : i < 240
  · exact treeBlockF_at case30Block216 (by omega) before240
  simp only [not_lt] at before240
  by_cases before264 : i < 264
  · exact treeBlockF_at case30Block240 (by omega) before264
  simp only [not_lt] at before264
  by_cases before288 : i < 288
  · exact treeBlockF_at case30Block264 (by omega) before288
  simp only [not_lt] at before288
  by_cases before312 : i < 312
  · exact treeBlockF_at case30Block288 (by omega) before312
  simp only [not_lt] at before312
  by_cases before336 : i < 336
  · exact treeBlockF_at case30Block312 (by omega) before336
  simp only [not_lt] at before336
  by_cases before360 : i < 360
  · exact treeBlockF_at case30Block336 (by omega) before360
  simp only [not_lt] at before360
  by_cases before384 : i < 384
  · exact treeBlockF_at case30Block360 (by omega) before384
  simp only [not_lt] at before384
  by_cases before408 : i < 408
  · exact treeBlockF_at case30Block384 (by omega) before408
  simp only [not_lt] at before408
  by_cases before432 : i < 432
  · exact treeBlockF_at case30Block408 (by omega) before432
  simp only [not_lt] at before432
  by_cases before456 : i < 456
  · exact treeBlockF_at case30Block432 (by omega) before456
  simp only [not_lt] at before456
  by_cases before480 : i < 480
  · exact treeBlockF_at case30Block456 (by omega) before480
  simp only [not_lt] at before480
  by_cases before504 : i < 504
  · exact treeBlockF_at case30Block480 (by omega) before504
  simp only [not_lt] at before504
  by_cases before528 : i < 528
  · exact treeBlockF_at case30Block504 (by omega) before528
  simp only [not_lt] at before528
  by_cases before552 : i < 552
  · exact treeBlockF_at case30Block528 (by omega) before552
  simp only [not_lt] at before552
  by_cases before576 : i < 576
  · exact treeBlockF_at case30Block552 (by omega) before576
  simp only [not_lt] at before576
  by_cases before600 : i < 600
  · exact treeBlockF_at case30Block576 (by omega) before600
  simp only [not_lt] at before600
  by_cases before624 : i < 624
  · exact treeBlockF_at case30Block600 (by omega) before624
  simp only [not_lt] at before624
  by_cases before648 : i < 648
  · exact treeBlockF_at case30Block624 (by omega) before648
  simp only [not_lt] at before648
  by_cases before672 : i < 672
  · exact treeBlockF_at case30Block648 (by omega) before672
  simp only [not_lt] at before672
  by_cases before696 : i < 696
  · exact treeBlockF_at case30Block672 (by omega) before696
  simp only [not_lt] at before696
  by_cases before720 : i < 720
  · exact treeBlockF_at case30Block696 (by omega) before720
  simp only [not_lt] at before720
  by_cases before744 : i < 744
  · exact treeBlockF_at case30Block720 (by omega) before744
  simp only [not_lt] at before744
  by_cases before768 : i < 768
  · exact treeBlockF_at case30Block744 (by omega) before768
  simp only [not_lt] at before768
  by_cases before792 : i < 792
  · exact treeBlockF_at case30Block768 (by omega) before792
  simp only [not_lt] at before792
  by_cases before816 : i < 816
  · exact treeBlockF_at case30Block792 (by omega) before816
  simp only [not_lt] at before816
  by_cases before840 : i < 840
  · exact treeBlockF_at case30Block816 (by omega) before840
  simp only [not_lt] at before840
  by_cases before864 : i < 864
  · exact treeBlockF_at case30Block840 (by omega) before864
  simp only [not_lt] at before864
  by_cases before888 : i < 888
  · exact treeBlockF_at case30Block864 (by omega) before888
  simp only [not_lt] at before888
  by_cases before912 : i < 912
  · exact treeBlockF_at case30Block888 (by omega) before912
  simp only [not_lt] at before912
  by_cases before936 : i < 936
  · exact treeBlockF_at case30Block912 (by omega) before936
  simp only [not_lt] at before936
  by_cases before960 : i < 960
  · exact treeBlockF_at case30Block936 (by omega) before960
  simp only [not_lt] at before960
  by_cases before984 : i < 984
  · exact treeBlockF_at case30Block960 (by omega) before984
  simp only [not_lt] at before984
  by_cases before1008 : i < 1008
  · exact treeBlockF_at case30Block984 (by omega) before1008
  simp only [not_lt] at before1008
  by_cases before1032 : i < 1032
  · exact treeBlockF_at case30Block1008 (by omega) before1032
  simp only [not_lt] at before1032
  by_cases before1056 : i < 1056
  · exact treeBlockF_at case30Block1032 (by omega) before1056
  simp only [not_lt] at before1056
  by_cases before1080 : i < 1080
  · exact treeBlockF_at case30Block1056 (by omega) before1080
  simp only [not_lt] at before1080
  by_cases before1104 : i < 1104
  · exact treeBlockF_at case30Block1080 (by omega) before1104
  simp only [not_lt] at before1104
  by_cases before1128 : i < 1128
  · exact treeBlockF_at case30Block1104 (by omega) before1128
  simp only [not_lt] at before1128
  by_cases before1152 : i < 1152
  · exact treeBlockF_at case30Block1128 (by omega) before1152
  simp only [not_lt] at before1152
  by_cases before1176 : i < 1176
  · exact treeBlockF_at case30Block1152 (by omega) before1176
  simp only [not_lt] at before1176
  by_cases before1200 : i < 1200
  · exact treeBlockF_at case30Block1176 (by omega) before1200
  simp only [not_lt] at before1200
  by_cases before1224 : i < 1224
  · exact treeBlockF_at case30Block1200 (by omega) before1224
  simp only [not_lt] at before1224
  by_cases before1248 : i < 1248
  · exact treeBlockF_at case30Block1224 (by omega) before1248
  simp only [not_lt] at before1248
  by_cases before1272 : i < 1272
  · exact treeBlockF_at case30Block1248 (by omega) before1272
  simp only [not_lt] at before1272
  by_cases before1296 : i < 1296
  · exact treeBlockF_at case30Block1272 (by omega) before1296
  simp only [not_lt] at before1296
  by_cases before1320 : i < 1320
  · exact treeBlockF_at case30Block1296 (by omega) before1320
  simp only [not_lt] at before1320
  by_cases before1344 : i < 1344
  · exact treeBlockF_at case30Block1320 (by omega) before1344
  simp only [not_lt] at before1344
  by_cases before1368 : i < 1368
  · exact treeBlockF_at case30Block1344 (by omega) before1368
  simp only [not_lt] at before1368
  exact treeBlockF_at case30Block1368 (by omega) hi1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case30Lower : LowerBin case30Mask case30Stock case30Goal 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) case30Known case30Sub case30Goals case30Roots case30Nodes

def target : Nat := 3941264008 * 2 ^ 32 + 3934824584

theorem fullLower : LowerBin fullMask rootStock (canon fullMask target) 10 := by
  intro vs builds hit
  have included : ∀ w ∈ rootStock, w ∈ case30Stock := by
    intro w mem
    simp only [rootStock, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact case30Lower vs (builds_weaken included builds)
    (avail_weaken (fun w wm => by
      rcases List.mem_append.mp wm with old | fresh
      · exact List.mem_append_left _ old
      · exact List.mem_append_right _ (included w fresh)) hit)

def witnessGates : List Gate :=
  [⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 11]⟩,
    ⟨.and, [0, 13]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [14, 15]⟩]

theorem witness_mono : Monotone2 ⟨witnessGates, 16⟩ := by
  simp [Monotone2, witnessGates]

set_option maxRecDepth 16000 in
theorem witness_eval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witnessGates, 16⟩ (List.ofFn x) =
    Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

theorem positive : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  table2_from_lowerBin target 11 fullLower witnessGates 16 rfl witness_mono witness_eval

end PEqualNP.Outside.L_meta_87909_aux

theorem PEqualNP.Outside.L_meta_87909 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3934824584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3934824584) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87909_aux.positive
