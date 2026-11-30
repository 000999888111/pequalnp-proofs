import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86889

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

def m_1 : Nat := 0xaa000000aa0000
def s_1 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_1 : Nat := 0x20000002a0000
def ep_1 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa000000aa0000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcc000000cc0000
def s_2 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_2 : Nat := 0x40000004c0000
def ep_2 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
theorem epk_2 : ep_2 = edgePack 0xcc000000cc0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc000000cc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0000000f0
def s_3 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_3 : Nat := 0x1000000070
def ep_3 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_3 : ep_3 = edgePack 0xf0000000f0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf0000000f00000
def s_4 : List Nat := [0x50000000500000, 0x30000000300000, 0xf00000]
def g_4 : Nat := 0x10000000700000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400000
theorem epk_4 : ep_4 = edgePack 0xf0000000f00000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0000000f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xa0a0a0a00000000
def s_5 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_5 : Nat := 0x2020a00000000
def ep_5 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xa0a0a0a00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xc0c0c0c00000000
def s_6 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_6 : Nat := 0x4040c00000000
def ep_6 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_6 : ep_6 = edgePack 0xc0c0c0c00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf000f0000000000
def s_7 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_7 : Nat := 0x100070000000000
def ep_7 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_7 : ep_7 = edgePack 0xf000f0000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f0
def s_8 : List Nat := [0x5050, 0x3030, 0xf0]
def g_8 : Nat := 0x1070
def ep_8 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_8 : ep_8 = edgePack 0xf0f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xf0f00000
def s_9 : List Nat := [0x50500000, 0x30300000, 0xf00000]
def g_9 : Nat := 0x10700000
def ep_9 : Nat := 0x600000000000000000000000000000102000000000000010400000
theorem epk_9 : ep_9 = edgePack 0xf0f00000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xf0f000000000000
def s_10 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_10 : Nat := 0x107000000000000
def ep_10 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_10 : ep_10 = edgePack 0xf0f000000000000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0xff0000000000
def s_11 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_11 : Nat := 0x170000000000
def ep_11 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_11 : ep_11 = edgePack 0xff0000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xff000000000000
def s_12 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_12 : Nat := 0x17000000000000
def ep_12 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_12 : ep_12 = edgePack 0xff000000000000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0x8888888888888888
def s_13 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_13 : Nat := 0x800080808
def ep_13 : Nat := 0x8080000000008000008000000000800080000000000080008080800000000000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x8888888888888888 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xa0a0a0a0a0a0a0a
def s_14 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_14 : Nat := 0x2020a000a0a0a
def ep_14 : Nat := 0x808000000020800000a0000020008000a0000000000000000000000020200000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0xa0a0a0a0a0a0a0a g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xc0c0c0c0c0c0c0c
def s_15 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_15 : Nat := 0x4040c000c0c0c
def ep_15 : Nat := 0x808000000040800000c0000040008000c0000000000000000000000000000000000000004040000000000
theorem epk_15 : ep_15 = edgePack 0xc0c0c0c0c0c0c0c g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaa00aa00aa00aa
def s_16 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_16 : Nat := 0x2000a002a002a
def ep_16 : Nat := 0x280020000000080000000000000000000000000002000a0008000800020000002000200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaa00aa00aa00aa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xcc00cc00cc00cc
def s_17 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_17 : Nat := 0x4000c004c004c
def ep_17 : Nat := 0x480040000000080000000000000000000000000004000c0008000800000000000000000004000000400040
theorem epk_17 : ep_17 = edgePack 0xcc00cc00cc00cc g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf000f000f000f00
def s_18 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_18 : Nat := 0x100070001000f00
def ep_18 : Nat := 0x8000000060000000e000000000000000000000000000000000001000200010000000100040001000000
theorem epk_18 : ep_18 = edgePack 0xf000f000f000f00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xaaaa0000aaaa
def s_19 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_19 : Nat := 0x20a00000a2a
def ep_19 : Nat := 0x820000000000000000000000008000000200000020a00000a0800000200000000200000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaa0000aaaa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_19_2 (Nat.sub p 64)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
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

def m_20 : Nat := 0xaaaa0000aaaa0000
def s_20 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_20 : Nat := 0x20000002a0000
def ep_20 : Nat := 0x280000000000000000000000020000002a0000000200000008000000020000002000000000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaa0000aaaa0000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccc0000cccc
def s_21 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_21 : Nat := 0x40c00000c4c
def ep_21 : Nat := 0x840000000000000000000000008000000400000040c00000c0800000000000000000000040000000040
theorem epk_21 : ep_21 = edgePack 0xcccc0000cccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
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

def m_22 : Nat := 0xcccc0000cccc0000
def s_22 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_22 : Nat := 0x40000004c0000
def ep_22 : Nat := 0x480000000000000000000000040000004c0000000400000008000000000000000000000004000000400000
theorem epk_22 : ep_22 = edgePack 0xcccc0000cccc0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f00000f0f0
def s_23 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_23 : Nat := 0x101000001070
def ep_23 : Nat := 0x6000000000000000000000000000000060000000000000000000001010000010200000101000001040
theorem epk_23 : ep_23 = edgePack 0xf0f00000f0f0 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f00000f0f0000
def s_24 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_24 : Nat := 0x1070000010f0000
def ep_24 : Nat := 0x80000000000000000000000060000000e0000000000000000000001020000010000000104000001000000
theorem epk_24 : ep_24 = edgePack 0xf0f00000f0f0000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff000000ff
def s_25 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_25 : Nat := 0x1f0000007f
def ep_25 : Nat := 0x60000000000000000000000000000000000000000e0000000800000010000000200000001000000040
theorem epk_25 : ep_25 = edgePack 0xff000000ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_25 : ∀ b ∈ bds_25, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff000000ff00
def s_26 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_26 : Nat := 0x170000001f00
def ep_26 : Nat := 0x800000000000000000000000000000000000000060000000e0000001200000010000000140000001000
theorem epk_26 : ep_26 = edgePack 0xff000000ff00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_26 : ∀ b ∈ bds_26, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff000000ff0000
def s_27 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_27 : Nat := 0x170000007f0000
def ep_27 : Nat := 0x68000000000000000000000000000000000000000600000008000000120000002000000014000000400000
theorem epk_27 : ep_27 = edgePack 0xff000000ff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_12, s_12, 4, g_12)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_4
  · exact lb_12
theorem sub_27 : ∀ b ∈ bds_27, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_27_1 (Nat.sub p 32)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 43 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 43 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 43 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := nj_27_1
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaa00000000
def s_28 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_28 : Nat := 0x2020a00000000
def ep_28 : Nat := 0x2080000000000020008000000000002020a0000000000020200000000000000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaa00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcccccccc00000000
def s_29 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_29 : Nat := 0x4040c00000000
def ep_29 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_29 : ep_29 = edgePack 0xcccccccc00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f00000000
def s_30 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_30 : Nat := 0x107070f00000000
def ep_30 : Nat := 0x608000000000006000800000000000000000000000001020200000000000104040000000000
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f00000000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_10, s_10, 4, g_10)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_7
  · exact lb_10
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 43 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 43 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 43 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 43 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 43 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 43 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := nj_30_1
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff
def s_31 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_31 : Nat := 0x1f7f
def ep_31 : Nat := 0x600000000000000e0800000000000010200000000000001040
theorem epk_31 : ep_31 = edgePack 0xffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_31 : ∀ b ∈ bds_31, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000
def s_32 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_32 : Nat := 0x117f0000
def ep_32 : Nat := 0x6e0000000000000008000000000000112000000000000011400000
theorem epk_32 : ep_32 = edgePack 0xffff0000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 4 f_32) (cur_32 0) s_32 4 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 4 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff00000000
def s_33 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_33 : Nat := 0x171f00000000
def ep_33 : Nat := 0x8000000000000060e0000000000001210000000000000141000000000
theorem epk_33 : ep_33 = edgePack 0xffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_33 : ∀ b ∈ bds_33, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xaaaaaaaaaaaaaaaa
def s_34 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_34 : Nat := 0x2020a002a0a2a
def ep_34 : Nat := 0x2808200000020800000a0000020008002a00200002020a00080a0800020200002000200000000000000000
theorem epk_34 : ep_34 = edgePack 0xaaaaaaaaaaaaaaaa g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0), (m_28, s_28, 5, g_28), (m_20, s_20, 5, g_20), (m_5, s_5, 4, g_5), (m_1, s_1, 4, g_1)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_14
  · exact lb_16
  · exact lb_13
  · exact lb_0
  · exact lb_28
  · exact lb_20
  · exact lb_5
  · exact lb_1
theorem sub_34 : ∀ b ∈ bds_34, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac335706ac0d580a225440288050c198a51181abe33c66780cd098a431016200c401860ac915900b201428a8404e889b092c299322a2023c40310001 0x5c5e01717407b5901ed4407b4d01ed142124908090407a3e01e8c80695901a5440793e01e4c81f05e0161740384e016124038420161040384005c0b80582d0160740581501a4a00582801717805c5d01ed6407b5101ed3407b450649641d2510709241b24101a5640695101e4f80793200e174038550161240584100e53003a5e0649681825600e94807a4e01e90805a3d01e5380794201a4a4069210161681705601e138058420160c40881e01604807b4f01ed2c07b4701ed0c08a4b02290c07a3b01e8cc0694f01a52c0694701a50c0693f01e4f80693b01a4dc0693301a4c80692f01a48c0584f01612c0584701610c0583f0160ec058370160cc0582f01608c0581f01606c07c5f01f16c07c5701f14c2435b088d4c07b4e01ed2c07b4301ed0808a5b02294c07a4e01e92c07a4301e90808a3301657c0595b016568059570785580595301653c0794e01652c0594701650c059420164fc0593d0164d40592f0224b8059230164880585f00e1780585b016168058570681580585300e1480584f01e1380584b01611c058430161080583f0580f80583d0160bc0682e0160b41502c016094058230160880396c0385900a14c0125200494401a5000385c0341500396c0305900394c01a5201214400e50005848044110038380340d006c5e01b1740a35903cd440e349030d0408a5902294408a4d0229140693201a4a80385101c134050450220b80882200ed780a35a024d5803b5201ad3806b4d0228e408a3101a508069400164c80692a01e134078450220b80782201604406a5800e5b00716401a5600694000e14006a6000e5800395c0145500585001f17c1345b01f15c10453022d7c08b5b022d5c08b53022d3c07b4b01ed1c08b4301a90806a3a01a57c0395e01a56c0695a01a55c0b15601a54c0395201a53c0814e01a52c0694701a50c0694201a4fc0893e01a4ec0693701a4cc069320164b40605f01616c0405701614c0784f01612c0784701610c0883f0220f80583b0220dc058330220c80582101717805c5d01ed6407b5101ed3407b4502296408a5102292408a4101a4c80385d016124058410220b80582201f17c07c5b01f15c07c53022d7c08b5b022d5c08b5301ed3c07b4b01ed1c07b4301a9080595f01656c0595701654c0594f01652c0594701650c0593f0224f80593b0164dc059330164c80592d01617c0385e01616c0585a01615c0205601614c0385201613c0784e01612c0584701610c058420160fc0883e0160ec058370160cc058320160b64f34f938d2e443478c4d0e2d24f85c92e1224783890e0923f8188ee002377c08cdeb14b7a450de213e7804eddb1337344c9b312b65048d8a04f5e412d170473c810cdf03f35c0ecc00372440cc4202f0f80ac2602705008c0301f00404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf7dee4ec1ec0e44d67d60d60d41d21b30b20b20b018d28c080680080080074672172064731a3001ca1c006b041021001 0xf8be1f16c3e2b87c530f6842296c452987a4e0f4961e90c3d210595f0b2b61655c2ca98594f0b2961651c2ca18593d0b25e1648c1c2f4105c800acfc1503c270682e0b03ce0da01db004b48646800e081b92c03a5007460ec4c1b1b403b60666a0f0d201da00584874088dc1101c1c384596c8a2d4939912108959112a2bc53844a1069290d242b4175482a9902d07052b00941c10869500f8bccd1481d2f3225a624ac0e9483ca7079490f2842250444a0069290d2421e1343c22858310f05a1e0943da72f25a074a41e9083c16858115a6d00ed8161ac03b50564b0160801c1419368076c0a4d601da8282600b0a05c0f03e2fbd45b0f8aee514da1ad03b52606842256c44a9ae14e0f2962250c44a106931540be1616d382b858530f09e1612c3c23858432c07a16084440f85813422c8164e1289a0386c380c8640f01c1c038340b060220b0451c201640b2708c4d01c361b06407078160e0e81a03830110580e0a01c1003b48 12 4095 5 31 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5037c6de07390cd07340cb0b0c8c00f000c002fc1be06f80bd06f01bb06e42a25e841a0064108d0e3408d021488501d113ddca151450014 0x5f35803a6c5e2641925803a50170540592c07c5907c5103a5e03a5205a3e05a3d0794e0794217056058550784e058425c026058250681e058125935459240038505a3601926803a6003a5c5825405858058500583005b540395c4e04003924039280395c0384c0394c4e3500394c05c5e05c5d4b3595635107b4d07b455525e5425253249522410395e039520394e5114d0394c50145039420592e0592d06859068514f03e4d0320395c0592c4b35a07b5605b4e05b4d07a3a07a360395e039524a14d079450592e0592d0784e0784206839068310495c0394c039404724e462420494e039420592e0592d0783e0783203a5e03a5205a3e05a3d0794e079420585d0585a4805605855450540784e0584d44026058250681e0581207c5f9045b07c578c4538b35b8a35307b4b893438825f03a5e8525b8025a7f257772567325303a527224f6e24e07a4b07a476c2436724205a3f05a3e05a3d0895b089536414e0794b0894360142089330892b0692908923069215d05f0585b5b05a570574c056058530784f4904e0584b0784705843430420583905833058310881f0881e058130881203b4f03b4b03b4703b4304a320394b039430493e0493b04933049320384f0384b03847038430483f0483b04837048330581f0581307b5907b5107b4d07b4907b4507b41069590695108949089410793e079320385d0585903855058510584d05849058450584107b4f07b4b07b4707b430894b089430793e0793b07933079320584f0584b05847058430583f0583b05837058330581f05813 14 16383 6 63 11 2047 20 1048575
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01de1de0de0dc1dc0dc0b92b80b61b41a869e59e09e09e07b27a070570070070070051050050032f320301300018000 0x5923c07071ec0d3f22f1945de26b3f4d47e1a4fa3410b4b216947c924f82410d2b21a547289f61132070b20e146f026d8045ec4b80e9701db675364be498648f04494740240f4b1a49402d1e4a05c0b0800ed7b89ad70356076a41ed3b49a687a49de482168e42d188794e0f2841a4e434988784d0f08a160a42c10e935c0f6a816d303d266d024074bdac96b512b03a520f49da49343d1f07a3d0f29c1e5083494869210b072160c74013078250f69c0e57b30ad65156072a41e5383ca10592e0b25a1e16a782b0784e0f084160a42c10e324c0f69222d041d2f6225ac24ac0e9483d2707a420b47c168f4449e889351125a1a4a44492869210f0b5341583c27078420b072160c4340f06812 12 4095 5 31 11 2047 19 524287
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0af80b916e40b806e00b802d82b60261e980260088413f9462518045050c23a24c4927288071b146811a00545140448212004410530005 0xa03409f1409e3549d1284603c0382c058209b014058189801407b4b07b43a724fa524ba12479c24307a3f07a339a14b991430793e07933079329712b961230484f0484e0584705843058420583f058330582f4502e0582b0582705823058220581f0581307b4e07b4203a5e9425a9325603a5207a4e07a4205a3e05a3d0794e079420692906921058390583104c5b04c5304b5fbd35bb935704b5307b4f07b43b625b04a5307a4e07a4307a42b323bb12330495f0495e0595b0595704953049520594f0594d059450593f4313e0593b0593705933059320592f059230485f0385e0585dae05c0585b0585a05857a8056058559505404853038520584f0784e0584d0583f9203e0583b0583705833058320582f0682e058230582203a6c7c2647124c04a4804a446b240078684b04c05840038380395c7b15403a6c7a26403a4c8f2488e24403a4007868058488d04403b6c7936403a3c05a3803a341923053064058288602403b6c783641923c03a3805a3403a30089285206405828740246f35c05b4c05a3807a3008950058286d0248726803a60182545106405858762548736c7e3645a24c03a3c860246314059354820348213c182567e2558424e6b2421d23e8323d6614e621420692906921810262c02503a6c7e258752500586850054 14 16383 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ef27781b81da0e61f283940ba45c06e01547aa04f1a7813c06ad320d804c005822a085401c30e006042821010800010000000 0x3a5c0496c05938bf1340386cac0649403c05838be03405830a204403c50bc460bb16c05960ba06c058600385caa0549b05405928b81240386ca90640682c05828b7024058209805405928b5124b006c970640683c05828b4024af06c960640682c05828b20240582003b4b03b4303a4f03a4b03a4703a4304a3f04a330394b039430493e0493304932b012baf1230384f0384b038470483f048330582f0582b05827058230581f05813ab35405a540692805828a602405c50ab240a205c05850058189b01405c5e04c5d04b5904b5104b4904b4194259ad25104a4dac249aa24504a410695906951a9149049410493e049320385e0385d03855048520384e0484d0484c05849058450384204841048404802e0582205848048444702ca6024a02409f240a43509e240a3150a205c 13 8191 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb0748ba03d00e32eabafaf47b9193ed1d50c3461030817c497434b9a00d006803401794bc05a22b11580ac0560281902007e001 0x683cde0240682c05928dc1240683c0682cdb02404b5e04b5203a5e04a5a04a5603a5206929069210485a048560583905831058290582104a4f04a4b04a4704a430494f0494b04947049430692f0692b06927069230484f0484b04847048430582f0582b05827058230581f0581b0581304b5f04b5b04b5704b5304a5b04a53dd23bda2330495f0495b0495a0495704956049530594d0593f0593b05937059330592f059230385e04856d903e0682ed802c0581e04a3f04a3b04a3704a330493b04933cd12bc81230483f0483b04837048330782f0582b07827058230781f0581303a3f03a3b03a3703a330393b03933cc12bc71230383f0383b0383a0383703836038330782f0582b07827058230781f058130494b049430484f0484b04847048430781f0581304b5e04b5a04b5604b5203a5e04a5a04a5603a52cb139c613106929069210485a048560783d0583907835058310782d0782505818d101404a4f04a4b04a4704a430494b04943d212bd01230484f0484b0484a0484704846048430782f0582b07827058230781f0581304a4f04a4b04a4704a430494f0494b04947049430692f0692b06927069230484f0484b04847048430782f0582b07827058230681f0681705813cd568cc560cb35006a50ca15c05818c401405818c3014c4450c324006840c8568c7560c635006a50c515c0695005818c201404c5ad645803c52d545004a5f04a5b04a5704a53d424cd3241cf2400495b0495306941ce140c912bc11230485f0485b0485a0485704856048530784d058310782f0582b07827058230781f05813a6054 13 8191 5 31 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa01f207dc17b80f10d98973006600cc01980308554996980d0059c0a9155102a201440240948009001102220044007c18f801f00390a7200d420035 0x1fc680ff15c7e8aa00ed380769afb1397a8988120b80904404b4f025a5812d240968e04b43025a0c4093e1c4970a247829218128fc0947604a3702519c0c52e042860493e0249d8124cc092650012b7e09180e13df409c0384d01c1f80e0ec0706e0383301c17bd00b8070560382701c1180e0880703e03813025a4812d05f049cf72427b0a73d45080725c0392d0241f0120c8098b203c5101daf00ed48074bc03a52025270129080747c03a3d024a70125080d2520692101c2e80e168070ac058557a02a012138090840583902c188160a40b04203c5f01e2d813164078ae03c5301e2880ed7c076b603b5701da9812d3c0969604b47025a180e96c074a604a4e0252581290c094851523b8891980e57c072ba0395b01cad00e55c072ac059557c8aa01253c0929c0494b024a381250c092840593f02c9d8164dc0b2660592f02c9180e17c070bc0385d01c27812138070960384701c2180e1080707ef303e01c1d80e0dc070660383201c1781a0b8070460382201c0f8160780703a0485003494012d580f6aa04b4e789a6bb8964094a2f02393591881253809284069390349880e1780b0b203852024288121400906c048352581701e0880b050ee46801e303b49300f49007a44359200121b00b050ec02403db63a8d81d20d805860738a601a5200f2880694002c0c3980500d480e414c03ca2016061c6028e114c034a401e5100d28004c5b02629812d7c076bc07b5b779ad01ed5c0f6ac04b5301da9016d3c0b69c05b4d0252fbac96dd04ae04a5303d2781e90c0f47e07a3b03d1c81e8dc0f46667231728ad81254c0f29c0794303ca101e4ec0d2720793303498b884adc02460485f0242f01616c0f0ae04853024290161240b0860584103c179240b80b0560782702c1181e0880f03e05813 15 32767 7 127 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07a09e803981e407802d21d2c448050043e04f013c00a89240c90022048011e04780141450014004021000185060010104001000008000 0x708122360035344845b2402c80395c8f8aa4001400b0311e0147f8283f8102346a0fd0408e1b001a982362d8069688c8b201a581f80a005c5f02e2f017174096bf7835b779ac812d5eee6a77535101da781ed340969604b4703da280ed0ee84bf7225b4012cdbc95ed24a76425101d27d8492eb64935824701d21d549069e47e04a3b0251bd148ce882b606959a18a981a54682296039439e89f0124ee6c267231328e895c6048c070be0385e01c2e80e13c0709c0584b02c2480e10c07084058417c82001e0fc090760483a0241b8120d80b0665702f260170160ac4e04e058230f01101007c0b02701054800b201a0f007051160247e8aa3f4550074d9142647e0b20164a2262480682c01c1444809007040038487b0223e00b21e0490924084120012d721a6a107240860a842c1721268108140839aa4184a1ee078f502c01c104100500703101014 14 16383 7 127 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c12be1be0be0bc1b63b0398c9239207117006846616226206206205665605605415214a448140405e040021020001 0x160600b8bc04c5d025ac812d440947c661599f8a8cf8524092820385e01c2e80e1380b09203842024208121009e03c07812024284e89400b8a00694002c2801a540070a0038409e23001a9a00d4c13b16c034b44e45900d2c00395c9c0aa0121400b0313701402e2e00e1700908007b4598124812906684732c231024a6c9c5140709c0584901c2101210409080048362701701e0880f03525016971a04b09000d2513212402c144c11400b0512e350025a04b4972584a00484003c184a49400b08005c50939a001a5000b0a003940929a800e540072800685002e2f013174096bc04b599a9a9012d46666a06225998928cbc9240948204a3995918ca85740d2b328155034a88125364c28a0385e01c2e80e1380b09203842024208121009a05c0782203c0d4900580d29005850 12 4095 5 31 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0ea1bd7bc0ba1ac7aa1a817797417407217207015ca5635034e14c14444403e33e03831ce1441020c2025020001 0xb258ee459b0228d7cd7abc6a405a5e02d2900e8f80747a06959034a8cf853a5e2840385e01c2e8121280908c5303e108195740a80b05205828ae013016084076b01956c02eb05591b2b44a15906c02c3000e10007090058280262c8131440969c04b42ab92f00e976ac47c03a3d034ac81a5440929c0494201c9500e498070bc0385d02425012118a407c2003201c170160a4070440382101c1001a5200b0a003a40aa1b654cd90076b952354a8930012940090a005838a801a01e080096a00485003c185249525c281470249689801a5400b4a92c1400349400e0900b8a14924002c2851c940072a003940a7230534d80096a14c26c3593452c992944c003a5ca412a4ac500090a00783002c145180900d4c005154818285080500d4d102050034a800e1000d4c00596001c280160628402940134 12 4095 5 31 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80dbe677c06f80c92d1106043bb8a7602a8892c4a501450a86090411c8838027000dc09984320250289c0938027004a0838b86810b0406200018000 0x74d980264034160160a2fe0480582002e2f00f174096b204b5101da6812d14324b21d251ab12480e9040d2b2069510249f0124c8070bc0385d01c27016124070840384101c200120e80906c1702e02c1101f1640f8a37c35abd9ab01ed380f6841925a0c12b01e9380f48405a3e02d1e81e5380f28406929034908161740b0aa0583902c1880e0a40704203c5f0262d81f164098ae03c5303e2880ed7f106b78635701da981ed3c0969604b4703da1e1096c074a607a4e0252581e90c0f4858123bbf11980e57c072bc0595d02cab816554072a60395202ca781252c0929404947024a301650c0b27e5b13e02c9d8164dc0b2660593202c9781648c0b0af7d05602c2a81613c0f09c0484b0242381610c0b0840583fbd01f0160ec0b06e0583302c190160bc0d05c0582302c1100e07c0703c0381d02eb60131b1e28c007b5401c360121400906805d6c78a340131900f8a805b549a8a000e1b0090a00484401c1a4d0500098b404c56025ad012d580f6aa05b54025a73c4d36c04b204a5102524d38906ec4734a231024a7012524092853c141998a001a4e40d2620385e02c2c80e148090a20485003c268121140707a0483601c1a80e0d0ac05c078220ea3600f1700b8a973268af92c4401400b090038442a8165b4912e66d8833602c12a438142c40496e250868205b0942180801956c14a36012db2e26c16b250b80b05641b21408109040840205b8d42da4b96c15083820418101066d16b364af1ac016960074a16a128828281500f00705805820034985989000d2596335aad1ab544d3a9a68405a5a02d2b5a093a944841923e4191ecfc53a62285221398e098d9c4a80d25206928b289301a484b407a2803501c1680e095040688225001ca058cd80076a01926802d3000e170070a005828b10124c05400708805828 15 32767 7 127 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd801b0035816b00d4058c3b140e280c207663e294c4817920c6598c031805e0abc01740ab8616822c0040308000a0c14001820300060002140008000 0xce82e016143366b003b5001daf678d6b386ac03b52035a701ad341149208a41034a101a501c207a05839cd01a8160c40d0280395ccb8aa01a0500d4840395ecc0ad464558072a4e114ecb0a163017a260a4dc04a610230220f8110640681e0340eec517f608b7ab457d3a29822d6c116a608b4b045a181a9080d2be0395e034ad81a5680d2af9f156034a980e5480d29f9914e034a581a51c0d28606942c582fdf816e300af1105370027b6812d8208eb10430441f8220cc0d03e0681d0340d8160640d02f95015034098160440747804c5901e2880e95b264aa03a3e01d1e81a564072a20494e024a100e15aac0aa0484e024210160a40b04203b5e01da9012d380968403a5e01d290129380948403a3e01d1e81253809284069290349080e168070ac0484e0242117c0f45606a1902d1601281a960072d99016401cae63c5500d0900395c034ac634550072a005818c600a00f17c078bc03c5d01daf80ed74076b603b57025aa80ed4c0769e03b4b025a480ed1c0768603b4101d2f80e96f244b203a5701d2980e9440749e03a4bc892480e91c0748603a410251f8128ec0946e04a3301cad80e54c072960694901ca180e5040927c0493b024998124cb1c2578b12301c2d80e1680b0b20385701c2b00e14c070a20384701c235f41140907e0483e0241d8120dc09066048322e8178160ac5404e058230300f81604c0b27189134ab0325f0130320780583001da861c5b00b2c01806c02c305ec0f00b251851240341e01a0b00b251831240341e0160a3040480685c 15 32767 7 127 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d21d20bcbbc0bc0bc0a2da20a208cb6546405a55244e24e04e04a23a83a03a03a02e62e02832612602602031e100f 0x37c069ba359e01a8efcd277a68206932de02e816166400aa05851c8026c7c114076bdba35adc9ab00ed480d2b406942034a001a4c9c807a05839dc01a8160c40d03a06a4201caf6d856a402ac03952720a76d450b060b51e056718272d410b968bfca45be2a2bf0514c0d4b406a4201caf6ec55b6e29d8e05fc082dc7415e2a0a6e204f6e825b2411d660860682d02c0ced00540d4b00396cd20b201a563642a99e14c024a40125100d2800395cd18aa00e573442a9af360035306b85b00d2c00395cd08aa6b41b3580c00394c034a46a851007281a9048d402201ad500b071a6034034a401b143464a1a20500362a01b1780d8bb9e359d29a8e90d374268a08a490452081a4cb400ba058598c82a8161470009314041 12 4095 5 31 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x87250e01f8933306600b46140a235346028a09120a1c232c465009ac13401ab015802a004c2070a0e001c003800700091412002400384001c0000000 0x362f0131740969204b410452c8229440949a08a45024a900e508092640692aef82e816166720aa0585102426ce01140d48406a3a01caf77456a722ac039520449f0224c80d2420785a9b82b01e1380f0840783a0441b0160840d03c0681d0262d81314c096be08b5b045ab812d4c1169e08b49045a1822d040d4b404a520351d01a8c8092be0395e034ad81a5680d2afde156024a980e5480d27e0893e0349d81a4dc0d266069320242f81e16e6c0ae0485303c2781e10c1107e0783b0441b81e0cc0d05a068210340f81a0740d036058190340bf700540d026058110262c813144076bc03b52025a4822d040949c04a4201d1f00e8f40d2b2049510449e8224d41125a069290449281a484090bb2f055310168160a7b404a05821025a5812d0c1147c0494f024a581251c092860893f034998224940909e0484b0242381210c0f07e078330340f81e06c0f02e068130262d013148096bc04b5201d2f012968094ac03a520449e8224d40d2420784d03c2081e0e40f0620782d02c1481e0940b04204a4c025a00129000f4980784003c10012d381169604b43025a101293fac497d52470252181253c0d29608947024a18224fc1127a089350349982249c0d2460484f03c25cac11c090860883f03c1c81e0cc0f063d402f03c15f4c09c0f0460681f03c0d82205c0d02606c5e0262e812d240968208a59045288129341148a04a390451880e578072ba0394e034a480e508092820692a044937441740b0b32805502c288121364c08a07b49045a080e97b9e4b52825601d290228f8114640693a0449b0164b80b25a0785a9202b01e1380f0840783a0441b01a0b80d05a0681e02c0c81a0480b02204b4b025a181293fb249608a47025218228ffb0473d7233e911881253c0d297d0147024a18224bc0d256089270349181213c0f097230470242181e0fc0f0666002f03c1582209c0f0460681f03c0df3805c0d02606a58e60aa01a900072d9bf164dd0a6012513926c006a60e40b671c1b38c0c00385cdf02a01a920072d9bd16401ca671051386091c2044 15 32767 6 63 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd01741ae805d00b2215f16be057c0af814b528a35005a0012c51fb7bf407622eb05b48aa324c2067c4ce0160f2c0052189830fcd162613640098000 0x96d9f8364ff12e01293007479d615001daf00ed48094adf8255025277f09340947c04a3d024a70125080d25206921358168160a7f604a05821025a800e9b3f04b004a50ea8a07e1178098ba04b49025a080e978094a403a4efb92480e9080948206959034a88124f809265f605d02c2cd2c1540b0a20484da40229bc9700f49805a3cea0a801e0e0d006805a3ce98a801e100d00580782001d2f7c896a964ac03a5202d1c81e8c40f29c079420349481a4840f0b54605603c2701e108da07c0583903c190160c4d005c0782d0262d81314c096bdff35b025a9812d48094be03a5efe92dfe896bf24aff52560252980e948112b604953f18a702252411287d7142044a0f48500112660892b0349482248c0d2420485f03c2dd1415c090a60784f03c21a240fc0f0720783303c18fd00bcce05a0782b02c14fcc09fe204a0782302c1082207c0f02604c5a0262b012d380d69a08a59025288228e41146203952024a101a500072640692a7381e8160e7de06a0583101cae022d64116a206a420351d00e549ce29ded1420449f0224cb0a0b542056730272e010811074088360340f01a074078be04c5b0262b80f14c076be08b5b045ac822d5c076a608b51045a7812d2c0968e08b4301d2901a9080d4740694ff70a701252c0928e06943034a101a4fc1127c0693b0349b81a4cc0d2640392d01c2fe1016e820ae038537282781212c0908eb60430441f8220ec1106e088330340f81a0740d036058190340bfb00540d02605811045ac80ed44094840395a024a70125081127c0893201c2f00e14809094048460441f0220c80703c0381d01e2f80f16c078ae03c5301daf80ed6c116b203b5701da980ed440969e04b4b025a3812d0c074b404a4201ca7812538072960394701ca180e5080727e0893e01c9d80e4dc072660393201c9680e17c070b60385701c2981213c0909604847024218220fc11076088370441980e07c0703a0381b02c0c80e05fd402a0381301c08813164098a204b4e01d2f00e9480929c0494201c9700e4b4090bb3e0553300e816067d002a058110262e812d440947c03942f302e816144074bc04a56024a90160a40f04a07811045a6012978094a40395e024ad012558072a40782903c1081e0740b0320781502c08812d2c09687e123e024a7f9c52fca28e04943f209ff8c4cc0909e0784b9e82381210c0f07e078333200f81e06c5c02e078130252781292c0948e04a430451881253c0929604947024a181a4bc0d256069270349181213c09096048470242181e0bc0f0560782703c1181a07c0d0360681703409812d7c096b604b57025a9822d04072bc049560449f7844b0090be0485b0242b81214c0f07e0783b03c1b81e0cc0b03207815 15 32767 6 63 11 2047 21 2097151
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe50bc517880ec92d901b1075635d37b983614ac00d4109b35244a0903c925b78b601489290049247b5cda716d222ac3d206a40a4c109019200e90007 0x15d16487c4f00593000e1b02c03400edb005a3c5701908102c86408003a5c00e97803a523b493a1c24200e8f803a327a0539da14201a4a406921624169620563b0138bf0422180f8250322040b81902d8680b0059388644d01c0645f01301903c0220b003c5f01316e2c45901315c03c5389914403b5e00ed4c03b52012d2dff34389093e2224e01292c04a4788490dfa24200e8fc03a3e00e8f40895b02256403953022545e714e01252c08943764508089330224ac0692902248c0692100e17d9205d62016d6105756c154038533ac13c0484b01211cbd04322c0fc240338800bc8002d8780ac0582987409e1b02586008c0582102207c0881301a4c004c5a01315804b5a012d5803a5201253804949012508089410225000693901a4c4048492f0104ea03d0160e6160350160c403b5c06517403c5906115403c51850d64ea35101a564069517984f80893261c129590463a40f8bb032022078088128451761535100ed3c04b4b012d1c03b4300e9080695102252c039437944f80493b0224cc0893284c1740585100e13d8604b56011c038433a00fc0483b0120dcb903302207c0881301316403c5100ed4804a4e01290803a3d022564039510125380494201a4a40692100e175560550640b4058290b00940582100ed3c03b4b00ed1c03b4300e92c03a430128ec04a3300e53c0394b0124fc0493e0124ec049370124cc0493201a4bc0692300e13c0384b00e11c038430120fc0483b0120dc048330220bc0882301a07c0681b01a05c0681300e96803a5601293804a420648f81d2320125380494201a4a40692100e17803852012128048461d00f82303200e0b80382d00f17c03c5b01316403c5700f14c03c5100ed6c03b5a00ed5804b4e012d2c04b43012d0803a4f01293803a4b00e91c03a4300e90803a3f8448f803a3d00e56c0895900e54c039510125380494b01250c049420224cc0392b00e4a8069298404a00392600e48c0392100e17c0385d00e16c038575541540385301213c0484b01211c048432280fc2203300e0bc0382d00e0ac0582900e09e0f02500e08c0382102207c08813012d6404b51012d2404b4100e94803a4201a56406951022524049410124f8049328341740585954c154058510121355204500ed7a0b35a54cd5803b5201ed3807b420168c80794e01e5080693901a4c40785a5401580784e01e108058210220780781201316c04c5300ed7a0c356820d3804a5202256c04953790538089430225080693901217c0785b53c15c0485301e13c078430160e60a03501e0840881f01e04c04b5200e97804a5a01295803a520225040894001a4a40692101e0c40782d0160a40782501608404a4b01290c0494f01252c0494701250c0692f01a48c0484f01212c0484701210c0782f01e08c0681f01a06c0681701a04c04b5b012d4c03a5e01295a0823e01256c04953022505d81400224cc0692981c4a00485f01216c0485701214c0783f01e0cc0582901e0940781f01e04c0493b0124cc0483f0120ec048370120cc0781f01e04c0393b00e4cc0383f00e0ec0383700e0cc0781f01e04c0494f01252c0494701250c0484f01212c0484701210c0681f01a06c0681701a04c04b4f012d2c04b47012d0c0484b01210c0783b01e0cc0494b01250c0484f01212c0484701210c0581f01604c04c5a81516003c528111400495b01254c0694180c5000485f01216c0485701214c0784d808130058418041000781f01e04dfe35c00ed3003a6c7dc99003a380128c008950 15 32767 6 63 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x87870e061a0c30184090802100418283010116000c000713ca9e528aa01436284f747e80fc01e063c007800d0811a222043a2874005a406140228001 0xe97007a548a45607b1548e4482381200dcd623c3408dc4823b0308e48c2380208a096237234016560039508d80600d05400ed2c03b4300e92c07a4900e91c03a4300e90404a3f0128cc0394f00e52e2714900e51c0394300e5040493f0124ce3e12f8f44ae3a1278d448c0384b00e10c0483e0120cc048328d00ae3302370806da801300f16c03c5a00f15803b4f012d3803b4d00e97c03a5b89896403a5700e94c03a5101293c04a4300e8fc03a3b9088e403a3700e8cc03a3100e56c03953012538049430125080393b01a4e40393300e4c5c112b69c48c0385f00e16c0785900e15c0385300e1440484f01210c0383f00e0f40383b00e0e8058399040e00383700e0da3f0358c80d00383300e0c48c02f01e0ac3902701e08c1001f01e04c03b4f00ed2c03b4700ed0c04a3200e52c039430124f80493b0124cc0493200e13c0384b00e11c038430120fc0483b0120dc0483301607c0581300f17803c5a00f15803c52012d2404b4101a524069410124f80493200e1780385a00e158038520120f80483a0120d8048320220780881200ed3c03b4b00ed1c03b4300e93c03a4b00e91c03a430128fc04a3b0128dc04a3300e12c038430220ec088330120b80482b01208c0482200f17803b5f00ed6c03b5700ed4c04b4900e96804a3200e56c0395301a5240493e0124ec049330124c80385f00e16c0385700e14c058498c01222f0458b81100483f0120ec048370120cc0881f02204c03c5e00f17404b4a012d1a2525d01295403a3e00e8f40495e0125480494901a504ee04d0121140582901608407a4c0160a0058208a48fa2823201e4f80593200e4b80392d0121380484201317803c5d00e91a2b24500e8f803a3d0125780495201a5240394100e1340384a00e11a2a04589c1100582901608403a3c8955a003c60012961fc25000e8f004c5a01315804b4e7f0d3403a5e00e94804a497f890403a3900e8c40494e0125080693901a4c4ed03d0160e6230350160c5fc35c012d5003b4c7dc99004a4c1e49916324c0168f21f0382040d21a024 15 32767 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1423a56bc41b6dead3217ea2fc05f80bd0952a249740246c509af93401ea023684018020 0xed7803b5200e97803a5201a4a40692100e1740785501e0e40783101e0b40582901e0940582100e93c03a4b00e91c03a4300e53c0394b00e50c0692f01a4ac0692701a48c0384f00e12c0384700e10c0782f01e0ac0782701e08c0681f01a06c0681701a04c03c5e00ed6803a5f00e96c03a5700e94e5124900e56c0395301a5265014872c4adb112300e17c0385d00e16c0385701e154038530161240784501e0bc0782b01e09c0782301e07c0781300f17803c5300f14803b4f00ed3803b4d00e97c04a5b8b096404a5700e94c04a5101293c04a430128fc04a3b0128e404a370128cdfa23101256c03953012538049430125080493b0124e40493301a4c5ca12b6c048c0385f01216c0785901215c038530121440484f01210c0483f3bc0f40483b0120e4048370120d4048330160c49002f01e0ac3d02701e08c1301f01e04c0493b00e4cc0383f0120ec0483700e0cc0781f01e04c03b5e012d6804b5600ed4804a5a012959c91396bc4c40692901a4840485d01e1540783d01e0e40783501e0c40782d0160a4078250160840395c92855003a4f01292c04a4700e90c0494b00e50e4b12b92448c0384f0121340484b01211c0784500e10c0782f01e0ac0782701e08c0781f01e04c03a4f01292c04a4700e90c0494b01251c0394301a4bc0692b01a49c0692300e13c0484b01211c0384301e0bc0782b01e09c0782301a07c0681b01a05c06813012d3c03b4b012d1c03b4301e53c0794b01e51c0794300e4fc0493b0124dc0393301e12c078430120ec0383371c06dad01300e93c04a4b01291c03a4301252c039437184adac12300e13c0484d01212c04847016114038430160bc0582b01609c0582301607c0581301317403b429349724c25192094003a4f01292c04a4700e90c0695191c5400494b00e50dc512b6ac48c0785d918170058519141400384f0121340484b01211c0784500e10c0782f01e0ac0782701e08c0781f01e04c03b5e00ed4804b4e012d0804a4e01290803a3e00e8f40494e0125080692901a4848f02d0160a64302501608403b4b00ed0c03a4f00e92c03a4700e90c04a3f0128cc0394b00e50c0493e0124cc0493270c4ada912300e13c0384b00e11c0483f0120cc0582f0160ac0582701608c0581f01604c069280ec0d00382400ed6805b5900ed5803b51012d3804b428a896403a5123c8e6402310125380494201a4e40693100e1780385a0161640785800e1580385200e144038500121380484200e0f80383d2340b80782a0e80980782204407807812 15 32767 6 63 11 2047 22 4194303
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_18 (Nat.sub p 576)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x25049328148005a7802d2e454b922a5192495c945524924722a50914a848a172450a000b4790c12c648e632071202318c81ac664be332571db408ec1846649e384611c0208d91a46c062332471982b8cc11c640d001687170488b822c5c1100149f0c45989d22c4e1162847d1423289c2243114625ad10c24f88c1ac3093a184870c02f87c9e4300ae1804f0e24286012c340b2192690c02300525c2c0d6136a30a35984c2e80291e0f47d0792883c1280290e0d0bb0535682dad4140d40147f03a3e81c940028ee018b100c50804a04021320108000a377c5adbfc971f14b6fda4d7ec12be2969f14aefb45e7d924bec175f14acf882f7c413be4969f104a00a337bc1abd8539ed284f6015004a5bd405401286f401578ca5bcc175e328ef193f78c998024f9e12580093b77c2ebb8559dd2b4ee01500499bb4095ce496e723973919ba692dd348ee982f74c13b9c8c5d10bae714773d2d39c05c01264e61546d22fb6916dc66c0e316c7183638c181b48aee114470824384111b48a6de3516f1a4b7c0d1bc682de05d6d0ab370d69b86acdc0356d0a736a569b5284da01500495b64551958becac5b6b1b03585b1ac0d8d60606562bb50511a8090d404465629b4c0d1a06a2d034d68928344141a068ad005d654ab334d699d0b8cd35666dac3340d59529ccb15a65caa32c5099502a0092364d2ab169658b492c796463caa3164ad8c2a8c601462c9180213d89268bd35b61cb62f4d5d85248bd25b608923040917a476bfa645fc122f48cd7a0acbdb5a5edab2f40f8010968c35b461a9aec8e5186a28c25f5cdb623096d706c0b81604612bad8d416c4b8b61505a9b22d44a1184a6b2a4e594952cc9016524c8c251589b02c409118496ae451571af2b8d495c054ae02646124ab2941590d88c2475592f2ac8f918482a836c541b22a0d51504c0a80344611fa8d181466c0a326c5193228c98149480a325451d2828c091184668c15b460a9a8405118296a01344f8a8a7c5251827c9bc604dcb6274941372c89b9544dc0a2304cd246a49a239491a8264491244a29845049124a58d412c4b89625049118a48575294a09215549da0248515256a0920164609923cd811e2d88f164478aa23c051182568cb60464b6234d41192c88c12300423a2c090f34768926444892224090f34667d24f43c121f492d0b6a08595042c2e1f491d0868084140419aa20c4a0fa486820143e8a59f450d010287d12b3f4ae1fcd00fd2a87d1233ec9c9f4138f32a87aa4e3d5211ea538f52847a0543cc1f00210cf069a78239381ad1d91a0ec498760243812d9d2d80e90d870257398a61cc050e02b67194c38c0a1c04ace1298701230041f9bc090d84766d92436c121b08ccd807c6c02c0041d983160c18a060a4c305209a04acd10286812330520182500caad065560329a8194570c12566156830ab0184d40c22b861c5030d20184050c1246008372f89a17c0d0926b65d4602e8b61741b0926ae5b9242dc1212496cb42485a0242491d964090924665792b2bc91924170a94a254a492ad20152914a9292490562592794c0909649651350288a81441709648e4fb4027ca013ad509d2504b24326c0a12c52c962864c0142589592c48c920a849a5a24d2b1240f80106621c5b2352411a9108d08821c5310dad886d4c4368621a5f219b610c090434b640a4e2051e9044f08104c21a5a10d2b8f1178786a23c3491ec1a0f0d04784923c24110d2b0ec970746c83a02410d2988693c6f6b437b561bd208869386d04821a431a12d0d09586849a3402610d210ca568652ac2194e18d260c2968614ac21942179ac0bc990430be2e02610c2d0b0d80594802c25410c2b89ad444d4bc26a521352489a9044d29a269451341f09cd404d06421856129ad0945344309c220561192708c908440a82202610c210020bc3f0b81f8560fc2a0020ac278b61d3480ec98074110278a61ac590dc2206b1443549c13b5a0c629062968314ac13b420bd2d04e5382b6d015b580ad2c04e17c286b01426009c2b80209c252680ab5b08c9a02ad4c1f4920fa4107c2f02a5581b4a20da4906d2082a158174b40ba5605c2b02a0f815058008230122d8225101108802453031a8818d240d06806341010ab012d68096ac0214e01cb200817c052a8020570040f804158010260001f 10 11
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

def m_35 : Nat := 0xcccccccccccccccc
def s_35 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_35 : Nat := 0x4040c004c0c4c
def ep_35 : Nat := 0x4808400000040800000c0000040008004c00400004040c00080c0800000000000000000004040000400040
theorem epk_35 : ep_35 = edgePack 0xcccccccccccccccc g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0), (m_29, s_29, 5, g_29), (m_22, s_22, 5, g_22), (m_6, s_6, 4, g_6), (m_2, s_2, 4, g_2)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_15
  · exact lb_17
  · exact lb_13
  · exact lb_0
  · exact lb_29
  · exact lb_22
  · exact lb_6
  · exact lb_2
theorem sub_35 : ∀ b ∈ bds_35, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac335706ac0d580a225440288050c198a51181abe33c66780cd098a431016200c401860ac915900b201428a8404e889b092c299322a2023c40310001 0x5c5e01717407b5901ed4407b4d01ed142124908090407a3e01e8c80695901a5440793e01e4c81f05e0161740384e016124038420161040384005c0b80582d0160740581501a4a00582801717805c5d01ed6407b5101ed3407b450649641d2510709241b24101a5640695101e4f80793200e174038550161240584100e53003a5e0649681825600e94807a4e01e90805a3d01e5380794201a4a4069210161681705601e138058420160c40881e01604807b4f01ed2c07b4701ed0c08a4b02290c07a3b01e8cc0694f01a52c0694701a50c0693f01e4f80693b01a4dc0693301a4c80692f01a48c0584f01612c0584701610c0583f0160ec058370160cc0582f01608c0581f01606c07c5f01f16c07c5701f14c2435b088d4c07b4e01ed2c07b4301ed0808a5b02294c07a4e01e92c07a4301e90808a3301657c0595b016568059570785580595301653c0794e01652c0594701650c059420164fc0593d0164d40592f0224b8059230164880585f00e1780585b016168058570681580585300e1480584f01e1380584b01611c058430161080583f0580f80583d0160bc0682e0160b41502c016094058230160880396c0385900a14c0125200494401a5000385c0341500396c0305900394c01a5201214400e50005848044110038380340d006c5e01b1740a35903cd440e349030d0408a5902294408a4d0229140693201a4a80385101c134050450220b80882200ed780a35a024d5803b5201ad3806b4d0228e408a3101a508069400164c80692a01e134078450220b80782201604406a5800e5b00716401a5600694000e14006a6000e5800395c0145500585001f17c1345b01f15c10453022d7c08b5b022d5c08b53022d3c07b4b01ed1c08b4301a90806a3a01a57c0395e01a56c0695a01a55c0b15601a54c0395201a53c0814e01a52c0694701a50c0694201a4fc0893e01a4ec0693701a4cc069320164b40605f01616c0405701614c0784f01612c0784701610c0883f0220f80583b0220dc058330220c80582101717805c5d01ed6407b5101ed3407b4502296408a5102292408a4101a4c80385d016124058410220b80582201f17c07c5b01f15c07c53022d7c08b5b022d5c08b5301ed3c07b4b01ed1c07b4301a9080595f01656c0595701654c0594f01652c0594701650c0593f0224f80593b0164dc059330164c80592d01617c0385e01616c0585a01615c0205601614c0385201613c0784e01612c0584701610c058420160fc0883e0160ec058370160cc058320160b64f34f938d2e443478c4d0e2d24f85c92e1224783890e0923f8188ee002377c08cdeb14b7a450de213e7804eddb1337344c9b312b65048d8a04f5e412d170473c810cdf03f35c0ecc00372440cc4202f0f80ac2602705008c0301f00404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf7dee4ec1ec0e44d67d60d60d41d21b30b20b20b018d28c080680080080074672172064731a3001ca1c006b041021001 0xf8be1f16c3e2b87c530f6842296c452987a4e0f4961e90c3d210595f0b2b61655c2ca98594f0b2961651c2ca18593d0b25e1648c1c2f4105c800acfc1503c270682e0b03ce0da01db004b48646800e081b92c03a5007460ec4c1b1b403b60666a0f0d201da00584874088dc1101c1c384596c8a2d4939912108959112a2bc53844a1069290d242b4175482a9902d07052b00941c10869500f8bccd1481d2f3225a624ac0e9483ca7079490f2842250444a0069290d2421e1343c22858310f05a1e0943da72f25a074a41e9083c16858115a6d00ed8161ac03b50564b0160801c1419368076c0a4d601da8282600b0a05c0f03e2fbd45b0f8aee514da1ad03b52606842256c44a9ae14e0f2962250c44a106931540be1616d382b858530f09e1612c3c23858432c07a16084440f85813422c8164e1289a0386c380c8640f01c1c038340b060220b0451c201640b2708c4d01c361b06407078160e0e81a03830110580e0a01c1003b48 12 4095 5 31 11 2047 19 524287
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5037c6de07390cd07340cb0b0c8c00f000c002fc1be06f80bd06f01bb06e42a25e841a0064108d0e3408d021488501d113ddca151450014 0x5f35803a6c5e2641925803a50170540592c07c5907c5103a5e03a5205a3e05a3d0794e0794217056058550784e058425c026058250681e058125935459240038505a3601926803a6003a5c5825405858058500583005b540395c4e04003924039280395c0384c0394c4e3500394c05c5e05c5d4b3595635107b4d07b455525e5425253249522410395e039520394e5114d0394c50145039420592e0592d06859068514f03e4d0320395c0592c4b35a07b5605b4e05b4d07a3a07a360395e039524a14d079450592e0592d0784e0784206839068310495c0394c039404724e462420494e039420592e0592d0783e0783203a5e03a5205a3e05a3d0794e079420585d0585a4805605855450540784e0584d44026058250681e0581207c5f9045b07c578c4538b35b8a35307b4b893438825f03a5e8525b8025a7f257772567325303a527224f6e24e07a4b07a476c2436724205a3f05a3e05a3d0895b089536414e0794b0894360142089330892b0692908923069215d05f0585b5b05a570574c056058530784f4904e0584b0784705843430420583905833058310881f0881e058130881203b4f03b4b03b4703b4304a320394b039430493e0493b04933049320384f0384b03847038430483f0483b04837048330581f0581307b5907b5107b4d07b4907b4507b41069590695108949089410793e079320385d0585903855058510584d05849058450584107b4f07b4b07b4707b430894b089430793e0793b07933079320584f0584b05847058430583f0583b05837058330581f05813 14 16383 6 63 11 2047 20 1048575
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01de1de0de0dc1dc0dc0b92b80b61b41a869e59e09e09e07b27a070570070070070051050050032f320301300018000 0x5923c07071ec0d3f22f1945de26b3f4d47e1a4fa3410b4b216947c924f82410d2b21a547289f61132070b20e146f026d8045ec4b80e9701db675364be498648f04494740240f4b1a49402d1e4a05c0b0800ed7b89ad70356076a41ed3b49a687a49de482168e42d188794e0f2841a4e434988784d0f08a160a42c10e935c0f6a816d303d266d024074bdac96b512b03a520f49da49343d1f07a3d0f29c1e5083494869210b072160c74013078250f69c0e57b30ad65156072a41e5383ca10592e0b25a1e16a782b0784e0f084160a42c10e324c0f69222d041d2f6225ac24ac0e9483d2707a420b47c168f4449e889351125a1a4a44492869210f0b5341583c27078420b072160c4340f06812 12 4095 5 31 11 2047 19 524287
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0af80b916e40b806e00b802d82b60261e980260088413f9462518045050c23a24c4927288071b146811a00545140448212004410530005 0xa03409f1409e3549d1284603c0382c058209b014058189801407b4b07b43a724fa524ba12479c24307a3f07a339a14b991430793e07933079329712b961230484f0484e0584705843058420583f058330582f4502e0582b0582705823058220581f0581307b4e07b4203a5e9425a9325603a5207a4e07a4205a3e05a3d0794e079420692906921058390583104c5b04c5304b5fbd35bb935704b5307b4f07b43b625b04a5307a4e07a4307a42b323bb12330495f0495e0595b0595704953049520594f0594d059450593f4313e0593b0593705933059320592f059230485f0385e0585dae05c0585b0585a05857a8056058559505404853038520584f0784e0584d0583f9203e0583b0583705833058320582f0682e058230582203a6c7c2647124c04a4804a446b240078684b04c05840038380395c7b15403a6c7a26403a4c8f2488e24403a4007868058488d04403b6c7936403a3c05a3803a341923053064058288602403b6c783641923c03a3805a3403a30089285206405828740246f35c05b4c05a3807a3008950058286d0248726803a60182545106405858762548736c7e3645a24c03a3c860246314059354820348213c182567e2558424e6b2421d23e8323d6614e621420692906921810262c02503a6c7e258752500586850054 14 16383 6 63 11 2047 20 1048575
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ef27781b81da0e61f283940ba45c06e01547aa04f1a7813c06ad320d804c005822a085401c30e006042821010800010000000 0x3a5c0496c05938bf1340386cac0649403c05838be03405830a204403c50bc460bb16c05960ba06c058600385caa0549b05405928b81240386ca90640682c05828b7024058209805405928b5124b006c970640683c05828b4024af06c960640682c05828b20240582003b4b03b4303a4f03a4b03a4703a4304a3f04a330394b039430493e0493304932b012baf1230384f0384b038470483f048330582f0582b05827058230581f05813ab35405a540692805828a602405c50ab240a205c05850058189b01405c5e04c5d04b5904b5104b4904b4194259ad25104a4dac249aa24504a410695906951a9149049410493e049320385e0385d03855048520384e0484d0484c05849058450384204841048404802e0582205848048444702ca6024a02409f240a43509e240a3150a205c 13 8191 6 63 11 2047 20 1048575
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb0748ba03d00e32eabafaf47b9193ed1d50c3461030817c497434b9a00d006803401794bc05a22b11580ac0560281902007e001 0x683cde0240682c05928dc1240683c0682cdb02404b5e04b5203a5e04a5a04a5603a5206929069210485a048560583905831058290582104a4f04a4b04a4704a430494f0494b04947049430692f0692b06927069230484f0484b04847048430582f0582b05827058230581f0581b0581304b5f04b5b04b5704b5304a5b04a53dd23bda2330495f0495b0495a0495704956049530594d0593f0593b05937059330592f059230385e04856d903e0682ed802c0581e04a3f04a3b04a3704a330493b04933cd12bc81230483f0483b04837048330782f0582b07827058230781f0581303a3f03a3b03a3703a330393b03933cc12bc71230383f0383b0383a0383703836038330782f0582b07827058230781f058130494b049430484f0484b04847048430781f0581304b5e04b5a04b5604b5203a5e04a5a04a5603a52cb139c613106929069210485a048560783d0583907835058310782d0782505818d101404a4f04a4b04a4704a430494b04943d212bd01230484f0484b0484a0484704846048430782f0582b07827058230781f0581304a4f04a4b04a4704a430494f0494b04947049430692f0692b06927069230484f0484b04847048430782f0582b07827058230681f0681705813cd568cc560cb35006a50ca15c05818c401405818c3014c4450c324006840c8568c7560c635006a50c515c0695005818c201404c5ad645803c52d545004a5f04a5b04a5704a53d424cd3241cf2400495b0495306941ce140c912bc11230485f0485b0485a0485704856048530784d058310782f0582b07827058230781f05813a6054 13 8191 5 31 11 2047 20 1048575
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa01f207dc17b80f10d98973006600cc01980308554996980d0059c0a9155102a201440240948009001102220044007c18f801f00390a7200d420035 0x1fc680ff15c7e8aa00ed380769afb1397a8988120b80904404b4f025a5812d240968e04b43025a0c4093e1c4970a247829218128fc0947604a3702519c0c52e042860493e0249d8124cc092650012b7e09180e13df409c0384d01c1f80e0ec0706e0383301c17bd00b8070560382701c1180e0880703e03813025a4812d05f049cf72427b0a73d45080725c0392d0241f0120c8098b203c5101daf00ed48074bc03a52025270129080747c03a3d024a70125080d2520692101c2e80e168070ac058557a02a012138090840583902c188160a40b04203c5f01e2d813164078ae03c5301e2880ed7c076b603b5701da9812d3c0969604b47025a180e96c074a604a4e0252581290c094851523b8891980e57c072ba0395b01cad00e55c072ac059557c8aa01253c0929c0494b024a381250c092840593f02c9d8164dc0b2660592f02c9180e17c070bc0385d01c27812138070960384701c2180e1080707ef303e01c1d80e0dc070660383201c1781a0b8070460382201c0f8160780703a0485003494012d580f6aa04b4e789a6bb8964094a2f02393591881253809284069390349880e1780b0b203852024288121400906c048352581701e0880b050ee46801e303b49300f49007a44359200121b00b050ec02403db63a8d81d20d805860738a601a5200f2880694002c0c3980500d480e414c03ca2016061c6028e114c034a401e5100d28004c5b02629812d7c076bc07b5b779ad01ed5c0f6ac04b5301da9016d3c0b69c05b4d0252fbac96dd04ae04a5303d2781e90c0f47e07a3b03d1c81e8dc0f46667231728ad81254c0f29c0794303ca101e4ec0d2720793303498b884adc02460485f0242f01616c0f0ae04853024290161240b0860584103c179240b80b0560782702c1181e0880f03e05813 15 32767 7 127 11 2047 21 2097151
def cc_35_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07a09e803981e407802d21d2c448050043e04f013c00a89240c90022048011e04780141450014004021000185060010104001000008000 0x708122360035344845b2402c80395c8f8aa4001400b0311e0147f8283f8102346a0fd0408e1b001a982362d8069688c8b201a581f80a005c5f02e2f017174096bf7835b779ac812d5eee6a77535101da781ed340969604b4703da280ed0ee84bf7225b4012cdbc95ed24a76425101d27d8492eb64935824701d21d549069e47e04a3b0251bd148ce882b606959a18a981a54682296039439e89f0124ee6c267231328e895c6048c070be0385e01c2e80e13c0709c0584b02c2480e10c07084058417c82001e0fc090760483a0241b8120d80b0665702f260170160ac4e04e058230f01101007c0b02701054800b201a0f007051160247e8aa3f4550074d9142647e0b20164a2262480682c01c1444809007040038487b0223e00b21e0490924084120012d721a6a107240860a842c1721268108140839aa4184a1ee078f502c01c104100500703101014 14 16383 7 127 11 2047 21 2097151
def cc_35_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c12be1be0be0bc1b63b0398c9239207117006846616226206206205665605605415214a448140405e040021020001 0x160600b8bc04c5d025ac812d440947c661599f8a8cf8524092820385e01c2e80e1380b09203842024208121009e03c07812024284e89400b8a00694002c2801a540070a0038409e23001a9a00d4c13b16c034b44e45900d2c00395c9c0aa0121400b0313701402e2e00e1700908007b4598124812906684732c231024a6c9c5140709c0584901c2101210409080048362701701e0880f03525016971a04b09000d2513212402c144c11400b0512e350025a04b4972584a00484003c184a49400b08005c50939a001a5000b0a003940929a800e540072800685002e2f013174096bc04b599a9a9012d46666a06225998928cbc9240948204a3995918ca85740d2b328155034a88125364c28a0385e01c2e80e1380b09203842024208121009a05c0782203c0d4900580d29005850 12 4095 5 31 11 2047 21 2097151
def cc_35_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0ea1bd7bc0ba1ac7aa1a817797417407217207015ca5635034e14c14444403e33e03831ce1441020c2025020001 0xb258ee459b0228d7cd7abc6a405a5e02d2900e8f80747a06959034a8cf853a5e2840385e01c2e8121280908c5303e108195740a80b05205828ae013016084076b01956c02eb05591b2b44a15906c02c3000e10007090058280262c8131440969c04b42ab92f00e976ac47c03a3d034ac81a5440929c0494201c9500e498070bc0385d02425012118a407c2003201c170160a4070440382101c1001a5200b0a003a40aa1b654cd90076b952354a8930012940090a005838a801a01e080096a00485003c185249525c281470249689801a5400b4a92c1400349400e0900b8a14924002c2851c940072a003940a7230534d80096a14c26c3593452c992944c003a5ca412a4ac500090a00783002c145180900d4c005154818285080500d4d102050034a800e1000d4c00596001c280160628402940134 12 4095 5 31 11 2047 21 2097151
def cc_35_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80dbe677c06f80c92d1106043bb8a7602a8892c4a501450a86090411c8838027000dc09984320250289c0938027004a0838b86810b0406200018000 0x74d980264034160160a2fe0480582002e2f00f174096b204b5101da6812d14324b21d251ab12480e9040d2b2069510249f0124c8070bc0385d01c27016124070840384101c200120e80906c1702e02c1101f1640f8a37c35abd9ab01ed380f6841925a0c12b01e9380f48405a3e02d1e81e5380f28406929034908161740b0aa0583902c1880e0a40704203c5f0262d81f164098ae03c5303e2880ed7f106b78635701da981ed3c0969604b4703da1e1096c074a607a4e0252581e90c0f4858123bbf11980e57c072bc0595d02cab816554072a60395202ca781252c0929404947024a301650c0b27e5b13e02c9d8164dc0b2660593202c9781648c0b0af7d05602c2a81613c0f09c0484b0242381610c0b0840583fbd01f0160ec0b06e0583302c190160bc0d05c0582302c1100e07c0703c0381d02eb60131b1e28c007b5401c360121400906805d6c78a340131900f8a805b549a8a000e1b0090a00484401c1a4d0500098b404c56025ad012d580f6aa05b54025a73c4d36c04b204a5102524d38906ec4734a231024a7012524092853c141998a001a4e40d2620385e02c2c80e148090a20485003c268121140707a0483601c1a80e0d0ac05c078220ea3600f1700b8a973268af92c4401400b090038442a8165b4912e66d8833602c12a438142c40496e250868205b0942180801956c14a36012db2e26c16b250b80b05641b21408109040840205b8d42da4b96c15083820418101066d16b364af1ac016960074a16a128828281500f00705805820034985989000d2596335aad1ab544d3a9a68405a5a02d2b5a093a944841923e4191ecfc53a62285221398e098d9c4a80d25206928b289301a484b407a2803501c1680e095040688225001ca058cd80076a01926802d3000e170070a005828b10124c05400708805828 15 32767 7 127 11 2047 21 2097151
def cc_35_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd801b0035816b00d4058c3b140e280c207663e294c4817920c6598c031805e0abc01740ab8616822c0040308000a0c14001820300060002140008000 0xce82e016143366b003b5001daf678d6b386ac03b52035a701ad341149208a41034a101a501c207a05839cd01a8160c40d0280395ccb8aa01a0500d4840395ecc0ad464558072a4e114ecb0a163017a260a4dc04a610230220f8110640681e0340eec517f608b7ab457d3a29822d6c116a608b4b045a181a9080d2be0395e034ad81a5680d2af9f156034a980e5480d29f9914e034a581a51c0d28606942c582fdf816e300af1105370027b6812d8208eb10430441f8220cc0d03e0681d0340d8160640d02f95015034098160440747804c5901e2880e95b264aa03a3e01d1e81a564072a20494e024a100e15aac0aa0484e024210160a40b04203b5e01da9012d380968403a5e01d290129380948403a3e01d1e81253809284069290349080e168070ac0484e0242117c0f45606a1902d1601281a960072d99016401cae63c5500d0900395c034ac634550072a005818c600a00f17c078bc03c5d01daf80ed74076b603b57025aa80ed4c0769e03b4b025a480ed1c0768603b4101d2f80e96f244b203a5701d2980e9440749e03a4bc892480e91c0748603a410251f8128ec0946e04a3301cad80e54c072960694901ca180e5040927c0493b024998124cb1c2578b12301c2d80e1680b0b20385701c2b00e14c070a20384701c235f41140907e0483e0241d8120dc09066048322e8178160ac5404e058230300f81604c0b27189134ab0325f0130320780583001da861c5b00b2c01806c02c305ec0f00b251851240341e01a0b00b251831240341e0160a3040480685c 15 32767 7 127 11 2047 21 2097151
def cc_35_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d21d20bcbbc0bc0bc0a2da20a208cb6546405a55244e24e04e04a23a83a03a03a02e62e02832612602602031e100f 0x37c069ba359e01a8efcd277a68206932de02e816166400aa05851c8026c7c114076bdba35adc9ab00ed480d2b406942034a001a4c9c807a05839dc01a8160c40d03a06a4201caf6d856a402ac03952720a76d450b060b51e056718272d410b968bfca45be2a2bf0514c0d4b406a4201caf6ec55b6e29d8e05fc082dc7415e2a0a6e204f6e825b2411d660860682d02c0ced00540d4b00396cd20b201a563642a99e14c024a40125100d2800395cd18aa00e573442a9af360035306b85b00d2c00395cd08aa6b41b3580c00394c034a46a851007281a9048d402201ad500b071a6034034a401b143464a1a20500362a01b1780d8bb9e359d29a8e90d374268a08a490452081a4cb400ba058598c82a8161470009314041 12 4095 5 31 11 2047 21 2097151
def cc_35_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x87250e01f8933306600b46140a235346028a09120a1c232c465009ac13401ab015802a004c2070a0e001c003800700091412002400384001c0000000 0x362f0131740969204b410452c8229440949a08a45024a900e508092640692aef82e816166720aa0585102426ce01140d48406a3a01caf77456a722ac039520449f0224c80d2420785a9b82b01e1380f0840783a0441b0160840d03c0681d0262d81314c096be08b5b045ab812d4c1169e08b49045a1822d040d4b404a520351d01a8c8092be0395e034ad81a5680d2afde156024a980e5480d27e0893e0349d81a4dc0d266069320242f81e16e6c0ae0485303c2781e10c1107e0783b0441b81e0cc0d05a068210340f81a0740d036058190340bf700540d026058110262c813144076bc03b52025a4822d040949c04a4201d1f00e8f40d2b2049510449e8224d41125a069290449281a484090bb2f055310168160a7b404a05821025a5812d0c1147c0494f024a581251c092860893f034998224940909e0484b0242381210c0f07e078330340f81e06c0f02e068130262d013148096bc04b5201d2f012968094ac03a520449e8224d40d2420784d03c2081e0e40f0620782d02c1481e0940b04204a4c025a00129000f4980784003c10012d381169604b43025a101293fac497d52470252181253c0d29608947024a18224fc1127a089350349982249c0d2460484f03c25cac11c090860883f03c1c81e0cc0f063d402f03c15f4c09c0f0460681f03c0d82205c0d02606c5e0262e812d240968208a59045288129341148a04a390451880e578072ba0394e034a480e508092820692a044937441740b0b32805502c288121364c08a07b49045a080e97b9e4b52825601d290228f8114640693a0449b0164b80b25a0785a9202b01e1380f0840783a0441b01a0b80d05a0681e02c0c81a0480b02204b4b025a181293fb249608a47025218228ffb0473d7233e911881253c0d297d0147024a18224bc0d256089270349181213c0f097230470242181e0fc0f0666002f03c1582209c0f0460681f03c0df3805c0d02606a58e60aa01a900072d9bf164dd0a6012513926c006a60e40b671c1b38c0c00385cdf02a01a920072d9bd16401ca671051386091c2044 15 32767 6 63 11 2047 21 2097151
def cc_35_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd01741ae805d00b2215f16be057c0af814b528a35005a0012c51fb7bf407622eb05b48aa324c2067c4ce0160f2c0052189830fcd162613640098000 0x96d9f8364ff12e01293007479d615001daf00ed48094adf8255025277f09340947c04a3d024a70125080d25206921358168160a7f604a05821025a800e9b3f04b004a50ea8a07e1178098ba04b49025a080e978094a403a4efb92480e9080948206959034a88124f809265f605d02c2cd2c1540b0a20484da40229bc9700f49805a3cea0a801e0e0d006805a3ce98a801e100d00580782001d2f7c896a964ac03a5202d1c81e8c40f29c079420349481a4840f0b54605603c2701e108da07c0583903c190160c4d005c0782d0262d81314c096bdff35b025a9812d48094be03a5efe92dfe896bf24aff52560252980e948112b604953f18a702252411287d7142044a0f48500112660892b0349482248c0d2420485f03c2dd1415c090a60784f03c21a240fc0f0720783303c18fd00bcce05a0782b02c14fcc09fe204a0782302c1082207c0f02604c5a0262b012d380d69a08a59025288228e41146203952024a101a500072640692a7381e8160e7de06a0583101cae022d64116a206a420351d00e549ce29ded1420449f0224cb0a0b542056730272e010811074088360340f01a074078be04c5b0262b80f14c076be08b5b045ac822d5c076a608b51045a7812d2c0968e08b4301d2901a9080d4740694ff70a701252c0928e06943034a101a4fc1127c0693b0349b81a4cc0d2640392d01c2fe1016e820ae038537282781212c0908eb60430441f8220ec1106e088330340f81a0740d036058190340bfb00540d02605811045ac80ed44094840395a024a70125081127c0893201c2f00e14809094048460441f0220c80703c0381d01e2f80f16c078ae03c5301daf80ed6c116b203b5701da980ed440969e04b4b025a3812d0c074b404a4201ca7812538072960394701ca180e5080727e0893e01c9d80e4dc072660393201c9680e17c070b60385701c2981213c0909604847024218220fc11076088370441980e07c0703a0381b02c0c80e05fd402a0381301c08813164098a204b4e01d2f00e9480929c0494201c9700e4b4090bb3e0553300e816067d002a058110262e812d440947c03942f302e816144074bc04a56024a90160a40f04a07811045a6012978094a40395e024ad012558072a40782903c1081e0740b0320781502c08812d2c09687e123e024a7f9c52fca28e04943f209ff8c4cc0909e0784b9e82381210c0f07e078333200f81e06c5c02e078130252781292c0948e04a430451881253c0929604947024a181a4bc0d256069270349181213c09096048470242181e0bc0f0560782703c1181a07c0d0360681703409812d7c096b604b57025a9822d04072bc049560449f7844b0090be0485b0242b81214c0f07e0783b03c1b81e0cc0b03207815 15 32767 6 63 11 2047 21 2097151
def cc_35_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe50bc517880ec92d901b1075635d37b983614ac00d4109b35244a0903c925b78b601489290049247b5cda716d222ac3d206a40a4c109019200e90007 0x15d16487c4f00593000e1b02c03400edb005a3c5701908102c86408003a5c00e97803a523b493a1c24200e8f803a327a0539da14201a4a406921624169620563b0138bf0422180f8250322040b81902d8680b0059388644d01c0645f01301903c0220b003c5f01316e2c45901315c03c5389914403b5e00ed4c03b52012d2dff34389093e2224e01292c04a4788490dfa24200e8fc03a3e00e8f40895b02256403953022545e714e01252c08943764508089330224ac0692902248c0692100e17d9205d62016d6105756c154038533ac13c0484b01211cbd04322c0fc240338800bc8002d8780ac0582987409e1b02586008c0582102207c0881301a4c004c5a01315804b5a012d5803a5201253804949012508089410225000693901a4c4048492f0104ea03d0160e6160350160c403b5c06517403c5906115403c51850d64ea35101a564069517984f80893261c129590463a40f8bb032022078088128451761535100ed3c04b4b012d1c03b4300e9080695102252c039437944f80493b0224cc0893284c1740585100e13d8604b56011c038433a00fc0483b0120dcb903302207c0881301316403c5100ed4804a4e01290803a3d022564039510125380494201a4a40692100e175560550640b4058290b00940582100ed3c03b4b00ed1c03b4300e92c03a430128ec04a3300e53c0394b0124fc0493e0124ec049370124cc0493201a4bc0692300e13c0384b00e11c038430120fc0483b0120dc048330220bc0882301a07c0681b01a05c0681300e96803a5601293804a420648f81d2320125380494201a4a40692100e17803852012128048461d00f82303200e0b80382d00f17c03c5b01316403c5700f14c03c5100ed6c03b5a00ed5804b4e012d2c04b43012d0803a4f01293803a4b00e91c03a4300e90803a3f8448f803a3d00e56c0895900e54c039510125380494b01250c049420224cc0392b00e4a8069298404a00392600e48c0392100e17c0385d00e16c038575541540385301213c0484b01211c048432280fc2203300e0bc0382d00e0ac0582900e09e0f02500e08c0382102207c08813012d6404b51012d2404b4100e94803a4201a56406951022524049410124f8049328341740585954c154058510121355204500ed7a0b35a54cd5803b5201ed3807b420168c80794e01e5080693901a4c40785a5401580784e01e108058210220780781201316c04c5300ed7a0c356820d3804a5202256c04953790538089430225080693901217c0785b53c15c0485301e13c078430160e60a03501e0840881f01e04c04b5200e97804a5a01295803a520225040894001a4a40692101e0c40782d0160a40782501608404a4b01290c0494f01252c0494701250c0692f01a48c0484f01212c0484701210c0782f01e08c0681f01a06c0681701a04c04b5b012d4c03a5e01295a0823e01256c04953022505d81400224cc0692981c4a00485f01216c0485701214c0783f01e0cc0582901e0940781f01e04c0493b0124cc0483f0120ec048370120cc0781f01e04c0393b00e4cc0383f00e0ec0383700e0cc0781f01e04c0494f01252c0494701250c0484f01212c0484701210c0681f01a06c0681701a04c04b4f012d2c04b47012d0c0484b01210c0783b01e0cc0494b01250c0484f01212c0484701210c0581f01604c04c5a81516003c528111400495b01254c0694180c5000485f01216c0485701214c0784d808130058418041000781f01e04dfe35c00ed3003a6c7dc99003a380128c008950 15 32767 6 63 11 2047 22 4194303
def cc_35_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x87870e061a0c30184090802100418283010116000c000713ca9e528aa01436284f747e80fc01e063c007800d0811a222043a2874005a406140228001 0xe97007a548a45607b1548e4482381200dcd623c3408dc4823b0308e48c2380208a096237234016560039508d80600d05400ed2c03b4300e92c07a4900e91c03a4300e90404a3f0128cc0394f00e52e2714900e51c0394300e5040493f0124ce3e12f8f44ae3a1278d448c0384b00e10c0483e0120cc048328d00ae3302370806da801300f16c03c5a00f15803b4f012d3803b4d00e97c03a5b89896403a5700e94c03a5101293c04a4300e8fc03a3b9088e403a3700e8cc03a3100e56c03953012538049430125080393b01a4e40393300e4c5c112b69c48c0385f00e16c0785900e15c0385300e1440484f01210c0383f00e0f40383b00e0e8058399040e00383700e0da3f0358c80d00383300e0c48c02f01e0ac3902701e08c1001f01e04c03b4f00ed2c03b4700ed0c04a3200e52c039430124f80493b0124cc0493200e13c0384b00e11c038430120fc0483b0120dc0483301607c0581300f17803c5a00f15803c52012d2404b4101a524069410124f80493200e1780385a00e158038520120f80483a0120d8048320220780881200ed3c03b4b00ed1c03b4300e93c03a4b00e91c03a430128fc04a3b0128dc04a3300e12c038430220ec088330120b80482b01208c0482200f17803b5f00ed6c03b5700ed4c04b4900e96804a3200e56c0395301a5240493e0124ec049330124c80385f00e16c0385700e14c058498c01222f0458b81100483f0120ec048370120cc0881f02204c03c5e00f17404b4a012d1a2525d01295403a3e00e8f40495e0125480494901a504ee04d0121140582901608407a4c0160a0058208a48fa2823201e4f80593200e4b80392d0121380484201317803c5d00e91a2b24500e8f803a3d0125780495201a5240394100e1340384a00e11a2a04589c1100582901608403a3c8955a003c60012961fc25000e8f004c5a01315804b4e7f0d3403a5e00e94804a497f890403a3900e8c40494e0125080693901a4c4ed03d0160e6230350160c5fc35c012d5003b4c7dc99004a4c1e49916324c0168f21f0382040d21a024 15 32767 6 63 11 2047 22 4194303
def cc_35_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1423a56bc41b6dead3217ea2fc05f80bd0952a249740246c509af93401ea023684018020 0xed7803b5200e97803a5201a4a40692100e1740785501e0e40783101e0b40582901e0940582100e93c03a4b00e91c03a4300e53c0394b00e50c0692f01a4ac0692701a48c0384f00e12c0384700e10c0782f01e0ac0782701e08c0681f01a06c0681701a04c03c5e00ed6803a5f00e96c03a5700e94e5124900e56c0395301a5265014872c4adb112300e17c0385d00e16c0385701e154038530161240784501e0bc0782b01e09c0782301e07c0781300f17803c5300f14803b4f00ed3803b4d00e97c04a5b8b096404a5700e94c04a5101293c04a430128fc04a3b0128e404a370128cdfa23101256c03953012538049430125080493b0124e40493301a4c5ca12b6c048c0385f01216c0785901215c038530121440484f01210c0483f3bc0f40483b0120e4048370120d4048330160c49002f01e0ac3d02701e08c1301f01e04c0493b00e4cc0383f0120ec0483700e0cc0781f01e04c03b5e012d6804b5600ed4804a5a012959c91396bc4c40692901a4840485d01e1540783d01e0e40783501e0c40782d0160a4078250160840395c92855003a4f01292c04a4700e90c0494b00e50e4b12b92448c0384f0121340484b01211c0784500e10c0782f01e0ac0782701e08c0781f01e04c03a4f01292c04a4700e90c0494b01251c0394301a4bc0692b01a49c0692300e13c0484b01211c0384301e0bc0782b01e09c0782301a07c0681b01a05c06813012d3c03b4b012d1c03b4301e53c0794b01e51c0794300e4fc0493b0124dc0393301e12c078430120ec0383371c06dad01300e93c04a4b01291c03a4301252c039437184adac12300e13c0484d01212c04847016114038430160bc0582b01609c0582301607c0581301317403b429349724c25192094003a4f01292c04a4700e90c0695191c5400494b00e50dc512b6ac48c0785d918170058519141400384f0121340484b01211c0784500e10c0782f01e0ac0782701e08c0781f01e04c03b5e00ed4804b4e012d0804a4e01290803a3e00e8f40494e0125080692901a4848f02d0160a64302501608403b4b00ed0c03a4f00e92c03a4700e90c04a3f0128cc0394b00e50c0493e0124cc0493270c4ada912300e13c0384b00e11c0483f0120cc0582f0160ac0582701608c0581f01604c069280ec0d00382400ed6805b5900ed5803b51012d3804b428a896403a5123c8e6402310125380494201a4e40693100e1780385a0161640785800e1580385200e144038500121380484200e0f80383d2340b80782a0e80980782204407807812 15 32767 6 63 11 2047 22 4194303
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_18 (Nat.sub p 576)) (cc_35_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_35_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_35_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_35_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_35_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_35_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_35_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_35_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_35_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_35_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_35_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x25049328148005a7802d2e454b922a5192495c945524924722a50914a848a172450a000b4790c12c648e632071202318c81ac664be332571db408ec1846649e384611c0208d91a46c062332471982b8cc11c640d001687170488b822c5c1100149f0c45989d22c4e1162847d1423289c2243114625ad10c24f88c1ac3093a184870c02f87c9e4300ae1804f0e24286012c340b2192690c02300525c2c0d6136a30a35984c2e80291e0f47d0792883c1280290e0d0bb0535682dad4140d40147f03a3e81c940028ee018b100c50804a04021320108000a377c5adbfc971f14b6fda4d7ec12be2969f14aefb45e7d924bec175f14acf882f7c413be4969f104a00a337bc1abd8539ed284f6015004a5bd405401286f401578ca5bcc175e328ef193f78c998024f9e12580093b77c2ebb8559dd2b4ee01500499bb4095ce496e723973919ba692dd348ee982f74c13b9c8c5d10bae714773d2d39c05c01264e61546d22fb6916dc66c0e316c7183638c181b48aee114470824384111b48a6de3516f1a4b7c0d1bc682de05d6d0ab370d69b86acdc0356d0a736a569b5284da01500495b64551958becac5b6b1b03585b1ac0d8d60606562bb50511a8090d404465629b4c0d1a06a2d034d68928344141a068ad005d654ab334d699d0b8cd35666dac3340d59529ccb15a65caa32c5099502a0092364d2ab169658b492c796463caa3164ad8c2a8c601462c9180213d89268bd35b61cb62f4d5d85248bd25b608923040917a476bfa645fc122f48cd7a0acbdb5a5edab2f40f8010968c35b461a9aec8e5186a28c25f5cdb623096d706c0b81604612bad8d416c4b8b61505a9b22d44a1184a6b2a4e594952cc9016524c8c251589b02c409118496ae451571af2b8d495c054ae02646124ab2941590d88c2475592f2ac8f918482a836c541b22a0d51504c0a80344611fa8d181466c0a326c5193228c98149480a325451d2828c091184668c15b460a9a8405118296a01344f8a8a7c5251827c9bc604dcb6274941372c89b9544dc0a2304cd246a49a239491a8264491244a29845049124a58d412c4b89625049118a48575294a09215549da0248515256a0920164609923cd811e2d88f164478aa23c051182568cb60464b6234d41192c88c12300423a2c090f34768926444892224090f34667d24f43c121f492d0b6a08595042c2e1f491d0868084140419aa20c4a0fa486820143e8a59f450d010287d12b3f4ae1fcd00fd2a87d1233ec9c9f4138f32a87aa4e3d5211ea538f52847a0543cc1f00210cf069a78239381ad1d91a0ec498760243812d9d2d80e90d870257398a61cc050e02b67194c38c0a1c04ace1298701230041f9bc090d84766d92436c121b08ccd807c6c02c0041d983160c18a060a4c305209a04acd10286812330520182500caad065560329a8194570c12566156830ab0184d40c22b861c5030d20184050c1246008372f89a17c0d0926b65d4602e8b61741b0926ae5b9242dc1212496cb42485a0242491d964090924665792b2bc91924170a94a254a492ad20152914a9292490562592794c0909649651350288a81441709648e4fb4027ca013ad509d2504b24326c0a12c52c962864c0142589592c48c920a849a5a24d2b1240f80106621c5b2352411a9108d08821c5310dad886d4c4368621a5f219b610c090434b640a4e2051e9044f08104c21a5a10d2b8f1178786a23c3491ec1a0f0d04784923c24110d2b0ec970746c83a02410d2988693c6f6b437b561bd208869386d04821a431a12d0d09586849a3402610d210ca568652ac2194e18d260c2968614ac21942179ac0bc990430be2e02610c2d0b0d80594802c25410c2b89ad444d4bc26a521352489a9044d29a269451341f09cd404d06421856129ad0945344309c220561192708c908440a82202610c210020bc3f0b81f8560fc2a0020ac278b61d3480ec98074110278a61ac590dc2206b1443549c13b5a0c629062968314ac13b420bd2d04e5382b6d015b580ad2c04e17c286b01426009c2b80209c252680ab5b08c9a02ad4c1f4920fa4107c2f02a5581b4a20da4906d2082a158174b40ba5605c2b02a0f815058008230122d8225101108802453031a8818d240d06806341010ab012d68096ac0214e01cb200817c052a8020570040f804158010260001f 10 11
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

def m_36 : Nat := 0xf0f0f0f0f0f0f0f
def s_36 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_36 : Nat := 0x107070f010f0f0f
def ep_36 : Nat := 0x808000000060800000e0000060008000e0000000000000000000001020200010000000104040001000000
theorem epk_36 : ep_36 = edgePack 0xf0f0f0f0f0f0f0f g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 7, g_30), (m_15, s_15, 5, g_15), (m_18, s_18, 5, g_18)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_30
  · exact lb_15
  · exact lb_18
theorem sub_36 : ∀ b ∈ bds_36, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 7 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xff00ff00ff00ff
def s_37 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_37 : Nat := 0x17001f007f007f
def ep_37 : Nat := 0x680060000000080000000000000000000000000006000e0008000800120010002000200014001000400040
theorem epk_37 : ep_37 = edgePack 0xff00ff00ff00ff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27), (m_17, s_17, 5, g_17), (m_25, s_25, 5, g_25)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_27
  · exact lb_17
  · exact lb_25
theorem sub_37 : ∀ b ∈ bds_37, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 7 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff0000ffff
def s_38 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_38 : Nat := 0x171f00001f7f
def ep_38 : Nat := 0x860000000000000000000000008000000600000060e00000e0800001210000010200000141000001040
theorem epk_38 : ep_38 = edgePack 0xffff0000ffff g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_21, s_21, 6, g_21), (m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25), (m_26, s_26, 5, g_26), (m_31, s_31, 5, g_31), (m_33, s_33, 5, g_33), (m_8, s_8, 4, g_8), (m_3, s_3, 4, g_3), (m_11, s_11, 4, g_11)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_23
  · exact lb_25
  · exact lb_26
  · exact lb_31
  · exact lb_33
  · exact lb_8
  · exact lb_3
  · exact lb_11
theorem sub_38 : ∀ b ∈ bds_38, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00f2d5ca07184a87aa00a802a00a60a980a6025cf97025c097025c0950a540950218f8602180830e0c083020037d0de83578c6bd0164001 0xed50406901f25c10a2d0171580b69c07a35024ad0785580729a0494a02ca300e514072880792e02491012168280ac0584e024268120a80f04c0481e0240e826120132b0039540e02e0121403668e07a4b03d2381e8ec0f46e0394b04ca500e51c0728c0393b04c9d00e4dc0726c0392f01c9580e49c072460484b024238120ec0906e0482f024158120a80904e078260241180e07c0703c0481d024a801a140098bc1935d089aa860d142e4ba082550b122812564092920493a0a89b00e1640d0920683a0a01b0125000d0801245a08a2b040d580969c0f24d029228388d4092b40d156024a48124e40d0b40c05601c2481a0e4126b80495001c280191600928003840044a201e1100f0280893403c1a01e050146b408356039a5014d180f4b40425603d2500c9180947c04a3d024ad02255809294089460249c8124c80926204930024948124840d0b4078560342501e118070720683201c1880e0c00d052068210240e80e0680702c0581503c0a0bd15c0f6b62d35703da58acd1c094b604a5a01d2b8a49580949604a4a01d2389c9180747e07a3e0251d80e8dc0946604a32034ad81a5680b2ae22156034a581a5280b28e1d14602c9f8224f80d276059370349981a4c80925e0492d01c9580e4a80724e0392602c92868490090b60485a0242b84c158090960484a0242382c1180907e0483b0241d0120dc0406c04833024178120b80905a0381f01c0f00e0764a68f2324b89123c388edc646ed914b6b8a3b304ed9226ebf12f5e895aac49d2e2468d04b438239f00ecea06e6b02f3481595c09c860463b01f1980d8c405c020260001f 14 16383 6 63 11 2047 21 2097151
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xad815a0694844b8888309221203e507c80f805d082c38539272d4de1990b32005734ae0128d2404335462107150d041a0034005c3012a00080000000 0x12541f22d3d4560969c1e9343d2287a3509292124e4249507926130b4161581c22858350b032120460a2b87b5b0f6ae1ed2c3da384a5b074ae1292c1d2383a3f09476128e81d1b87a36094661256c24ad049577e2ac1252c24a5049477828c124fc249d8493a0926e1e4d824998492f0925c124b42c2d8985a0b0ae161582c258984a0b08e161182c1f8583e0b076160dc2c1987832070560e0a82c14838270704c1208c2410838170702c0e0541caa04a68074c8165b034b03a06c070d0d41901c3003c5e706bad4d54452e88a551148a0e5541ca28993a0726c1216434248682a1104c0e0781c09048506c8b4d51581da708a4d1148a228d44cad039560728a0e4d42424868390d054220981c0f03812728ae1ed6c45ab87b4b1168e0e96c4d2d03a57074ac0e92c4d2503a470748c0e8fc1d1f03a3b0746e0e8cc3d190695b0b2ae1a52c2ca38593f0d2761a4e82c9b889360d2660e4bc1c970592d0724e0e4941c9183922070b60e1681c2bb7056070960e1281c23b40460707e0e0ec1c1d038371106c0e0cc1c13838260704a0e07c240f0381d074d8269a01d3209a60072d8125802c360686036020c915c3dad87b570f6961ed1c1d2d89a5a074ae0e9581d2589a4a0748e0e9181d1f83a3b0f4740e8dc1d1b03a33072b60e55c1ca5839470727e0e4ec3c9d039370726c0e4cc1c978392e0725a1616c2c2b8584b0b08e160fc2c1d8783a0b06e160d82c198382f0705c120b41c0f8381e070360e0641c09838120b0226804024ac0385838028129a01d32069680b2c86c491803604868220c812180c02a10044074d812980452a0596c0d2c01e5503c922e06c090d020190243016054080680e970252808a440b2b81a5403ca207924580b812160282a048501c0880c0d02ca21f134078bca8d741daa88a450b2ba0e5681cab03955072a81a4e8f09b0892e0d2440e178242e8483a1a06c120a844130381e0703a945502c9a2845a078ac0ed38451a8695a462ac165341ca5039460728a0e510449706922090b4541581c270484d09054220981c0f0381d07288904d01daa25348484b81717931ae85b550f48a0e57424ad05956072aa0e550249d231360f25c124882c2f0485d09074300d82415078260903c1207500aa03934 15 32767 6 63 11 2047 19 524287
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf663d80f507950e503901d4428f1a3026c89b026428b3a2c08909d937601d41730994e65018c2504d4004335042323c65918044081000010 0x2f9a387a470f46e1252c24a38493b0926e124ac24938584b130941611c2c230583b13074160dc2c1b0582b0b04e1206c240d048170902c1204c4c105d34a0b68c168f8351e8593e09272164c82498899300b0aa1a12ae0230583e0d07a0e0681c0b09820b46b416d582d1f06a3d0b27c124e42c9904931132601a16ac82b058450b07c1a0f41c0d03816ce8ae16d6f29ad05b570b6ac16d2f11a505b470b68c1e95c3d2385a3f0b47c1a8f44cad88957132962251c2c9f8593e0727b804f02c9d849390b26e0e4d42c998593209263784c03c95879270b0b76c1682c2b858560b097601282c23858460b056160a42c108581f0b036220682c0b858160b026165b034b05606c9a0c94c15260224702c8a0481617034285435d9a6ab4cd141cae84959072aa1254444a4889450d0b21a1242c228781e0d0241617034285134fa068e2253c44a58894711286224ec449b8684b0b08e1a10c341d858370b03e1e078340d858170d0261a04834280585c0d0a13916a6a2b4c3560729a125241ca28494111272224d43424868390b06a1e07834090585c0d0a128d2e49a38894b1128e224fc449d88937112661a12c2c238683b0b06e1a0cc2c0f8781e0d0361605c3409868128e68e1252c24a38493b0926e1a12c2c238683b0b06e1207c240d848170902616170342845347072960e51c1c9d839370d0961611c341d858370703e0e0781c0d83817070260e04aaa2b88a5b114ae2292c45238695b0b2ae1a52c2ca3859350b25e1e4b83495859270d2461a48a902b4f0549608d2011024174602c0704d10090340f03854074d81298210b6049687a2c812580343405864098bd00d75e9aa87a5d0f4aa1e91424ac84949092541e4981c2a8584513074160d82c0c84811 14 16383 6 63 11 2047 19 524287
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x97032135eb6398f7300e409c4135cb651a9db53a025c64b80970116622c044068800f8619d5308c34b46800b081600203040008000a1814000490002 0x5b5c7f35a7e35606a3e06a3d0393d0493903935049310685a0785605845068290682107b5b8435709a5b09a5707a3f09a3b09a3707a330695b0695a0595783156059450593f0693b0693a0593758136069330592f0992e0692b0592706923069220685b0685a0685780056058450683f0683b0683a068377d036068330682f0482e0682b0382a0682703826068230482205b5507a5907a4507a3d07a35791550393d049390393504931058550782a058260581e2101204b5c2001003b481f01005c6c03c6803c647a460794587836c0394c049400586c068601e01005b4e07a4d05a4507a350494904941058550584e0684d0682a078260481e0481205c5b7b45a05c5705c5605b4e07a5b07a5705a4f07a4d05a4b05a4705a4505a4307a350995b771570594f0394d0594b04949059470394505943049410792f0792b07927079230585b7605a0585705856058390582f0582b0782a0582705826058230581f0581e0581b05817058131d0127426c6e264712546d2440586c068607235d6e355713450395d0495903955049510894505855058450581e088120395c049500585c6f45a6e4566d3560394d0494903945049410893505845058350581e0881273457702566c2460895b089570894b0894704929039250585b058570584b0584705839058250581f0581e0581b05817058130881206968059640786c0686807864068606a45707b5707b4709a5b08a5709a4b08a4707a3b07a370695b0695a05957079560694b0694a05947079460593d05937059350592f0692b0692a0592707926069230685b0685a06857078560684b0684a06847078460583705836058350682f0482e0682b0382a0682703826068230482205b6c6436805b64683606113c5f130068680586407b5505a556424a6624606a3a0392d049290392504921058555a04a0584607b456425a6325605a4506a3a0392d0492903925049215d05a05856058456134707a4707a370394b039470393b039370392b039270584b058470583b058370582b058270381b03817038130685805854 15 32767 6 63 11 2047 20 1048575
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x87010c09f29be40761aea09b67b0996082c101704ae005c00aa395402a414e1a70b0c2798402f845d08a45896d12022400364838d07000e000070000 0x395c049509e34b9d3470494b039470493b03937049330784b078470783f0783b07837078330481f0381b078190381704813048119b3470494b039470493b039370684b068470683b068370481f0381b03817048130395c04950993470494b039470493b039370584b058470583b058370481f0381b05819038170481304811a945704a5b03a5704a4b03a4703a35a6156a31549f1469c1440492e0785b078570784b078470482f0382b07829038270482304821068199a018058159801405844965680695805954079449505c068588f054068509204406b4e9324d8f245922350394d04949039450494109939068390682a5c0260981e0681205c589034a8f34606a3e06a3d0393d049390393504931058550684a07846068290682107b4b9434709a4b09a4707a3f09a3b09a3707a33059550694b0694a05947761460593f0693b0693a059375b136069330592f0992e0692b059270692306922058550684b0684a06847910460683f0683b0683a068378e036068330682f0482e0682b0382a0682703826068230482205b4607a5507a4d07a4507a390394d04949039450494189135058350782a058260581e2601203b5c2501004b482401003c6c05c6803c648b4608a4588936c0396c049600584c068402301005c5e05b5f8c35d05b5705b5505a5f07a5d05a5b05a5705a5505a5307a4507a3b07a370595f0395d0595b04959059570395505953049510993b881370792f0792b0792707923058490583b8303a05837058360582f0582b0782a0582705826058230581f0581e0581b058170581322012058448646c0696805964079548506c068687e064068608105405c5e07a5d05a5507a4504959049510585e0685d058350682a078260481e0481206c5e8225d7e255812450395d04959039550495109949068490682a590260981e06812 15 32767 6 63 11 2047 20 1048575
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x850cddb5ba035486a80c93192032405e98bd01780ab105600ab0536826c044a48708dec0fb11f0036206c00d02131c26004810453088010041c1000e 0x4a6803a640896c049680896404960be45708b5708b4704a5b04a5a03a5708a5604a4b04a4a03a4708a4603a3d03a3703a350495b0495a04957089560494b0494a04947089460393703936039350985b078570984b078470783b078370482f0482d0382b0382707825048230481f0481d0481b068190481705815048130481103b6cb836803b64bc3600496803964af03cad03008b5503a55b824aba24604a3a03955b214a039460582d06829058250682108b45b825ab725603a4504a3ab515a03956039450582d06829058250682109820b534a03b4603a3e04a3d039550494ab41460393e0493d0383e038390383206831098300481d0581509820b235a03b5603a3e04a3d0495ab1156039450393e0493d0383e038390383206831098300481d05815af34705a4b05a4705a3b05a3707947079370492f059270384b038470383b038370382b03827038230381b038170495803954ad34708a4708a370394b0994a03947039460393b0993a03937039360392b039270684b068470683b068370482b068270381f0681d038170381503813bb45703b5bb935a03b5703b5603b4bb634a03b4703b4608a5708a4703a3f03a3e04a3d0395bb315a03957039560394bb014a03947039460392b03929039210985b078570984b078470383f0383e0583dae03c0383b038390383703835038330383206831ac0300782b078270381f0781d0381b03817038150381303a6c04a60aa16ca1164a7154a01449b018990140395c04950a835da1355a73450495904949039450585d068590585506851078490784507819048110395c04950a534fa43470494b03947049430493b039370784f0784b07847078430783b078370481f0381b07819038170481304811049500395c04950a245aa1456a03560494904939039350584d06849058450684107839078350781904811 15 32767 6 63 11 2047 20 1048575
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb101543aa8054c1a31b1ab2167b7ad6e82dd01a84b1cd6380c7017272e405c02ab34ff61c0f319a36b46c00c06180030004860900108621002a60015 0x4b4edf24ddb245de235049390492ab41260584d06849058450684109839098190481103c58dc34adb34604a3e04a3d039550494a0894604929049210583d06839058350683108b4be034703a5504a4b04a4a03a47ca24603a3f04a3b04a3a03a37b323604a33039550494b0494a04947dd1460493f0493b0493a04937da136049330984b098470883f0983b09837088330482f0382b098290382704823048210481f0481d0481b068190481705815048130481103b4608a5508a4d08a4508a39039350892a039260584d06849058450684178035038192a01103c5e03b5fd835d03b5703b5503a5f08a5d03a5b03a5703a5503a5308a4508a3b08a37039490393bd313a03937039360392f0392b0892a0392703926039230385f0585d0385b03859038570385503853068510983b770370882f0882b08827088230381f0381b0381903817038132901103944d646c04a6803a6408a54d516c04968ce16404960d115403c5e08a5d03a5508a450395e0495d039350492a089260385906851068190481104c5ed225dce255d1245049490492ab11260585d06859058550685109849098190481103b5ccf35ace35604a3e04a3d0495a089560394504929049210583d06839058350683108b5bd435704a5b04a5a03a57d325603a4503a3f04a3b04a3a03a37b023604a330495b0495a04957d0156039450493f0493b0493a04937cd136049330985b098570883f0983b09837088330482f0382b098290382704823048210481f0481d0481b068190481705815048130481103b5508a5908a4508a3d08a35039550892a039268a0550583d068390583506831038192801103b4e08a4d03a4508a35039550394e0494d0492a089260384906841068190481103c5bcb45a03c5703c5603b4e08a5b08a5703a4f08a4d03a4b03a4703a4503a4308a350395bca15a0395703956039390392f0392b0892a0392703926039230985b880570384f0584d0384b03849038470384503843068410882f0882b08827088230381f0381b03819038170381327011c826cc2264c5254c12440396c04960c635dc2355c534503955039450585d0685905855068510784503819078110395c0585c06850c345ac2456c135603945039350584d068490584506841078350381907811c7457c4256c02460395b039570394b0394703939039250785b078570784b0784706829058250381f0381b03819038170381307811 15 32767 6 63 11 2047 20 1048575
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00750fa81d40ea07016e29700b805c029934c0a01d0028014009a1cd02681244843c201e8ae4472034158082a61208900012000 0x362e3fc171fc0a0fc45c7d9ae3e8570132a00585c83a2f418d7a0a4bd0425d818af00e574072b80495901caac00548092a2049507e82f0161740b0b80685902c2abe41480d0a2068507b9a4bd8979ea4a4ef2457592200e574072aa0585d02c2abcc9381126a0783578a2c3c0db1de6a80394d01ca28161340b08aed3497612f3ac9101128a0892503c2281e094114b804a5001caa022511d226804a580452a022910072b80795c034a80161500f088e6034034ac01e5500f2880585c86a2dc3116a108aef84567a1ab3c8969dc4aeea256700ad82255c1129e0394d740a58125241128e03945738a18125041126a0892b04493a5016c0f0ae0784f02c26b9412c0d0920784702c22b9010c0d0820783503c1581e09c0f03e0881b03c0b8ac04c07288e25680252c00e95011488e115c024ac36c550092a0de144 13 8191 6 63 11 2047 21 2097151
def cc_38_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x870600780020008001dc97701c856e11b8069159443f98fc03c0cc8a2438843153054014044c10c1c2820808200080014305001400014000 0x7d9ae3c51b20c6b92026c044b647c5800f0d91e0608e1a746c97a344a4ef2357591a00e574072aa0585d02c2a8229b0094c003964044aa4604d0094d008a640452a00e5b00f2d80696002c3201e1522a0680696803cb201e5500b0d92235f909aec74d5df06ab193458811d3b88ddd446c0895f01caec5c56c092b20895701caac5854c092a2089456a09d8224dc112560892703c2f816176280b60685903c2b816156260a60685103c22a100ec0f06e0782b03c1381e07c110360781716809c449781128a0784501cae812564072aa04951044a28161740d0b2058550342881e116206ad0f256044ad82255c092520392503c2d81e15c0d0520582503c0f81e06c0f02e0781383ab23dd191da4c9073557892ab885640727a0493901c9a8124c52c0b20583d0341c8160d40d063024587e22c41d161e06d90b26c044b64285800f0d909060810a83f0142022a0fb0500262e3fc171f40a10245c809ae00e571fc0b809850 14 16383 6 63 11 2047 21 2097151
def cc_38_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa0fb0ba0fd00e806f17781b81d61e90b481905c21e006f837c0bc0dc0aa8f540aa050168013c1981a890f1440e1a18130080001 0x130913e15c024a85089b0094c003964a08aa5005127e0313d014026b64ed1b2746d80395c9b8a84e0570094d13726401cb60261600b0a806d6c9a8ac4d0552640d00586404cac4a01525c02806850034280261225c0b806850990b601a5800b0c931054980224bc0b25a04806d6c95a364a8db00b0b9270509402e01a5a24e2c80586cad12fd64976a84b74d2577c12ad1894e3248af4235a18af80e576782b6049599c8ab80e5566c2a60495163897af84ad7624ea91239982f816176580b6068599482b8161564c0a606851398179a80acce04e550232080f8e406c6402e2f01301ca68125240728a049410449a8161340d092058450342081e0d5e468d24246044a582251c092520392503c2581e11c0d0520582503c0f81e06c0f02e07813831b2470d51d8469063467811a80e5340929203945024a0b584e40b09a0684902c2281a1050c0730135c 13 8191 6 63 11 2047 21 2097151
def cc_38_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc126a9461484210751d0741d0741d074158541415014050140320a22805508c1100400 0xac13441499236488f62348292b55c954072ba0495901caa8125440b0ba0685902c2a81a146984a80395c024a80161700d0a15836cab932558952aa4895346ca91b6414972964a15116ca80b053c1b29c0c14c25ca59b2468d51ea6890426ca5094524492900514702404cac00e55009ad94216801cb2514162880a93815404c2c4f8050092a004950 10 1023 4 15 11 2047 21 2097151
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_10 (Nat.sub p 320)) (cc_38_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_38_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_38_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x9325f9325daab6caaa64aaa54aaa449325ba746ca736ca716ca7160a706ca706093257a625ca3b64a3928a3924a3828a382493253a2058a20549315f9ea6c9e9549e9449e8189f15c9e8149315b9d46c9d36c931579c15c9ba64931539a1589a1549305f9696c96854968449682c9705c968249305b9546c9536c930579405c939649305300b479224600a4b89b5f89b5d8f26c8f1608f06089b578d34e8d25e8d25289b458c1348995b899538a8348985b8985300a4788a5e87b5687a5600a3b7245b7245a84a6c8496084860724577cc5e7cb5e7ca5e7ca5d7c95e80c5c80b5c7c9527f05c7f0507c85e7d45c7d35c7d15c7c852724567ab497aa5e7aa527235679a4e7225a77c5877b6c77b547225775b4975a5e75a4472256749347214b72143730347204b7204300a3770d687095c6d3476f24d6f2356d1466db4a6db466d1360094b6c35d009476ac6c6a96c66b5766a5668a5d68a45669566735a67356669360093b6545a6515a009376426c6045762b5d62b456025660c5a60c5660b56602460092f5f4570092b5e360564575d2465635a5ba5a5ba565634a5a34a5a1465615a58b5a589565614a57b475603c56b4756030009275516c4c45753b5d53b454c1565234f523474c1545045a50456503564c1464eb4b4eb474c1444db474c0184cb474c014009234ad684a85c473474924d492354704647b4a47b46470360084b4435d44c6044c5844b6c441370084742c6c4286c3eb573e95640a5d40a453e8563f35a3f3563e8360083b3b45a3c4603c4583c36c3b1573b05a008373a26c3645738b5d38b453625636c5a36c5636b56362460082f354570082b343602c457332462c35a31a5a31a562c34a30b472c13c2fb472c1302e34a2e0462c05a2cb5a2c8562c04a008272b06c2245729b5d29b45220562834f28347220542645a26456263562204624b4b24b472204423b472202c22b4722024008232116c1e4572035d1e1561ec5a1ec561e1460081f1d06c1a4571c35d1a0561ac5a1ac561a0460081b19457008171806c014571706c013571605c013471535d012561445a0124611b5d123481225c11936011560f45a0fb480fa5c0f156011460e05c0db47011240a35d0a3450a25d0a2450a1360a036010560645a06456063560624d0623506156060560104601b5a04b5c01b5601b4a0345801b4601a5601a4601036008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 347 bds_38 (dagTraceF m_38 s_38 8 f_38) (cur_38 0) s_38 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 256 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_8 : treeBlockF 256 288 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_9 : treeBlockF 288 320 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_10 : treeBlockF 320 347 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nj_38_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_7 (fun _ h1 h2 => treeBlockF_at nb_38_8 h1 h2)
theorem nj_38_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_8 (fun _ h1 h2 => treeBlockF_at nb_38_9 h1 h2)
theorem nj_38_10 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := block_join nj_38_9 (fun _ h1 h2 => treeBlockF_at nb_38_10 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 347 (dagTraceF m_38 s_38 8 f_38) cur_38) i = true := nj_38_10
theorem lb_38 : LowerBin m_38 s_38 g_38 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffff0000ffff0000
def s_39 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_39 : Nat := 0x11170000117f0000
def ep_39 : Nat := 0x680000000000000000000000060000006e0000000600000008000011120000112000001114000011400000
theorem epk_39 : ep_39 = edgePack 0xffff0000ffff0000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_27
  · exact lb_22
  · exact lb_24
theorem sub_39 : ∀ b ∈ bds_39, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := fun _ => []
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 7 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xffffffff
def s_40 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_40 : Nat := 0x117f1f7f
def ep_40 : Nat := 0xe0000000000006e00600000000000080e0800000000112010200000000011401040
theorem epk_40 : ep_40 = edgePack 0xffffffff g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 5, g_31), (m_8, s_8, 4, g_8), (m_32, s_32, 5, g_32)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_31
  · exact lb_8
  · exact lb_32
theorem sub_40 : ∀ b ∈ bds_40, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x1e0f074783c0e07036374b85c2e170a9542a15091c8241209040a01008034c3801 0x306815134a9a261152e4696138a09a40d71e6a0d14c60a22c4d0e8b0645020ae0c5504269b34fd1a5e4d1e6687214f88a5b851d4286913f409d944dc2266001f 9 511 4 15 11 2047 17 131071
def f_40 : Nat → Nat × Nat := unpackForestF 0xb4f0b4b0b47a454a234a138ab44a1340b43094f094b7b5c7b500947594c594459340943093f093b345834500937115c115411340933001f 5 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 28 bds_40 (dagTraceF m_40 s_40 6 f_40) (cur_40 0) s_40 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40 : treeBlockF 0 28 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 28 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 28 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := fun _ h1 h2 => treeBlockF_at nb_40 h1 h2
theorem lb_40 : LowerBin m_40 s_40 g_40 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xffffffff00000000
def s_41 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_41 : Nat := 0x1117171f00000000
def ep_41 : Nat := 0x6080000000000060008000000000006060e0000000011121210000000001114141000000000
theorem epk_41 : ep_41 = edgePack 0xffffffff00000000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 7, g_30), (m_29, s_29, 5, g_29), (m_28, s_28, 5, g_28)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_30
  · exact lb_29
  · exact lb_28
theorem sub_41 : ∀ b ∈ bds_41, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := fun _ => []
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 7 f_41) (cur_41 0) s_41 7 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 7 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def g_42 : Nat := 0x1117171f117f1f7f
def ep_42 : Nat := 0x6808600000060800000e0000060008006e00600006060e00080e0811121210112010201114141011401040
theorem epk_42 : ep_42 = edgePack fullMask g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_34, s_34, 9, g_34), (m_35, s_35, 9, g_35), (m_38, s_38, 9, g_38), (m_37, s_37, 8, g_37), (m_36, s_36, 8, g_36), (m_41, s_41, 8, g_41), (m_39, s_39, 8, g_39), (m_40, s_40, 7, g_40), (m_27, s_27, 7, g_27), (m_30, s_30, 7, g_30)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_34
  · exact lb_35
  · exact lb_38
  · exact lb_37
  · exact lb_36
  · exact lb_41
  · exact lb_39
  · exact lb_40
  · exact lb_27
  · exact lb_30
theorem sub_42 : ∀ b ∈ bds_42, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x11215cb0e8009a001 0x1f4f3e9a7d2d3a51f473e8c7d14f279e4e3c9a78fcf1f263d4a851501227a44b488e910ce1f9c3b387270dce19ac31985ef0b5615ac29984ef095611ac213c7e98ed31c9e374c6718c5a979d2b3a4ed48d21fa43b486e90ce2179c2b384eb08da0fac1b682eb04cfa79f4b3e8e7d0df27ce4e4c969929323a6467c86f908f1f9e3e5c7b1509627bc4e4896911d621ac42387670e8e1c9c37386c70cd6189c27384c7094f1fa63b3c6e68cc8994c3f487690dd619882f3856709d611803f 13 8191 6 63 10 1023 15 32767
def f_42 : Nat → Nat × Nat := unpackForestF 0xc674ca1783f 1 10
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 fullMask g_42 ep_42 4 bds_42 (dagTraceF fullMask rootStock 10 f_42) (cur_42 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42 : treeBlockF 0 4 (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 4 (dagTraceF fullMask rootStock 10 f_42) cur_42) = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 4 → (dagCheckNodeV4 fullMask g_42 ep_42 bds_42 4 (dagTraceF fullMask rootStock 10 f_42) cur_42) i = true := fun _ h1 h2 => treeBlockF_at nb_42 h1 h2
theorem lb_42 : LowerBin fullMask rootStock g_42 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def wg : List Gate := [⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 4001423488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241376 * 2 ^ 32 + 4001423488)) (12 - 1) := by
  rw [show canon fullMask (4008241376 * 2 ^ 32 + 4001423488) = g_42 by decide]
  exact lb_42

end PEqualNP.Outside.L_meta_86889

theorem PEqualNP.Outside.L_meta_86889 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 4001423488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 4001423488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86889.table2_from_lowerBin (4008241376 * 2 ^ 32 + 4001423488) 12 PEqualNP.Outside.L_meta_86889.root_lb PEqualNP.Outside.L_meta_86889.wg 17 rfl PEqualNP.Outside.L_meta_86889.wfits PEqualNP.Outside.L_meta_86889.weval
