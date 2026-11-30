import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92323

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

def m_0 : Nat := 0x222200002222
def s_0 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_0 : Nat := 0x200000222
def ep_0 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x222200002222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a00000a0a
def s_1 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_1 : Nat := 0x20000020a
def ep_1 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a00000a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa000000aa
def s_2 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_2 : Nat := 0x20000002a
def ep_2 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa000000aa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x22222222
def s_3 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_3 : Nat := 0x20222
def ep_3 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x22222222 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x44444444
def s_4 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_4 : Nat := 0x40444
def ep_4 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x44444444 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x4444444400000000
def s_5 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_5 : Nat := 0x4044400000000
def ep_5 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x4444444400000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x5050505000000000
def s_6 : List Nat := [0x1010101000000000, 0x50005000000000, 0x505000000000]
def g_6 : Nat := 0x10105000000000
def ep_6 : Nat := 0x1040000000000010004000000000000000000000000000101000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x5050505000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x5050505000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x5500550000000000
def s_7 : List Nat := [0x1100110000000000, 0x500050000000000, 0x550000000000]
def g_7 : Nat := 0x100150000000000
def ep_7 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x5500550000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x5500550000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf000f0
def s_8 : List Nat := [0x500050, 0x300030, 0xf0]
def g_8 : Nat := 0x100070
def ep_8 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_8 : ep_8 = edgePack 0xf000f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xf000f00
def s_9 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_9 : Nat := 0x1000700
def ep_9 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_9 : ep_9 = edgePack 0xf000f00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xaaaa
def s_10 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_10 : Nat := 0x22a
def ep_10 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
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

def m_11 : Nat := 0x5555000000000000
def s_11 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_11 : Nat := 0x115000000000000
def ep_11 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x5555000000000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0x5555000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_12 : Nat := 0xcccc
def s_12 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_12 : Nat := 0x44c
def ep_12 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_12 : ep_12 = edgePack 0xcccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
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

def m_13 : Nat := 0x3333000000000000
def s_13 : List Nat := [0x1111000000000000, 0x303000000000000, 0x33000000000000]
def g_13 : Nat := 0x113000000000000
def ep_13 : Nat := 0x12000000000000010200000000000000000000000000000110000000000000
theorem epk_13 : ep_13 = edgePack 0x3333000000000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0x3333000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xf0f0
def s_14 : List Nat := [0x5050, 0x3030, 0xf0]
def g_14 : Nat := 0x1070
def ep_14 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_14 : ep_14 = edgePack 0xf0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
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

def m_15 : Nat := 0xf0f000000000000
def s_15 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_15 : Nat := 0x107000000000000
def ep_15 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_15 : ep_15 = edgePack 0xf0f000000000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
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

def m_16 : Nat := 0xff00
def s_16 : List Nat := [0x5500, 0x3300, 0xf00]
def g_16 : Nat := 0x1700
def ep_16 : Nat := 0x60000000000000012000000000000001400
theorem epk_16 : ep_16 = edgePack 0xff00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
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

def m_17 : Nat := 0xff000000000000
def s_17 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_17 : Nat := 0x17000000000000
def ep_17 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_17 : ep_17 = edgePack 0xff000000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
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

def m_18 : Nat := 0x2222222222222222
def s_18 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_18 : Nat := 0x2000200020222
def ep_18 : Nat := 0x22000000000000002200002000200020020000200020002020000000000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x2222222222222222 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xa0a0a0a0a0a0a0a
def s_19 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_19 : Nat := 0x20002000a020a
def ep_19 : Nat := 0x80208000000000000020000020002000a0008000000000000000000020002000002000000000000000000
theorem epk_19 : ep_19 = edgePack 0xa0a0a0a0a0a0a0a g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_19 : ∀ b ∈ bds_19, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x5050505050505050
def s_20 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_20 : Nat := 0x10105010101050
def ep_20 : Nat := 0x1000000000001040000000400010004000000040000000000000000000101000101010000000000000000000
theorem epk_20 : ep_20 = edgePack 0x5050505050505050 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x3030303030303030
def s_21 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_21 : Nat := 0x10101010101030
def ep_21 : Nat := 0x1000002000001000000000200010000000000020000000000000000000000000000000000010101010101000
theorem epk_21 : ep_21 = edgePack 0x3030303030303030 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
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

def m_22 : Nat := 0xaa00aa00aa00aa
def s_22 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_22 : Nat := 0x20002000a002a
def ep_22 : Nat := 0x800280000000000000020000000000000000000020002000a000800020002000000200000000000000000
theorem epk_22 : ep_22 = edgePack 0xaa00aa00aa00aa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x5500550055005500
def s_23 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_23 : Nat := 0x100150011001500
def ep_23 : Nat := 0x1000000000001400000004000000000000000000010004000000040001001000110010000000000000000000
theorem epk_23 : ep_23 = edgePack 0x5500550055005500 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x3300330033003300
def s_24 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_24 : Nat := 0x100110011001300
def ep_24 : Nat := 0x1000020000001000000002000000000000000000010000000000020000000000000000000100110011001000
theorem epk_24 : ep_24 = edgePack 0x3300330033003300 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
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

def m_25 : Nat := 0xf000f000f000f0
def s_25 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_25 : Nat := 0x10005000100070
def ep_25 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_25 : ep_25 = edgePack 0xf000f000f000f0 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_25 : ∀ b ∈ bds_25, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf000f000f000f00
def s_26 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_26 : Nat := 0x100050001000700
def ep_26 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_26 : ep_26 = edgePack 0xf000f000f000f00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xaaaa0000aaaa
def s_27 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_27 : Nat := 0x20000022a
def ep_27 : Nat := 0x22800000000000000000000000200000028000000020000020800000002000002200000000000000000
theorem epk_27 : ep_27 = edgePack 0xaaaa0000aaaa g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_10, s_10, 4, g_10)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_10
theorem sub_27 : ∀ b ∈ bds_27, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_27_1 (Nat.sub p 32)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_28 : Nat := 0x5555000055550000
def s_28 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_28 : Nat := 0x115000011150000
def ep_28 : Nat := 0x1000000000000000000000000014000000040000010400000004000001100000111000000000000000000000
theorem epk_28 : ep_28 = edgePack 0x5555000055550000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_11
theorem sub_28 : ∀ b ∈ bds_28, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x333300003333
def s_29 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_29 : Nat := 0x111300001333
def ep_29 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_29 : ep_29 = edgePack 0x333300003333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_29 : ∀ b ∈ bds_29, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcccc0000cccc
def s_30 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_30 : Nat := 0x4440000044c
def ep_30 : Nat := 0x800000000000000000000004000000048000004000000040800000000000000000000044400000440
theorem epk_30 : ep_30 = edgePack 0xcccc0000cccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_30 : ∀ b ∈ bds_30, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x3333000033330000
def s_31 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_31 : Nat := 0x113000011130000
def ep_31 : Nat := 0x1000000000000000000000000012000000020000010200000002000000000000000000000110000011100000
theorem epk_31 : ep_31 = edgePack 0x3333000033330000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_31 : ∀ b ∈ bds_31, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f00000f0f
def s_32 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_32 : Nat := 0x5070000070f
def ep_32 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_32 : ep_32 = edgePack 0xf0f00000f0f g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 4 f_32) (cur_32 0) s_32 4 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 4 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f00000f0f0
def s_33 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_33 : Nat := 0x105000001070
def ep_33 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_33 : ep_33 = edgePack 0xf0f00000f0f0 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f00000f0f0000
def s_34 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_34 : Nat := 0x1070000010f0000
def ep_34 : Nat := 0x80000000000000000000000060000000e0000000000000000000001020000010000000104000001000000
theorem epk_34 : ep_34 = edgePack 0xf0f00000f0f0000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff000000ff
def s_35 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_35 : Nat := 0x570000007f
def ep_35 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000005400000040
theorem epk_35 : ep_35 = edgePack 0xff000000ff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_35 : ∀ b ∈ bds_35, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff000000ff00
def s_36 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_36 : Nat := 0x150000001700
def ep_36 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_36 : ep_36 = edgePack 0xff000000ff00 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_36 : ∀ b ∈ bds_36, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xff000000ff0000
def s_37 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_37 : Nat := 0x170000001f0000
def ep_37 : Nat := 0x800000000000000000000000000000000000000060000000e000000120000001000000014000000100000
theorem epk_37 : ep_37 = edgePack 0xff000000ff0000 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 4, g_17)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_37 : ∀ b ∈ bds_37, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xaaaaaaaa
def s_38 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_38 : Nat := 0xa022a
def ep_38 : Nat := 0x22000000000000a002800000000000a020800000000000002200000000000000000
theorem epk_38 : ep_38 = edgePack 0xaaaaaaaa g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_10, s_10, 4, g_10)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_10
theorem sub_38 : ∀ b ∈ bds_38, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0x5555555500000000
def s_39 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_39 : Nat := 0x115155500000000
def ep_39 : Nat := 0x1440000000000014004000000000010404000000000001101000000000000000000000000000
theorem epk_39 : ep_39 = edgePack 0x5555555500000000 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7), (m_11, s_11, 4, g_11)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_7
  · exact lb_11
theorem sub_39 : ∀ b ∈ bds_39, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_39_1 (Nat.sub p 32)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 43 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 43 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 43 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 43 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 43 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 43 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := nj_39_1
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x33333333
def s_40 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_40 : Nat := 0x11131333
def ep_40 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_40 : ep_40 = edgePack 0x33333333 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_40 : ∀ b ∈ bds_40, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := fun _ => []
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xcccccccc
def s_41 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_41 : Nat := 0xc044c
def ep_41 : Nat := 0x44000000000000c004800000000000c040800000000000000000000000000000440
theorem epk_41 : ep_41 = edgePack 0xcccccccc g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_12, s_12, 4, g_12)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_12
theorem sub_41 : ∀ b ∈ bds_41, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := fun _ => []
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 4 f_41) (cur_41 0) s_41 4 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 4 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0x3333333300000000
def s_42 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_42 : Nat := 0x113111300000000
def ep_42 : Nat := 0x1000000000000012000200000000010200020000000000000000000000000110111000000000
theorem epk_42 : ep_42 = edgePack 0x3333333300000000 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 4, g_13)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_42 : ∀ b ∈ bds_42, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := fun _ => []
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 4 f_42) (cur_42 0) s_42 4 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 4 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xcccccccc00000000
def s_43 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_43 : Nat := 0x4044400000000
def ep_43 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_43 : ep_43 = edgePack 0xcccccccc00000000 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_43 : ∀ b ∈ bds_43, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := fun _ => []
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 4 f_43) (cur_43 0) s_43 4 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 4 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0xf0f0f0f
def s_44 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_44 : Nat := 0x10f070f
def ep_44 : Nat := 0x60000000000000e0008000000000000000000000000010002000000000001000400
theorem epk_44 : ep_44 = edgePack 0xf0f0f0f g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_44 : ∀ b ∈ bds_44, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := fun _ => []
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 4 f_44) (cur_44 0) s_44 4 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 4 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xf0f0f0f0
def s_45 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_45 : Nat := 0x10101070
def ep_45 : Nat := 0x600000000000000060000000000000000000000000101010200000000010101040
theorem epk_45 : ep_45 = edgePack 0xf0f0f0f0 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8), (m_14, s_14, 4, g_14)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_14
theorem sub_45 : ∀ b ∈ bds_45, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_45 : Nat → List (Nat × Nat) := fun _ => []
def f_45 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 0 bds_45 (dagTraceF m_45 s_45 4 f_45) (cur_45 0) s_45 4 = true := by decide +kernel
theorem nc_45 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_45 g_45 ep_45 bds_45 0 (dagTraceF m_45 s_45 4 f_45) cur_45 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_45 : LowerBin m_45 s_45 g_45 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0xf0f0f0f00000000
def s_46 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_46 : Nat := 0x107050700000000
def ep_46 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_46 : ep_46 = edgePack 0xf0f0f0f00000000 g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_46 : ∀ b ∈ bds_46, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_46 : Nat → List (Nat × Nat) := fun _ => []
def f_46 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 0 bds_46 (dagTraceF m_46 s_46 4 f_46) (cur_46 0) s_46 4 = true := by decide +kernel
theorem nc_46 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_46 g_46 ep_46 bds_46 0 (dagTraceF m_46 s_46 4 f_46) cur_46 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_46 : LowerBin m_46 s_46 g_46 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0xf0f0f0f000000000
def s_47 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_47 : Nat := 0x10105000000000
def ep_47 : Nat := 0x1040000000000010004000000000000000000000000000101000000000000010105000000000
theorem epk_47 : ep_47 = edgePack 0xf0f0f0f000000000 g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_47 : ∀ b ∈ bds_47, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_47 : Nat → List (Nat × Nat) := fun _ => []
def f_47 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 0 bds_47 (dagTraceF m_47 s_47 4 f_47) (cur_47 0) s_47 4 = true := by decide +kernel
theorem nc_47 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_47 g_47 ep_47 bds_47 0 (dagTraceF m_47 s_47 4 f_47) cur_47 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_47 : LowerBin m_47 s_47 g_47 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xff00ff
def s_48 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_48 : Nat := 0x1f007f
def ep_48 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_48 : ep_48 = edgePack 0xff00ff g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_48 : ∀ b ∈ bds_48, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 4 f_48) (cur_48 0) s_48 4 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 4 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xff00ff00
def s_49 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_49 : Nat := 0x11001700
def ep_49 : Nat := 0x6000000000000000000000000000000060000000000110012000000000011001400
theorem epk_49 : ep_49 = edgePack 0xff00ff00 g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_16, s_16, 4, g_16)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_9
  · exact lb_16
theorem sub_49 : ∀ b ∈ bds_49, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := fun _ => []
def f_49 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 0 bds_49 (dagTraceF m_49 s_49 4 f_49) (cur_49 0) s_49 4 = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_49 g_49 ep_49 bds_49 0 (dagTraceF m_49 s_49 4 f_49) cur_49 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_49 : LowerBin m_49 s_49 g_49 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xff00ff00000000
def s_50 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_50 : Nat := 0x17005700000000
def ep_50 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_50 : ep_50 = edgePack 0xff00ff00000000 g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 4, g_17)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_50 : ∀ b ∈ bds_50, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_50 : Nat → List (Nat × Nat) := fun _ => []
def f_50 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 0 bds_50 (dagTraceF m_50 s_50 4 f_50) (cur_50 0) s_50 4 = true := by decide +kernel
theorem nc_50 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_50 g_50 ep_50 bds_50 0 (dagTraceF m_50 s_50 4 f_50) cur_50 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_50 : LowerBin m_50 s_50 g_50 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xff00ff0000000000
def s_51 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_51 : Nat := 0x100150000000000
def ep_51 : Nat := 0x1400000000000000000000000000010004000000000001001000000000000100150000000000
theorem epk_51 : ep_51 = edgePack 0xff00ff0000000000 g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_51 : ∀ b ∈ bds_51, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_51 : Nat → List (Nat × Nat) := fun _ => []
def f_51 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 0 bds_51 (dagTraceF m_51 s_51 4 f_51) (cur_51 0) s_51 4 = true := by decide +kernel
theorem nc_51 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_51 g_51 ep_51 bds_51 0 (dagTraceF m_51 s_51 4 f_51) cur_51 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_51 : LowerBin m_51 s_51 g_51 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0xffff
def s_52 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_52 : Nat := 0x177f
def ep_52 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_52 : ep_52 = edgePack 0xffff g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_14, s_14, 4, g_14), (m_16, s_16, 4, g_16)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_14
  · exact lb_16
theorem sub_52 : ∀ b ∈ bds_52, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_52_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_52_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_52 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_52_1 (Nat.sub p 32)) (cc_52_0 p) (Nat.blt p 32)
def f_52 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 43 bds_52 (dagTraceF m_52 s_52 6 f_52) (cur_52 0) s_52 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_0 : treeBlockF 0 32 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_1 : treeBlockF 32 43 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) = true := by decide +kernel
theorem nj_52_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_52_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_52_1 h1 h2)
theorem nc_52 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) i = true := nj_52_1
theorem lb_52 : LowerBin m_52 s_52 g_52 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0xffff00000000
def s_53 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_53 : Nat := 0x155700000000
def ep_53 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_53 : ep_53 = edgePack 0xffff00000000 g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_53 : KnownBin bds_53 := by intro b hb; simp [bds_53] at hb
theorem sub_53 : ∀ b ∈ bds_53, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_53] at hb
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_53] at hb
def cc_53_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_53_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_53_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_53 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_53_2 (Nat.sub p 64)) (cc_53_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_53_0 p) (Nat.blt p 32)
def f_53 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 64 bds_53 (dagTraceF m_53 s_53 5 f_53) (cur_53 0) s_53 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_0 : treeBlockF 0 32 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 64 (dagTraceF m_53 s_53 5 f_53) cur_53) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53_1 : treeBlockF 32 64 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 64 (dagTraceF m_53 s_53 5 f_53) cur_53) = true := by decide +kernel
theorem nj_53_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 64 (dagTraceF m_53 s_53 5 f_53) cur_53) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_53_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_53_1 h1 h2)
theorem nc_53 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 64 (dagTraceF m_53 s_53 5 f_53) cur_53) i = true := nj_53_1
theorem lb_53 : LowerBin m_53 s_53 g_53 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0xffff000000000000
def s_54 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_54 : Nat := 0x117000000000000
def ep_54 : Nat := 0x16000000000000010600000000000001120000000000000114000000000000
theorem epk_54 : ep_54 = edgePack 0xffff000000000000 g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_13, s_13, 4, g_13), (m_15, s_15, 4, g_15), (m_17, s_17, 4, g_17)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_15
  · exact lb_17
theorem sub_54 : ∀ b ∈ bds_54, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_54_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_54_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_54 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_54_1 (Nat.sub p 32)) (cc_54_0 p) (Nat.blt p 32)
def f_54 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_55 : Nat := 0x5555555555555555
def s_55 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_55 : Nat := 0x115155511151555
def ep_55 : Nat := 0x1000000000001440000004400014004000040040010404000004040001101000111010000000000000000000
theorem epk_55 : ep_55 = edgePack 0x5555555555555555 g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 7, g_39), (m_23, s_23, 5, g_23), (m_28, s_28, 5, g_28)]
theorem kn_55 : KnownBin bds_55 := by
  intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_39
  · exact lb_23
  · exact lb_28
theorem sub_55 : ∀ b ∈ bds_55, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_55 : Nat → List (Nat × Nat) := fun _ => []
def f_55 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 0 bds_55 (dagTraceF m_55 s_55 7 f_55) (cur_55 0) s_55 7 = true := by decide +kernel
theorem nc_55 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_55 g_55 ep_55 bds_55 0 (dagTraceF m_55 s_55 7 f_55) cur_55 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_55 : LowerBin m_55 s_55 g_55 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0xaaaaaaaaaaaaaaaa
def s_56 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_56 : Nat := 0x20002000a022a
def ep_56 : Nat := 0x80228000000000000022000020002000a002800020002000a020800020002000002200000000000000000
theorem epk_56 : ep_56 = edgePack 0xaaaaaaaaaaaaaaaa g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27), (m_19, s_19, 5, g_19), (m_22, s_22, 5, g_22)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_27
  · exact lb_19
  · exact lb_22
theorem sub_56 : ∀ b ∈ bds_56, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_56 : Nat → List (Nat × Nat) := fun _ => []
def f_56 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 0 bds_56 (dagTraceF m_56 s_56 7 f_56) (cur_56 0) s_56 7 = true := by decide +kernel
theorem nc_56 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_56 g_56 ep_56 bds_56 0 (dagTraceF m_56 s_56 7 f_56) cur_56 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_56 : LowerBin m_56 s_56 g_56 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0x3333333333333333
def s_57 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_57 : Nat := 0x113111311131333
def ep_57 : Nat := 0x1000022000001000000002200012000200020020010200020002020000000000000000000110111011101000
theorem epk_57 : ep_57 = edgePack 0x3333333333333333 g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_24, s_24, 6, g_24), (m_18, s_18, 5, g_18), (m_29, s_29, 5, g_29), (m_31, s_31, 5, g_31), (m_40, s_40, 5, g_40), (m_42, s_42, 5, g_42), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_13, s_13, 4, g_13)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_24
  · exact lb_18
  · exact lb_29
  · exact lb_31
  · exact lb_40
  · exact lb_42
  · exact lb_3
  · exact lb_0
  · exact lb_13
theorem sub_57 : ∀ b ∈ bds_57, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_57_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00f2d5ca07184a87aa00a50e940a20dfe37f01fc07c0de827a01e807a01e806b3dac06b01a036801a0066099806601980573c6bd0164001 0xe910404701f14c109a5016d180f4ac05a3e03caf012548092941e14601c9e8124e80b26c0393501c9a0121680f0ac0484a068230160f80907a0481e0240e8260e013290039440e0260121000f69e07b4703d2781e91c3646e0394f01ca580e51c072860393b04c9d00e4dc0726c0392b04c9500e49c0724c0484f024258121280908e07846024218120ec0906e0482b0241380e07c0703c0481d0449a01e0d00f0280892403c1201e050098bc04c5d0c9ae848d540f69a183450b92e8249540f49a16245024ac812548092a204950024a4812504092740893602495022498070b20685201c2880e1400d092068410341d01e0d80d054078260240e80e0680702c0581503c0a04c970092a003850024a801a140288b412456089ab012d382049a072450791a812524092720492a0709300e1240d0720682a06813028d70092a003850024a801a140166b409356041a501cd180c4ac052460251f0125280828c049390249481a1280608c038390341481f17c5e8ae07b5f169ab8acd1c074be07a5e0252d80e95c094a604a52025258129280748e292460251d8128e80746e2723602caf8225780d2b605957034a981a5480d2960694a02ca38885180d2760693a02c9b8744d80925e0492d01c9580e4a80724e0392602c92868490090be0485b0242d01215c2a0ac04853024258121280908e0c0460241d8120e80906e02036024178120b80905a0381f01c0f00e076b269f4c347a4127ccc91dc646ed914f6b8a5b2c51d6e286aa13b5409ba684ad2e24e8d04f458259fc11cd60865e03b2c01b9280ac8604e3b01f1980d8c405c020260001f 14 16383 6 63 11 2047 21 2097151
def cc_57_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xad815a0694844b8888309221203e507c80f805d082c38539272d4e40194d32805834aa1928b2404335462107150d041a0034005c3012a00080000000 0x125003dad07b567c694f4d183d2b04a3e092b41e558249c8492913094161181c1a858250b032120443e2f87c570f6be1ed5e09a383a5f094b6129681d2b87a56094a61292c1d2384a3b0746e1257c24ad8495a092ae1e55824a98494b092941251df8a30493b09274124dde09b0492f0925c124b42c2f8585e0b0b61615c2c29878520b096261282c23858460b076260e82c1b85836070560e0a82c14838270704c1208c2410838170702c0e0541ca204a58074a81657034a83a05c070b0d41501c2808c5a118ac22d581da73824d6a48a0e5141c9a8992a0724c1a168442b048490d0720e0781c0904840116b422d59b1a535346114ac0e8f84ca5039460726a0e494342d08856090721a0a41c0f038120f8be2315c3daf88b577268e0e97c1d2f03a5b074ae0e94c3d2903a4b134940e91c1d2303a3b134740e8dc1d1b0595f0d2b61a5682cab889560d2a61a52c2ca38693b0b26e0e4bc1c970592d0724e0e4941c9183922070be0e16c1c2d03857110ac0e14c1c258384a0708edc1181c1d8383a0706ed00d81c13838260704a0e07c240f0381d074b8269601d2a09a50072b8125402c2e06850360201f17c3e2b87b5f0f6aec8d1c1d2f83a5b0f4b40e95c1d2b03a5307496269281d2383a4607476268e81d1b83a36072be0e56c3cad03957072ac0e54c1ca583947072760e4dc1c978392e0725a1617c2c2d8785a0b0ae161582c298584b0b08e160ec2c1b8382f0705c120b41c0f8381e070360e0641c09838120b022680401d3604a6011488165b034b0079440f248c01b0243412064090c060150882203a6c094c0228d02cb6069600f2681e491703604868120c812180b02a06034092900e120e00a04a58074a81a5602caa1b124580b812160382a048501e088140d02c9a1f124116ac0ed39512683a45112bc1a5482ca68394a0728c0e5141ca20692a3c24c12168442b0384e0909a120a820130381e0703a945102c922834a0768c229581d1f0895e0d2a41a52918a30593d072740e4d81c9a83934090b42215824250e0460707c120f41c0f0381d07268904901d2225238482981ed582da72624d0b48a1e57824a90394d09294165181ca283944092548c498242d078560b09c121342415030260903c1207500a203924 15 32767 6 63 11 2047 19 524287
def cc_57_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x96591d3e3a046c28c850e2dc36b8017000d725ae031d05d1aba015a6ab405602ac01560a74e38d8623cc4018022f04532c8c6866d0c0210202000010 0xf6bfa0d5c3d2f89a5b134ae1e94c4d1d89a370b2be1a56c34ad05957cc2ac1a54c2ca28693b0d274164de209b0592f1325c1a4ac2c93869230d2441a17c342d8685a0d0af901583429858450d0761a0e8341bdf0360d05e120b834158382a0d04e0e0983411848220f8ac1ed683dab07a5e0b46c0e4f4249c8393509263684943c2d058560b04a16079300903a4c4a020128e1200803b5c0b6b00ed52e1a85b348b44b80e57024a80583c0d0608c0402e2f85c5b0f8b41715c2e2b05c530f6ac16d383d2f87a570b49f749342d2385a450f2be1e56c3cab879530b29e0e5342ca5849490b28e0e5142ca184941132576449c2c2f8585b0f0b41615c2c2b058530b072160ae9015058270b04c1607c2c0f0581b0b02e1604d100905854ae6d81a5a02cb207944ac0d81a1a27032068609a08817178362ed435d0b6aa1657824ac85952092a2265402c2f0685d0d075300d82c128381a0702c1f1682e2b07b560b69c1252424a08685a0f0ac161383426858250903c12048362f06c5da26bb38d541cae84959072aa125443424868410d0741e0d82c1285a5c130a13d16a722b4d3560d69c0e53424a48394509282264e4342d4c0560d07226078340907c5faa8ae1e97c4d2d89a570f4a62692c4d238595f0d2b61a5682cabd31560d2a61a52c34a505947a428c164d42c978992e0d2561649c3491869220d0be1a16c342d06857a00ac1a14c34258684a0d08f2c1182c1a8682f0905c1a0ac1c15068270704c1a08c241107c5e0f6ac1e9683d2b05a458e28a0e4b4249483925092421e1682c2b058450b03c84048252620010074707c0402dae03b58076a920d4239a44625c07278124c02c2e068503c0201ed682dab07a560b47c124e424988685a0f0ac161142c1f0683d0903c120483e2f87c570b6be16d6c3dad05b570b6ac16d4c2da5c934a0b68e16d183d2b05a3e0f2be1e56c3cab87953132971451c2c9f8393d0b276124e42c9b839350b266124c42c2f8585b0f0b41615c2c2b058530b097101282c23858460b0521607c2c0f0581b0b02e1604ce80903844074b81294210ae049587a2a812540342c058540f8b41f1583dab04b4e8049af491424ad0795609292124e41c228583513054160982c0c84811 15 32767 6 63 11 2047 19 524287
def cc_57_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc105ca2e416e2a9754829c5293940498644506e8304089ba6dc0616af8941e6f93609b00b525a01d80e8041a2000f0878038200e 0x595c0d2a1f8173a82a7b044e8069bc0b368120584c0d081f0937a922fb2350729a125241ca28494111272224d43424868390b06a1e07834090584c0d081e48ffc11b8893f11276224dc44998892b1124e1a0ec2c1b868330d0561609c2c0f8781e0d0361605c3409868120d0801613034207634aea68dd09181c9e849390726a124c44494889250d0721a0a42c128781e0d0241613034207223be246e224ec449b8892f112562249c44918683b0b06e1a0ac2c13868230b03e1e078340d858170d0261a04b791b8493b0926e124ac24938683b0b06e1a0ac2c138481f090361205c24098584c0d081b48dc1c9d83937072560e49c341d858370d0561609c1c0f8381e070360e05c1c0983812fa68e2292c452388a3b1146e1655434a5859470d276164dc2c978792e0d2561649c349186922f408ddc113981b700340905db80b01c136c0240d03c161135236069680b2c81e4d3483606868c40c81a183081a05c5e0d8bb9c9742d2a8595e092b21654824a8899500b0bc1a1742c1a8682ac004c0e0681c0b06c5e0d8bb94977112a8395d092b20e55424a8868490d082160d43415078260b6b82614319ad62356c24ac1a8f81c9e849390726a124c44c948685ac00ac1a0a44c0f06812 13 8191 5 31 11 2047 19 524287
def cc_57_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5036a02d20d6ce97d9203e266b9ad7300da31b40338c6700cb0d96032c0628cb0555431f6d3e807130e20194c32806500ba4174025a4490862c0031 0x3a5c098509f45a9e4569d35604b4e0495a9c156049390584d06849058450684109839098190481108c5fa545703a5f04a5b04a5a03a57a325604a5304a4b04a4a03a47a224603a350495f0495b0495a04957a0156049530494b0494a049479b146039350885f0985b09857088530984b098470482f0382b098290382704823048210481f0481d0481b068190481705815048130481108c5e08b5608a5a08a5603a450895a03956039455b0450582d068290582506821038192801108b5a03b5608a5603a3e0495a08956039450393e0493d0383906831068190481108c5f08c5703b5f03b5b08b5a03b5703b5603b5303b4b9934a03b4703b4608a5603a3e0395f0395b0895a0395703956039530394b9814a0394703946039290885f0885b08857088530984b590470383f0583d0383b03839038370383503833068310381f0381b038190381703813270119625d91255902350395d0495903955049510893505855058350581e088129435d913558f2360395d0495903955049510892505855058250581e088120395c049500585c9245891454903548f2540584c0684095345932458e23704949039450893b089370892b0892705859058450583b058370582b058270581f0581e0581b05817058130881206958059540785c06858078540685007c5707b578c34707a5b07a5709a4b08a4709a3b08a370595d05957059550694b0694a05947079460693b0693a05937079360592f0692b0692a0592707926069230585705856058550684b0684a06847078460683b0683a06837078360682f0482e0682b0382a0682703826068230482206c5a07b5605b468624d8a2450394d049490394504941058355402a0582606c5a8634d8834507a5605a460394d0494903945049416703a05836058258646c05c6805c64854608316c81160068480584403b4b03b4707a4703a3f03a37079470393f03937831270584b058470383b03837038330582b058270581b05817068480584407b4707a47812370494b049470493b049370492b049270584b058470583b0983a05837058360582b0982a05827058260481b0481a04817048160481305c5f05c5e06c5d05b5f8935d05b5705b5507b4705a5f8725d05a5705a5507a47842370595f0595e0395d8215c0595b049590595703955059530595204951801500794b079470993b089370992b089270584b05849058410583b6603a05837058360582b5302a05827058260581f0581b0881a058170581605813 15 32767 6 63 11 2047 20 1048575
def cc_57_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f811d0a149c2807e9afb09d87b4d96902d201924b2405ca0b901586ab005582ab01540a70e3858613c6968cc119802a245400690069a0d000068000 0x394c04940be23bbd2370493b039370492b03927049230783b078370782f0782b07827078230481f0381b07819038170481304811bb2370493b039370492b039270683b068370682b068270481f0381b03817048130394c04940b92370493b039370492b039270583b058370582b058270481f0381b05819038170481304811c934703a5504a4b03a4704a3b03a37c6146c3144bf136bc1340492e0784b078470783b078370482f0382b0782903827048230482106819ba01805815b801403944b646c04a6803a6408a34b516c04968ae16404960ad13403c5e04c5db325d03a550395e0495d039350492aac1260385e038590385206851098500481d0581504c5e04c5db125dae2550494904941039350492a089260585d06859058550685103b5c09850af35aae356ad25604a3e0495aac156049290583d06839058350683109829098190481108b5fb435703a5f04a5b04a5a03a57b225604a5303a4504a3b04a3a03a37982360495f0495b0495a04957b015604953039450493b0493a04937ab1360885f0985b09857088530983b098370482f0382b098290382704823048210481f0481d0481b068190481705815048130481108c5608b5a08b5608a5e03a360895a03956039250583d06839058350683146025038192a01103c5f03c5b08c5a03c5703c5603c5308b5603b4e08a5f08a5703a4fa924d03a4703a450395f0395b0895a039570395603953039390392ba212a03927039260885f0885b08857088530384f0584d0384b03849038470384503843068410982b450270381f0381b0381903817038132901103954a736c04a6803a6408a44a616c049689e164049609d14403c5e04c5da435d03b550395e0495d0493a9c136039250385e038590385206851098500481d0581508c5a03c5608b5603b4e0495a089560394e0494d039250384906841068190481104c5e04c5da135d9e35504949049410493a08936039250585d068590585506851 15 32767 6 63 11 2047 20 1048575
def cc_57_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8601090e1204240818cee55d032eed5d80af315e028cc5180a30136426c044a48708dec0fb11f0036206c00d02131c26004810453088010041c1000e 0x395c0585c06850de458dd454dc354db2540394c04940e1345df245da23703959039450393b039370392b0392706849058450783b078370782b078270381f0381b0381903817038130781104a5803a540895c04958089540495008c5708b57d834703a5d03a5703a5504a4b04a4a03a4708a4604a3b04a3a03a3708a360395703956039550494b0494a04947089460493b0493a04937089360785b078570984b078470983b078370482f0482d0382b0382707825048230481f0481d0481b068190481705815048130481104c5a08b5603b46d224dd624503935a412a039260584d06849058450684104c5ad234dd434508a5603a46b313a03936039250584d068490584506841d246c03c6803c64d14600494803944cf06ccd06004b4f05b4705a4f05a4707a370594f0594707937cf1270384b03847038430383b038370382b038270381b03817049480394408b4708a47cd2370394b039470393b0993a03937039360392b0992a03927039260484b068470683b068370682b068270381f0681d03817038150381303c5f03c5e04c5d03b5fd535d03b5703b5508b4703a5fd325d03a5703a5508a47d02370394b03949039410393bb213a03937039360392ba312a03927039260385f0385e0585dce05c0385b038590385703855038530385206851cc0500784b078470983b078370982b078270381f0781d0381b03817038150381303a5c04a50ca15cc1154c7144c0134bb018b90140394c04940c824dc1245c72350494904939039350584d068490584506841078390783507819048110394c04940c523fc42370493b03937049330492b039270783f0783b07837078330782b078270481f0381b07819038170481304811049400394c04940c234ac1346c02460493904929039250583d06839058350683107829078250781904811 15 32767 6 63 11 2047 20 1048575
def cc_57_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee03683ac2c83e4032017c5be05e06d87642b2054168874019e0cf027033028a3c5022810058003f05e066243000c3060000c 0x1250013070fc14c024a0400970094a0039547f8a23f84d1fa030fb0140262e3e4d71f04b80394c7a8a03d8530094b0f525401cae0261200b08806c5c798a43c8511e00b00585404ca4398111d802806840034200260e1d809806840780ae01a5400b0a8ef0447701a3b40b1d604806c5c749ae3a09700b098e50407302601a561ca2a80585c9822fcb916e588b5254578b22b43914e146ad042566d0afb6056da02aec9153808a780e535f4296049497b8a380e515e8286049414702fa3016d080ae7d05378827816135d40960684973823816115c8086068412080f8e406c6402e2b0137112eb74955b846a0395501c9a8161740d0b2058550342881e0d40703207811701aeb74d55b646c0395501c928161740d0b2058550342881e0940703207811 13 8191 6 63 11 2047 21 2097151
def cc_57_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c58c08c08638608608607c5554540521520520520520520428420420420309300300300300284169122120085023001 0x480d723e4b80395c8e02e0261400d8b91d05c8e028468d72324b91815c04ca8016172488bd1345d919af48897a422bc0395d01cae012564072ab1e152024a8812542360bc0585d02c2e01a1640b0ab170520342881a1422a6b9145648623244cd72104c9121388889a4400e21e0690d349861a0c2c97a0c48d0524401c9e80e4d40b07a0583501c9680e4940b05a05825849a4c20d060e4bd062468292200e4f40726a0583d02c1a8265200728804c5c800ac00e55206091020447b0a2026121f802804940 12 4095 5 31 11 2047 21 2097151
def cc_57_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00650f281940bc3de02c8b544aa050166089a64c026011088413a219107943c01e00f007803c01e00720380142061000c000000 0x9f9ae4f89b20c4693c34e9d92f4148d01126a0892503c1a81e094114d804a6001cb24e45501126804a68045320228d0072d80796c034b00161926c0a807834034b401e5900f2680586ca39afd18d76846af16355a01a6cf4d1e7468b04236044af80e576702b604959044ab80e5566e2a604951044a582251d68276089370449281e17c0b0bb3505b0342c81e15c0b0ab340530342881e12c0f08e6803b03c1b81e0940f03e0881b03c0b8b404e5e8d12d454991aa4c49522a6a92f56c922b2435192124c80395c024a80161700d0a12d356921aa80e4f40927203935024988160f40d0720583503418c91162288a12b36c951364a45b2502c12706c93030480542340a11f1508c8280131723a0b918050 13 8191 6 63 11 2047 21 2097151
def cc_57_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x942a18e830ddcc7701d817505b876e01a45651194060157043698d80330ca4a1b386030c303000b04281031c0c0000c000 0x729a0494901ca28125041124a0584d034248161140d08207825a012ad6891409292039450449582249c0d0920584503c1581e09c0f03e0781b03c0b81e04e444c93b2448591a48895a7c48c0395d024ac80e554092a2a712902c2e81a1640b0aa068512b814c7c972324b95646c9f9b6488970112d95516003c36550180114d804a6001cb25485501128804a6804532022910072d80796c034b00161929e0a807844034b401e5900f2880586cac12fd5c976a64af16255a5126cf491e7448b0a235044af80e576a22b604959044ab80e556a02a604951044a582251c1126aa512b0449381e17c0b0bb4e05b0342c81e15c0b0ab4d0530342881e12c0f08e078352a81581e09c0f03e0881b03c0b8bc04e968bc0893503c1a80e574092b203955024a88224d40b0ba0685902c2a81a1440f06b4a355a49a28125240728a0893b0449b81a1240b08a0783b03c1b81e07c0f0360781703c09c8cd92786a9072349f9ab48cd180729a0494901ca28125056c2720584d034248161140d0826a039901ae468d728a8d92335c9f1360225b2882c00786ca18305051781124a07825 14 16383 6 63 11 2047 21 2097151
def cur_57 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_57_10 (Nat.sub p 320)) (cc_57_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_57_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_57_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_57_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_57_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_57_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_57_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_57_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_57_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_57_0 p) (Nat.blt p 32)
def f_57 : Nat → Nat × Nat := unpackForestF 0xad24500b4fa6a5fa6a5daa46caa160aa060a6a57a9154a695ba6953a7854a685ba685300b47a5c5ea4b55a4b4500a4f9a35f9a35da1c6ca1960a18609a357a0c5e9a34d9f35c9f26c9a3479db4e9da5e9a3459c9549a15b9a1539b0549a05b9a05300a4798b5498a547245f97d6c7245b96b567245a9336c9326c9316c931609306c93060724578bc5e8bb5e8ba5e8b95e8fb5c8fa5c8b9528e05c8e0508b85e8c35c8c25c8c15c8b852724568ab5c87d6487b5c879388793487838878347245385b4985b4185a5e7235682b4982b4182a5e82a4682a447225681048810447214f7da5c7d9447d9347d8187e14c7d8147214b7c35c7c25c721477b14c7aa547214379148791447204f7595c75844758347582c7604c758247204b7435c7425c720477304c729547204300a377125d6d3457035d6d2456dc586dc546db546da546d2370094f6c3470094b6b2456635d6a3456625d68c6c68c6066237679276605c66a3766050009476515c5c34763a4d63a355c1466223f622375c1446034a60346602465c1365ea3b5ea375c1345da375c0185ca375c014009435ac6c5a96c55b5759a5d55a5658a5d559565635a563565625656156559360093b54a4d009375336c5316c4dc575235d4da564da4650b5d4d9564e45a4e4564e3564e1564d9460092b4c34a4c14a009274b25d473454a35d4724547c5847c5447b5447a54472370084f463470084b452454035d443454025d42c6c42c6040237419274015c40a3740150008473f05c363473da4d3da35360463c23f3c237360443a34a3a3463a2463603638a3b38a373603437a373602c36a37360240084334c6c3486c2fb5733a5d2f95632a5d2f8563035a3035630256300562f8360083b2ca4d2d3502d3482d25c2c927008372b36c2b06c25c572a35d259562594628b5d258562645a264562635626056258460082b2234a23350233482325c221472204a008272115c1e3472024d1e1461eb4a1eb461e1360081f1d05c1a3471c24d1a0461ab4a1ab461a0360081b19347008171806c014571706c013571605c013471524d012461434a0123611a4d122381214c11926011460f34a0fa380f94c0f146011360e04c0da37011240b35d0b3450b25d0b2450105606c5a09a5c06c5606b5606a4d06a3506926068260104601b5a0535c01b5601b4a01b4601a5601a46019460184601036008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_57 : dagCheckRootsV4 m_57 g_57 ep_57 347 bds_57 (dagTraceF m_57 s_57 8 f_57) (cur_57 0) s_57 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_0 : treeBlockF 0 32 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_1 : treeBlockF 32 64 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_2 : treeBlockF 64 96 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_3 : treeBlockF 96 128 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_4 : treeBlockF 128 160 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_5 : treeBlockF 160 192 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_6 : treeBlockF 192 224 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_7 : treeBlockF 224 256 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_8 : treeBlockF 256 288 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_9 : treeBlockF 288 320 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_57_10 : treeBlockF 320 347 (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) = true := by decide +kernel
theorem nj_57_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_57_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_57_1 h1 h2)
theorem nj_57_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_1 (fun _ h1 h2 => treeBlockF_at nb_57_2 h1 h2)
theorem nj_57_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_2 (fun _ h1 h2 => treeBlockF_at nb_57_3 h1 h2)
theorem nj_57_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_3 (fun _ h1 h2 => treeBlockF_at nb_57_4 h1 h2)
theorem nj_57_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_4 (fun _ h1 h2 => treeBlockF_at nb_57_5 h1 h2)
theorem nj_57_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_5 (fun _ h1 h2 => treeBlockF_at nb_57_6 h1 h2)
theorem nj_57_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_6 (fun _ h1 h2 => treeBlockF_at nb_57_7 h1 h2)
theorem nj_57_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_7 (fun _ h1 h2 => treeBlockF_at nb_57_8 h1 h2)
theorem nj_57_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_8 (fun _ h1 h2 => treeBlockF_at nb_57_9 h1 h2)
theorem nj_57_10 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := block_join nj_57_9 (fun _ h1 h2 => treeBlockF_at nb_57_10 h1 h2)
theorem nc_57 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_57 g_57 ep_57 bds_57 347 (dagTraceF m_57 s_57 8 f_57) cur_57) i = true := nj_57_10
theorem lb_57 : LowerBin m_57 s_57 g_57 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_57 kn_57 sub_57 gl_57 rc_57 nc_57

def m_58 : Nat := 0xcccccccccccccccc
def s_58 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_58 : Nat := 0x40444000c044c
def ep_58 : Nat := 0x80008000004400000044000040040000c004800040400000c040800000000000000000004044400000440
theorem epk_58 : ep_58 = edgePack 0xcccccccccccccccc g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 5, g_30), (m_41, s_41, 5, g_41), (m_4, s_4, 4, g_4), (m_43, s_43, 5, g_43)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_30
  · exact lb_41
  · exact lb_4
  · exact lb_43
theorem sub_58 : ∀ b ∈ bds_58, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991898164606052503b0e01 0x3838382852404230845032307140384053404130334421283820a23f923b6237123338323822001f 8 255 3 7 11 2047 16 65535
def f_58 : Nat → Nat × Nat := unpackForestF 0xa3f28efc50e500a378d021304d1112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 m_58 g_58 ep_58 11 bds_58 (dagTraceF m_58 s_58 6 f_58) (cur_58 0) s_58 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_58 : treeBlockF 0 11 (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 11 (dagTraceF m_58 s_58 6 f_58) cur_58) = true := by decide +kernel
theorem nc_58 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_58 g_58 ep_58 bds_58 11 (dagTraceF m_58 s_58 6 f_58) cur_58) i = true := fun _ h1 h2 => treeBlockF_at nb_58 h1 h2
theorem lb_58 : LowerBin m_58 s_58 g_58 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def m_59 : Nat := 0xf0f0f0f0f0f0f0f
def s_59 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_59 : Nat := 0x1070507010f070f
def ep_59 : Nat := 0x80208000004000000060000060002000e0008000000000000000001020002010002000104050401000400
theorem epk_59 : ep_59 = edgePack 0xf0f0f0f0f0f0f0f g_59 := by decide +kernel
def bds_59 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_26, s_26, 5, g_26), (m_32, s_32, 5, g_32), (m_34, s_34, 5, g_34), (m_44, s_44, 5, g_44), (m_46, s_46, 5, g_46), (m_1, s_1, 4, g_1), (m_9, s_9, 4, g_9), (m_15, s_15, 4, g_15)]
theorem kn_59 : KnownBin bds_59 := by
  intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_26
  · exact lb_32
  · exact lb_34
  · exact lb_44
  · exact lb_46
  · exact lb_1
  · exact lb_9
  · exact lb_15
theorem sub_59 : ∀ b ∈ bds_59, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_59 : ∀ b ∈ bds_59, canon b.1 g_59 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_59_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3050ca8413c39c146be3411a08d04605f20f42771bb81d82ec07413a01cc2bd55e02f017049143d59e80f407622b80c4c06e001 0x2045e80d25f25d48955a2455c8f502351a57839597854839510e540812a1a498485d161644855161443938160e048343c8d0692470d75635948d55b35168d14e2360e56439511a490485d1616448551614448451e110395061169745658d69535634918d2360e4e43931141687856121344845120f45839120d45831120f058300e540485c16140f2443c910784412131345a49159135a40d58e25634938d23e0e52439410c16878561e138484d12130584912114c042161045840120f4483524570395028d2c83470e52c39470e4fc393b0e4dc39331612c884a1211c7846120fc583b120dc58330e07c381b0e05c38131ad2c6b471a518584b1a12848471a118483f160ec4837160cc404c16100523f0c8dc393b0e4cc392b224a8692612114583f160ec5837160cc582b1609c381f0e04c4b4e1293c4a4b1291c4a431253c49471e4d4792f1e49c484e0e12c384312108382b0e08c381b1e068681684d2dd3476491d423f2c8dc394b0e4ec39330e4ac712a18498584b08128484704118483f160ec4837160cc582b1209c381f0e04c001f 13 8191 5 31 11 2047 18 262143
def cc_59_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21e1001 0x483c160c2045580d55824d44915623d888d439390e4c4a12a1a498483d160e44835160c43950 8 255 4 15 11 2047 18 262143
def cur_59 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_59_1 (Nat.sub p 32)) (cc_59_0 p) (Nat.blt p 32)
def f_59 : Nat → Nat × Nat := unpackForestF 0x448d41696f349792ebc548168ed35d69a8b4d14148eac5a562b2ad6956ac0a3f322d19158c6b463563d2218958c47c6042051b90d2c92b84347049502498347e204c0d1b82128108c001f 6 11
set_option maxHeartbeats 0 in
theorem rc_59 : dagCheckRootsV4 m_59 g_59 ep_59 35 bds_59 (dagTraceF m_59 s_59 7 f_59) (cur_59 0) s_59 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_0 : treeBlockF 0 32 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 35 (dagTraceF m_59 s_59 7 f_59) cur_59) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59_1 : treeBlockF 32 35 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 35 (dagTraceF m_59 s_59 7 f_59) cur_59) = true := by decide +kernel
theorem nj_59_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 35 (dagTraceF m_59 s_59 7 f_59) cur_59) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_59_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_59_1 h1 h2)
theorem nc_59 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 35 (dagTraceF m_59 s_59 7 f_59) cur_59) i = true := nj_59_1
theorem lb_59 : LowerBin m_59 s_59 g_59 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_59 kn_59 sub_59 gl_59 rc_59 nc_59

def m_60 : Nat := 0xf0f0f0f0f0f0f0f0
def s_60 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_60 : Nat := 0x10105010101070
def ep_60 : Nat := 0x1000002000001040000000600010004000000060000000000000000000101000101010200010105010101040
theorem epk_60 : ep_60 = edgePack 0xf0f0f0f0f0f0f0f0 g_60 := by decide +kernel
def bds_60 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_20, s_20, 5, g_20), (m_25, s_25, 5, g_25), (m_45, s_45, 5, g_45), (m_33, s_33, 5, g_33), (m_47, s_47, 5, g_47), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_14, s_14, 4, g_14)]
theorem kn_60 : KnownBin bds_60 := by
  intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_20
  · exact lb_25
  · exact lb_45
  · exact lb_33
  · exact lb_47
  · exact lb_6
  · exact lb_8
  · exact lb_14
theorem sub_60 : ∀ b ∈ bds_60, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_60 : ∀ b ∈ bds_60, canon b.1 g_60 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504023e13e03e03831ce02d001 0x626294b6894a5252242b0c4e16b42a5852b0a1e131c253848b08532ea63e5464957609f11324852b084e0eb41a5832b06220b1c153828b04531a1c343848653160c1c1466a49979529263d42bc454929e9c3d385a7094e0eac19382ab046521a54f728694bc4919c4f588670bd6119c1f4836705d609801f 12 4095 5 31 10 1023 15 32767
def f_60 : Nat → Nat × Nat := unpackForestF 0x2929190e13e150cb52294895e3530952148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_60 : dagCheckRootsV4 m_60 g_60 ep_60 11 bds_60 (dagTraceF m_60 s_60 7 f_60) (cur_60 0) s_60 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_60 : treeBlockF 0 11 (dagCheckNodeV4 m_60 g_60 ep_60 bds_60 11 (dagTraceF m_60 s_60 7 f_60) cur_60) = true := by decide +kernel
theorem nc_60 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_60 g_60 ep_60 bds_60 11 (dagTraceF m_60 s_60 7 f_60) cur_60) i = true := fun _ h1 h2 => treeBlockF_at nb_60 h1 h2
theorem lb_60 : LowerBin m_60 s_60 g_60 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_60 kn_60 sub_60 gl_60 rc_60 nc_60

def m_61 : Nat := 0xff00ff00ff00ff
def s_61 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_61 : Nat := 0x170057001f007f
def ep_61 : Nat := 0x800280000004000000060000000000000000000060002000e000800120002001000200014005400100040
theorem epk_61 : ep_61 = edgePack 0xff00ff00ff00ff g_61 := by decide +kernel
def bds_61 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 5, g_22), (m_25, s_25, 5, g_25), (m_35, s_35, 5, g_35), (m_37, s_37, 5, g_37), (m_48, s_48, 5, g_48), (m_50, s_50, 5, g_50), (m_2, s_2, 4, g_2), (m_8, s_8, 4, g_8), (m_17, s_17, 4, g_17)]
theorem kn_61 : KnownBin bds_61 := by
  intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_25
  · exact lb_35
  · exact lb_37
  · exact lb_48
  · exact lb_50
  · exact lb_2
  · exact lb_8
  · exact lb_17
theorem sub_61 : ∀ b ∈ bds_61, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_61 : ∀ b ∈ bds_61, canon b.1 g_61 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_61_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3050ca8413c39c146be3411a08d04605f20f42771bb81d82ec07413a01cc2bd55e02f017049143d59e80f407622b80c4c06e001 0x2045e80d25f25d48955a2455c8f502351a57839597854839510e540812a1a498485d161644855161443938160e048343c8d0692470d75635948d55b35168d14e2360e56439511a490485d1616448551614448451e110395061169745658d69535634918d2360e4e43931141687856121344845120f45839120d45831120f058300e540485c16140f2443c910784412131345a49159135a40d58e25634938d23e0e52439410c16878561e138484d12130584912114c042161045840120f4483524570395028d2c83470e52c39470e4fc393b0e4dc39331612c884a1211c7846120fc583b120dc58330e07c381b0e05c38131ad2c6b471a518584b1a12848471a118483f160ec4837160cc404c16100523f0c8dc393b0e4cc392b224a8692612114583f160ec5837160cc582b1609c381f0e04c4b4e1293c4a4b1291c4a431253c49471e4d4792f1e49c484e0e12c384312108382b0e08c381b1e068681684d2dd3476491d423f2c8dc394b0e4ec39330e4ac712a18498584b08128484704118483f160ec4837160cc582b1209c381f0e04c001f 13 8191 5 31 11 2047 18 262143
def cc_61_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21e1001 0x483c160c2045580d55824d44915623d888d439390e4c4a12a1a498483d160e44835160c43950 8 255 4 15 11 2047 18 262143
def cur_61 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_61_1 (Nat.sub p 32)) (cc_61_0 p) (Nat.blt p 32)
def f_61 : Nat → Nat × Nat := unpackForestF 0x448d41696f349792ebc548168ed35d69a8b4d14148eac5a562b2ad6956ac0a3f322d19158c6b463563d2218958c47c6042051b90d2c92b84347049502498347e204c0d1b82128108c001f 6 11
set_option maxHeartbeats 0 in
theorem rc_61 : dagCheckRootsV4 m_61 g_61 ep_61 35 bds_61 (dagTraceF m_61 s_61 7 f_61) (cur_61 0) s_61 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_61_0 : treeBlockF 0 32 (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 35 (dagTraceF m_61 s_61 7 f_61) cur_61) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_61_1 : treeBlockF 32 35 (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 35 (dagTraceF m_61 s_61 7 f_61) cur_61) = true := by decide +kernel
theorem nj_61_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 35 (dagTraceF m_61 s_61 7 f_61) cur_61) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_61_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_61_1 h1 h2)
theorem nc_61 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 35 (dagTraceF m_61 s_61 7 f_61) cur_61) i = true := nj_61_1
theorem lb_61 : LowerBin m_61 s_61 g_61 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_61 kn_61 sub_61 gl_61 rc_61 nc_61

def m_62 : Nat := 0xff00ff00ff00ff00
def s_62 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_62 : Nat := 0x100150011001700
def ep_62 : Nat := 0x1000020000001400000006000000000000000000010004000000060001001000110012000100150011001400
theorem epk_62 : ep_62 = edgePack 0xff00ff00ff00ff00 g_62 := by decide +kernel
def bds_62 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 6, g_24), (m_23, s_23, 5, g_23), (m_26, s_26, 5, g_26), (m_49, s_49, 5, g_49), (m_36, s_36, 5, g_36), (m_51, s_51, 5, g_51), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9), (m_16, s_16, 4, g_16)]
theorem kn_62 : KnownBin bds_62 := by
  intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_24
  · exact lb_23
  · exact lb_26
  · exact lb_49
  · exact lb_36
  · exact lb_51
  · exact lb_7
  · exact lb_9
  · exact lb_16
theorem sub_62 : ∀ b ∈ bds_62, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_62 : ∀ b ∈ bds_62, canon b.1 g_62 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504023e13e03e03831ce02d001 0x626294b6894a5252242b0c4e16b42a5852b0a1e131c253848b08532ea63e5464957609f11324852b084e0eb41a5832b06220b1c153828b04531a1c343848653160c1c1466a49979529263d42bc454929e9c3d385a7094e0eac19382ab046521a54f728694bc4919c4f588670bd6119c1f4836705d609801f 12 4095 5 31 10 1023 15 32767
def f_62 : Nat → Nat × Nat := unpackForestF 0x2929190e13e150cb52294895e3530952148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_62 : dagCheckRootsV4 m_62 g_62 ep_62 11 bds_62 (dagTraceF m_62 s_62 7 f_62) (cur_62 0) s_62 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_62 : treeBlockF 0 11 (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 11 (dagTraceF m_62 s_62 7 f_62) cur_62) = true := by decide +kernel
theorem nc_62 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_62 g_62 ep_62 bds_62 11 (dagTraceF m_62 s_62 7 f_62) cur_62) i = true := fun _ h1 h2 => treeBlockF_at nb_62 h1 h2
theorem lb_62 : LowerBin m_62 s_62 g_62 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_62 kn_62 sub_62 gl_62 rc_62 nc_62

def m_63 : Nat := 0xffff0000ffff
def s_63 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_63 : Nat := 0x15570000177f
def ep_63 : Nat := 0x22800000000000000000000004200000068000004020000060800001002000012200000155400001440
theorem epk_63 : ep_63 = edgePack 0xffff0000ffff g_63 := by decide +kernel
def bds_63 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 7, g_27), (m_52, s_52, 7, g_52), (m_32, s_32, 5, g_32), (m_35, s_35, 5, g_35), (m_33, s_33, 5, g_33), (m_36, s_36, 5, g_36), (m_29, s_29, 5, g_29), (m_30, s_30, 5, g_30), (m_53, s_53, 6, g_53)]
theorem kn_63 : KnownBin bds_63 := by
  intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_52
  · exact lb_32
  · exact lb_35
  · exact lb_33
  · exact lb_36
  · exact lb_29
  · exact lb_30
  · exact lb_53
theorem sub_63 : ∀ b ∈ bds_63, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_63 : ∀ b ∈ bds_63, canon b.1 g_63 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_63 : Nat → List (Nat × Nat) := unpackCursorV4 0x202876d1c6a6f15935576d27b3af8d2c26f073418a04ea11141b500b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb533888098f5297a52b4a4e948d3a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d2909f4f5e9c7d35f27b64b6c8ef90cf1f9e3b4c7278dcf199e313a96d528ea49d473a8c750cea09d373a6c74d4e979d2b3a4e748dba7b74b6e8edd0cf27b64e3c9a791cf22ae435c8478fd71d9e375c66751cea31d455a7e94f969dad375a6694c9697ad2e5a5a7d3cfa72f4d3c9e792cf249e473c869905b1fb63b6c6ed8ccea79d4e3a9a74fce9f1d3b3a7274cda991d31726074bce959d273a46710a2201e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48ce193f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696a74b4e86793df271e4b3c94791db231e433c8478fd31f1e3d3a9e752cea39d433a7274cce989e4f5c96791d7219e3d7a9cd519297374a7e84753cea59d473a8674f4e909120886094fd29da5374a6694b53a5a7433c9eb92cf23ae433c7e78f4f1a92344a9ef5392a5a54a4a8ed5192a1a5423a7e74f8e9efa3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_63 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_63 : dagCheckRootsV4 m_63 g_63 ep_63 16 bds_63 (dagTraceF m_63 s_63 8 f_63) (cur_63 0) s_63 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63 : treeBlockF 0 16 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 16 (dagTraceF m_63 s_63 8 f_63) cur_63) = true := by decide +kernel
theorem nc_63 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 16 (dagTraceF m_63 s_63 8 f_63) cur_63) i = true := fun _ h1 h2 => treeBlockF_at nb_63 h1 h2
theorem lb_63 : LowerBin m_63 s_63 g_63 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_63 kn_63 sub_63 gl_63 rc_63 nc_63

def m_64 : Nat := 0xffff0000ffff0000
def s_64 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_64 : Nat := 0x1170000111f0000
def ep_64 : Nat := 0x10080000000000000000000000160000000e000001060000000e000001120000111000000114000011100000
theorem epk_64 : ep_64 = edgePack 0xffff0000ffff0000 g_64 := by decide +kernel
def bds_64 : List (Nat × List Nat × Nat × Nat) := [(m_54, s_54, 7, g_54), (m_31, s_31, 5, g_31), (m_34, s_34, 5, g_34)]
theorem kn_64 : KnownBin bds_64 := by
  intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_54
  · exact lb_31
  · exact lb_34
theorem sub_64 : ∀ b ∈ bds_64, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_64 : ∀ b ∈ bds_64, canon b.1 g_64 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_64 : Nat → List (Nat × Nat) := fun _ => []
def f_64 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_64 : dagCheckRootsV4 m_64 g_64 ep_64 0 bds_64 (dagTraceF m_64 s_64 7 f_64) (cur_64 0) s_64 7 = true := by decide +kernel
theorem nc_64 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_64 g_64 ep_64 bds_64 0 (dagTraceF m_64 s_64 7 f_64) cur_64 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_64 : LowerBin m_64 s_64 g_64 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_64 kn_64 sub_64 gl_64 rc_64 nc_64

def m_65 : Nat := 0xffffffff
def s_65 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_65 : Nat := 0x111f177f
def ep_65 : Nat := 0x66000000000000e006800000000000e060800000000111012200000000011101440
theorem epk_65 : ep_65 = edgePack 0xffffffff g_65 := by decide +kernel
def bds_65 : List (Nat × List Nat × Nat × Nat) := [(m_52, s_52, 7, g_52), (m_38, s_38, 5, g_38), (m_40, s_40, 5, g_40)]
theorem kn_65 : KnownBin bds_65 := by
  intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_52
  · exact lb_38
  · exact lb_40
theorem sub_65 : ∀ b ∈ bds_65, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_65 : ∀ b ∈ bds_65, canon b.1 g_65 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_65 : Nat → List (Nat × Nat) := fun _ => []
def f_65 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_65 : dagCheckRootsV4 m_65 g_65 ep_65 0 bds_65 (dagTraceF m_65 s_65 7 f_65) (cur_65 0) s_65 7 = true := by decide +kernel
theorem nc_65 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_65 g_65 ep_65 bds_65 0 (dagTraceF m_65 s_65 7 f_65) cur_65 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_65 : LowerBin m_65 s_65 g_65 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_65 kn_65 sub_65 gl_65 rc_65 nc_65

def m_66 : Nat := 0xffffffff00000000
def s_66 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_66 : Nat := 0x117155700000000
def ep_66 : Nat := 0x1440000000000016004200000000010604020000000001121002000000000114155400000000
theorem epk_66 : ep_66 = edgePack 0xffffffff00000000 g_66 := by decide +kernel
def bds_66 : List (Nat × List Nat × Nat × Nat) := [(m_39, s_39, 7, g_39), (m_54, s_54, 7, g_54), (m_46, s_46, 5, g_46), (m_50, s_50, 5, g_50), (m_47, s_47, 5, g_47), (m_51, s_51, 5, g_51), (m_42, s_42, 5, g_42), (m_43, s_43, 5, g_43), (m_53, s_53, 6, g_53)]
theorem kn_66 : KnownBin bds_66 := by
  intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_39
  · exact lb_54
  · exact lb_46
  · exact lb_50
  · exact lb_47
  · exact lb_51
  · exact lb_42
  · exact lb_43
  · exact lb_53
theorem sub_66 : ∀ b ∈ bds_66, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_66 : ∀ b ∈ bds_66, canon b.1 g_66 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_66, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_66 : Nat → List (Nat × Nat) := unpackCursorV4 0x20a878d1d097119977586d2bb3cf0dac27f877419a054912181b700b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb5334c7a94bd295a5274a4690993a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d290a42688487d3d7a71f4d7c9ed92db23be433c7e78ed31c9e373c6678c4ea5b54a3a92751cea31d433a8274dce9b1d353a5e74ace939d236e9edd2dba3b7433c9ed938f269e473c8ab90d7211e3f5c7678dd7199d473a8c751569fa53e5a76b4dd699a5325a5eb4b96969f4f3e9cbd34f279e4b3c92791cf21a6416c7ed8edb1bb6333a9e7538ea69d3f3a7c74ece9c9d336a6474c5c981d2f3a56749ce919e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48d60b3f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696ac1688289d2d3a19e4f7c9c792cf251e476c8c790cf211e3f4c7c78f4ea79d4b3a8e750ce9c9d333a62793d7259e475c8678f5ea735464a5cdd29fa11d4f3a96751cea19d3d3a42448129fa53b4a6e94cd296a4164e969d0cf27ae4b3c8eb90cf1f9e3d3c6a48d12a7bd4e4a9695292a3b5464a869508e9f9d3e3a7a905a20a7a3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_66 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_66 : dagCheckRootsV4 m_66 g_66 ep_66 16 bds_66 (dagTraceF m_66 s_66 8 f_66) (cur_66 0) s_66 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_66 : treeBlockF 0 16 (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 16 (dagTraceF m_66 s_66 8 f_66) cur_66) = true := by decide +kernel
theorem nc_66 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_66 g_66 ep_66 bds_66 16 (dagTraceF m_66 s_66 8 f_66) cur_66) i = true := fun _ h1 h2 => treeBlockF_at nb_66 h1 h2
theorem lb_66 : LowerBin m_66 s_66 g_66 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_66 kn_66 sub_66 gl_66 rc_66 nc_66

def g_67 : Nat := 0x1171557111f177f
def ep_67 : Nat := 0x10080228000014400000066000160042000e006801060402000e060801121002111012200114155411101440
theorem epk_67 : ep_67 = edgePack fullMask g_67 := by decide +kernel
def bds_67 : List (Nat × List Nat × Nat × Nat) := [(m_57, s_57, 9, g_57), (m_63, s_63, 9, g_63), (m_59, s_59, 8, g_59), (m_66, s_66, 9, g_66), (m_60, s_60, 8, g_60), (m_61, s_61, 8, g_61), (m_56, s_56, 8, g_56), (m_62, s_62, 8, g_62), (m_64, s_64, 8, g_64), (m_65, s_65, 8, g_65), (m_55, s_55, 8, g_55), (m_58, s_58, 7, g_58), (m_27, s_27, 7, g_27), (m_39, s_39, 7, g_39), (m_52, s_52, 7, g_52), (m_41, s_41, 5, g_41), (m_38, s_38, 5, g_38), (m_18, s_18, 5, g_18), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_37, s_37, 5, g_37), (m_21, s_21, 6, g_21), (m_22, s_22, 5, g_22), (m_24, s_24, 6, g_24), (m_23, s_23, 5, g_23), (m_19, s_19, 5, g_19), (m_42, s_42, 5, g_42), (m_40, s_40, 5, g_40), (m_54, s_54, 7, g_54), (m_53, s_53, 6, g_53), (m_28, s_28, 5, g_28), (m_44, s_44, 5, g_44), (m_25, s_25, 5, g_25), (m_45, s_45, 5, g_45), (m_26, s_26, 5, g_26), (m_32, s_32, 5, g_32), (m_35, s_35, 5, g_35), (m_29, s_29, 5, g_29), (m_33, s_33, 5, g_33), (m_36, s_36, 5, g_36)]
theorem kn_67 : KnownBin bds_67 := by
  intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_57
  · exact lb_63
  · exact lb_59
  · exact lb_66
  · exact lb_60
  · exact lb_61
  · exact lb_56
  · exact lb_62
  · exact lb_64
  · exact lb_65
  · exact lb_55
  · exact lb_58
  · exact lb_27
  · exact lb_39
  · exact lb_52
  · exact lb_41
  · exact lb_38
  · exact lb_18
  · exact lb_4
  · exact lb_3
  · exact lb_37
  · exact lb_21
  · exact lb_22
  · exact lb_24
  · exact lb_23
  · exact lb_19
  · exact lb_42
  · exact lb_40
  · exact lb_54
  · exact lb_53
  · exact lb_28
  · exact lb_44
  · exact lb_25
  · exact lb_45
  · exact lb_26
  · exact lb_32
  · exact lb_35
  · exact lb_29
  · exact lb_33
  · exact lb_36
theorem sub_67 : ∀ b ∈ bds_67, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_67 : ∀ b ∈ bds_67, canon b.1 g_67 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_67, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_67_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xea57b8d38da12b4abbc45cefb2cb6512b4c99edce6134918da14647d6f5d0ca6f2a192d459b6138dc4257ceeb5350d4bf2a241787b2a1be5c649617a304b270ccc0153c002a40001 0x26bd8135cc098fe06c7e0263d8131e8098ee0ac76026398131c80b6fe07b7b02dbb81edcc096be04b53025a7812d340969607b49025a3816d140968604b4103d3f81a9f80f4f607a7a03d3b82a9d80f4e606a720252f812978094a604a52025278129380949a04a4c025258129280f49207a48025238129180f48a1f244025218129080948204a4001d1f80e8f80747a0d97b074b981254c0929608949024a18125040b2760793303c958224a40f2460792101c3f80e1ec070ee0387301c2f80e14c0709e0384d01c2580e1240708e0384501c2180e104070760383a01c1c80e0dc0b06c0383301c1880e09c0b04c0382501c0f80e04c178de06c6e05e3582b1a8178ce0ac6605e3181b1880f8ba13b6f06db5836d9c276c60bb4f05da5812d241768e0bb43025a08169bc0f4d605a6703d3181e9440748603a4102d1f81e8ec0b46e07a3306cb583a58c172960894905ca18225041d2760e93302c9581e48c070de0386b01c3380e18c070ba0384f01c2680e0fc070760383701c1980e0ac0704e0382301c0f80e04c1bad62556311a378371ac1b8ce214631022f87914c0b6de07b6b02db381ed8c0b6be07b5302da781ed2c0b68e07b4303d3781a9b80f4d607a6a03d3382a9980f4c606a6203d2f8749780f4a607a5203d278129380f49607a4703d218129080747e03a3e01d1e8365ac1d2c60e953074a583a50c0b2760793303c958224a40f2460792101c3780e1ac070ce0386301c2f826178070a60385201c2780e12c0708e0384301c1d80e0e8070720383702c1b00e0cc070620382702c1300e0940703e038130363781b1ac0d8ce06c6302db7816dac0b6ce05b6302da7816d2c0b68e05b4302d338169981f49e04a4e07d2583e91c1f48604a4202d1f8168f80747603a3a01d1b80e8d80746603a32034b581a58c192960c94302c9d8164cc192560892906491822484070de0386b01c3380e18c0709e0384b01c2380e10c0707e0383b01c1980e0bc0705a0382b01c1480e09c0704a0382301c1080e07c0702606e7a036b681b1fc0d8f606c770363981b17c0d8b604c590362b81b14c098a205b7f02dbf016dec0d6f405b7702dbb016dcc0d6e405b6105db0016d7c0b6bc05b5d02dae016d6c0d6b405b590d9ac016d5c0b6ac05b5502daa016d4c0d6a405b51035a8016d3c0969c05b4b02da3816d0c0968405a7f02d3d8169dc0b4e605a5f02d2e81696c0d4b405a5903d2c01695c0b4ac05a5502d2a01694c0b4a205a4f02d2581691c0b48603a3f01d1f00e8f40d2f606973034ad8225640d2a606951064a583250c0b2760593902c998224c40b2560592301c3f80e1ec070f4038770343b00e1cc070be0385d01c2d80e168070b20385801c2b81a158070aa0985401c2980e1440709e0384b01c2380e10c0707e0583e01c1e80e0bc0b05c0382b01c1480e08c070440382101c0f80e04c0dad606d6302db7816dac0b6ce05b6302daf816d4c0b4de04a6e02d358169a80b4ce05a6602531812988214be0ba5e0852982e9480747603a3a034b581a58c192a60593b02c998324ac112520c9230449080e1bc070d60386701c3180e17c070a60383f01c1d80e0cc0705e0382d01c0f80e04c09cfc06d7b036b983f5a40d8f405b7f02dbf016dec0d6f405b7702dbb016dcc0d6e405b690c9b4016d940b6c805b5f02daf016d4c276a405b41025a00169fc0b4f605a7702d398169a40b4ca05a5f02d2980e8fc0747c03a3d034bd81a5cc112d20c95302c9d8164e40b2660893102c9581648c070fe0387b01c3d00e1dc0d0ec0387301c3480e1a0070ca0986401c2f80e14c0707e0583e01c1e80e0bc0b05c0382b01c1480e08c070440382101c0f80e04c0dad606d630263580f18c098a605b6f02db5816d9c0b6c605b5f02da9812d3c0968605a6f02d358169a80b4ce05a660852f82e978214a60ba52025278129380948604a420251f8128f80747603a3a01d1b80e8d80746603a32034b581a58c192a60494302c9d8164cc192560892906491822484070de0386b01c3500e19c0d0cc0386301c2f80e14c0709e0384301c1f8160f8070760383701c1980e0c80705e0782e01c1680e0ac070520382701c1280e08c070440382101c1000e07c0702606e7b037398135ec09af406d76026b18131bc1f8dc04c630263101317c098bc04c5d02dbf816df80b6f606b7a02dbb816dd80b6e606b7202db7816db80b6c613b62025af812d780b6b204b53025a9012d44096a004b4f025a7012d340969804b4b025a5016d242e69004b47025a3016d140b68804b43025a1012d040968005a7f02d3d8169dc0b4e605a6f02d3181297c094a604a4f0252681292c0b49204a4702d2281290c0948203a3f01d1f00e8f40d2f606973064b181254c0929608949024a18125040b2760593902c998224c40b2560592301c3f80e1ec070f4038770343b00e1cc070de0386301c2f80e14c0709e0384d01c2580e128070920384801c238121180708a0984401c2180e1040707e0583e01c1e80e0bc0b05c0382b01c1480e08c070440382101c0f80e04c0dafc0ad7602dbf816df80b6f60ab7a02dbb816dd80b6e606b7202dac856d600b6aa05b5402d3f8169ec0b4ee05a7302d2c8169540747e03a3e01d1e8365ec1d2e60895902c9d8164e40b2660893102c9581648c070fe0387b01c3d00e1dc130ec0387301c2c80e1540707e0583e01c1e80e0bc0b05c0382b01c1480e08c070440382101c0f80e04c098d604c6302db7816dac0b6ce05b63025a7812d0c1f4de06a6e06d3582a9a81b4ce0aa6607d3181a9880947e04a3e01d1d80e8e80746e03a3601d1980e8c81b2d60e963024a18164ec0b2660e92b0449483a48c112420386f01c3580e1a8070ce0986601c3180e13c070860383f01c1d80e0cc0705e0382d01c1580e0a40704e0382501c1180e0840703e03813026bd8135cc098fe06c7e0263d8131e8098ee0ac76026398131c80b6fe05b7e02dbd82ade80b6ee05b7602db981adc8096be04b5e025a9812d480969e04b4e025a6812d300969604b4a02da4850d200968e04b4602da2816d100968604b42025a0812d000b4fe05a7b02d3b8169cc094be04a53025278129340949605a49025238169140948604a4101d1f80e8f80747a0d97b074b981254c0929608949024a18125040b2760593902c998224c40b2560592301c3f80e1ec070f40387704c3b00e1cc070be0385301c2780e134070960384a01c2480e1200708e0484601c22826110070860384101c1f8160f80707a0382f02c1700e0ac070520382301c1100e0840703e0381305eb104f1bc1b8d60dc6709e31816dbc0b6d605b6702db1816d740b69e05b4b02da3816d0c174de06a6e05d3582a9a8174ce0aa6605d3181a9880b4ba0ba4f0252702e92c1748e0ba430252100e8ec074740d96b074b183a52c1d2860593b02c9982e4ac112520b9230449080e1bc070d60386a01c33826198070c60385d01c2780e12c0708e0384301c1f8160f8070760383301c1900e0bc0705a0381f01c098375ac34ac61846f06e3583719c2c8c61545f09a29816dbc0b6dc05b6b055b5016d9c0b6cc05b63035b1016d7c0b6bc05b53091a9016d3c0969c05b4b02da3816d0c0968405a6f02d3581699c0b4c605a5f02d2981693c0b49605a4702d2180e8fc0747c03a3d06cb583a58c1d2a60e94b074a18164ec0b27205933044988164ac0b2460386f01c3580e1a8070ce0986601c3180e17c070a60384f01c2580e11c070860383f02c1f00e0f40705e0582e01c1580e0a4070460382201c1080e07c0702606d7e056bb032dfc1b6f60db77065b981ed640b6aa0897f034bf0225ec112f408977054bb0225cc0d2e408959044ac0225542b2a80893f03c9f0224ec0b2740893702c9b0224cc0f2640392d01c3f80e1ec070ee0387301c2c80e1540707e0383b01c1b80e0cc0704204d7b026b98131fc0d8fc04c7b0263d0131dc158ec04c7302639032dfc1b6f60db77065b9812d7c096a604b4f025a6812d2c0f69204b4702da2812d0c096820897f034bf0225ec112f408977054bb0225cc0d2e40495f024af01254c092a40494f024a7012534092980494b024a50225241129004947024a30225143b28804943024a1012504092800893f03c9f0224ec0b2740893702c9b0224cc0f2640392d01c3f80e1ec070ee0387301c2f80e14c0709e0384d01c2580e128070920384801c238121180708a0984401c2180e1040707e0383b01c1b80e0cc0704205d7f036bf0175ec0baf405d77056bb0175cc0bae405d6d0663f8371ec1b8ee0cc7302e2f81716c098b205c5702e298131440b6fe05b7b02dbb816dcc0b6c205b4f02da5816d1c0b6860897f034bf0225ec112f408977054bb0225cc0d2e40595f02caf0165740b2b80595b02cad022564112b00595702cab0225542f2a80595302ca90165440b2a00894f024a702252c1128e08943024a10164fc0b27c0593b02c9d0164dc0b26c0593302c9900e4b4070fe0387b01c3b80e1cc070be0385d01c2d80e164070ae0385501c2980e1440709e0384b01c2380e10c0707e0383b01c1b80e0cc070420cd7f06ebd8375dc19ae605c7f03e3d8171dc0f8e605c6d02e2f81f16c0b8ae07c5303dbf81adf80f6f607b7a03dbb82add80f6e606b7202db681ed7c096bc07b5b03dab81ed4c096a40897f034bf0225ec112f408977054bb0225cc0d2e40895f024af02256c112ae08953024a901e53c0f29c0594b02ca501651c0b28c0794303ca101e4fc0f27c0793d03c9e01e4ec0f274089390449c01e4dc0f26c089350ec9a01e4cc0f2640793103c9800e4b4070fe0387b01c3b80e1cc070be0385b01c2b80e14c0709e0384b01c2380e10c0707e0383d01c1d80e0e8070720383801c1b81e0d80706a0983401c1980e0c4070420de7b067398135ec09ae604d630263f81b1f8098f604c7a0263b82b1d8098e604c720263783f1b8098c604c620262f813178098ba05b7f02dbd816ddc0b6e605b6f02db1816d64096a604b51044bf81a5f8112f60897a044bb82a5d8112e606972044b781c5b8112c608962024af812578092a604952024a78125380929a0494c024a58125281129208948024a38125181128a1d944024a1812508092820494002c9f8164f80b2760593a02c9b8164d80b2660593201c9680e1fc070f60387701c3980e1bc070c60385f01c2980e13c0709a0384b01c2500e12407090038470242300e114130880384301c2080e0fc070760383701c1980e0841bcf60ce7302e3f81f1ec0b8ee07c7302e3781f18c0b8ba06b7e055bb03edb80969c0897f034bf0225ec112f408977054bb0225cc0d2e40896f030b702258c112c40794f03ca701652c0b2940594702ca301e50c0f284089390449c0224d43b2680392d01c3f80e1ec070ee0387301c3780e18c0709e0384b01c2380e10c070720383801c1a8260d0070420de7b0673982b5e80dae40fd6202dbf816dec0b6ee05b7302db7816d8c096ba05b41049a0022940112fe0697e044bd8225e8112ee0a976044b981a5c8112de0516e044b1822588112ba1d95c044a88225400b27e0593e02c9d8164e80b26e0593602c998164c80725a0387f01c3d80e1dc070e60386f01c3180e174070a20383f01c1d80e0dc070660382106eb583358c096de04b6b025b3812d8c096be04b53025a68128e8112de0696e044b58225a8112ce0a966044b181a588112be0415e044a98225480927e0493e0249d8124e80926e04936024998124c80725a0386f01c3580e19c070c60385f01c2980e0fc070760383701c1980e0841bcf60ce73026bd8135cc09ac605c7f03e3d8171dc0f8e605c6f03e3181317c098ba05c5504a2a012dfc0d6fc04b7b025bd012ddc156ec04b73025b9012dbc1f6dc04b63025b1012d7c096bc04b5d0251d0228e0112fe0697e044bd8225e8112ee0a976044b981a5c8112de0316e044b1822588092be0495e024a98125480f29e0794e02ca58165280b28e0594603ca181e5080927e0493e0249e8124f0092760493a0449c8224e00926e049360449a8764d00926604932024988124c00725a0387f01c3d80e1dc070e60386f01c3180e17c070a60384f01c2580e11c070860383f01c1e80e0ec070720383701c1a80e0cc0706203821036bf02b5e815aec06d72046b6813164098a206b7e025bd02add8096e404b6d05db602ed78096ba0bb5c025ad012d64096b00bb56025aa84ed50096a404b51025a8012d380969a05a5d02d2c8169540b4a205a490252080e1b40707a0383a01c1c80e0e00906c0383504c1a00e0c40dafc0ad7a056bb01b5c811ada05b5d03dac816d540f6a205b4d0353f02a9d8174d80ba5e05d2e02e958274a804a3e01c3680e0a4070500382504c1201b5f815af40ad76036b90235b4158f406c7205e2d04f160178a40bc5002d2e8169640b4aa05a51025268168c4084600894001c3680e1340708206c6e0563502b1980d8c408c5d025268129240948a04a410251e8124a8070ba06d7e056bd02b5d80dae408d6d0262c8131440b6ba07b5902daa81ed440969a05b45021a201a9f8094f40aa760253902e978094ba0ba5c0252d012964094b00ba560252a84e950094a404a51025280129380949a0492a0449400e1b40705a0382901c1280e084178de06c6e05e3582b1a8178ce0ac6605e3181b188118ba0cb6f06db5836d9c196c60bb4f05da5812d241768e0bb43025a08329bc1b4d60da670653182e93c0b49a0ba4b03d2482e91c0b48a0ba4303d2081c8fc0c476052370191980e1bc070d60386701c3180e1740707e0383b01c1b80e0cc0705e0382b01c1380e08c1bad60cd63066378371ac1b8ce0cc630822f83d14c196de0db6b06db3832d8c1c6be0d353061a782cd2c1468e08343044b781a5b8112d60896a044b382a598112c606962044af808578112a608952044a78125381129608947044a18125081127e0793e0449d8164e81126e059360449981e4c80725a0386f01c3580e19c070c60385f01c2980e13c070960384701c2180e0fc070760383701c1980e086b28b758453ab1afd50d6ea46af4f353a71a7d34d0e904bf4325b9f12bcd894e6049f262439011fc688ee2846f032337c8adb0054d5c286a113b4a099a1c4acf42467005f01c2d93c15c070a63d04f01c218c80fc070762703701c198700bc070561102701c1180407c070260003f 18 262143 7 127 11 2047 21 2097151
def cc_67_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe7afd8c2f04bf925ede6c757c4c87b2fec6b1bc2995ba06be545b8d2fe21a680ef1edac75eb1b4c6670c5794657ad54aa84b8e51ca33f8f4c8eb2c2c090c01b124347006cc80036 0x4ebf86d7e13af6275e84ebb8ad7613ae61b5c81eb684c7b098e61316c262c84c53098a216dfc3dbd85b770f6e616d7c2dae87b5b0f6b216d5c2daa87b530f6a212d3c25a685b4580688129fc353f04a7b094f4129dc553b04a73094e4129b45d3604a5f134bc129744d2e04a5b094b412964252c04a57134ac12955f92a04a53094a412944252804a4f0949c129346cbd8e973132b6225644ca98895109286164ec3c998492b09254224a4e4940492609246124841c3f8387b070f40e1dc4c3b03873070c20e13c242703843070840e0fc3c1f0383b0706e0e0cc1c190382f0905c0e0b424160382b070520e09c1c1283823070440e0841c100381f07026271bc363709c6b138d42719c563309c630d8c40f17669b78db6b1b6cf2cd8c4da789b4b0969226d1c4da184b41924de369ac6d33c72631349e169344d2587a491348e169144d2187a418a47f0c8ee091bbe2331b2d63a58c4ca5889491328622504749d8e9331d2563a48c1c378386b070d40e19c4c3303863070a20e0fc4c1f0383b0706e0e0cc1c190382f1305c0e0ac1c1383823070440e07c1c0984c6b098d412dac25b183b4b076920ed0c1da086a6f0d4d61a99c35318fa4f0b49a3e92c3d248fa470b48a3e90c3d2084a3f094661a5ac34b18c94b112923250c44a084933192563248c1c378386b070ce0e18c1c278384b070920e10c1c20838330705e0e0ac1c13838230703e0e04c373d06d6d098f6131cc262d84c5a098b213160362b04c53098a212dfc35bf04b7b096f412ddc35bb04b73096e412d7c35af04b5d0d6b812d6c25ad04b59096b012d5c35ab04b55786a812d4c25a904b51096a00ed3c1da703b4d0d4fe1a9ec353b86a730d4be16974352d87a590d4ae16954352986a510949e1290c251f84a3d094761e8e4251b85a3509466128c434bd869730d2b62256434a98695109286124ec449c8493309262324ac64918387f070f60e1dc1c398385f070ba0e16c1c2c83857070aa0e14c1c2883849070860e1041c178382b0704e0e08c1c0f83813178de1b1b85e358ac6a178ce2b1985e3186c62098ba12dac25b184b51076860ed049d378da6b1b4ce4e98c5d2785a4d174961e9245d2385a45174861e904251f84a331b2d63a58c5ca588949172862250424998e92b1d2460e1bc1c3583867070c60e1741c198382f070560e09c1c118381f07026135bc26b686d6b0dad21359c26b284d6309ac2431ac5e3490c63178c21b16c362983b6b076d20ed8c1db084b5b096a612d0c253784a6d094d6129a42d3385a65094c6129841d2f85a5b0b4ae1694c2d2785a430947e128cc64b588969192c62258434ad8695319286124cc2c9585923070de0e1ac1c3483863070c20e17c1c2d83857070a60e13c4c2703843070840e0fc1c198382f070560e09c1c118381f07026179fc373f05e7d0daf61b5cc2eb58fd690bac617584263d84c73098d6131a4263184c61098a612dfc35bf04b7b096f412ddc35bb04b73096e412dbc2db704b6d0b6d812dac25b504b69096d012d9c2db304b65726c812d8c25b104b61096c012d7c9daf04b53096a40ed3c1da703b4d0b4f61a9e82d3c85a770b4ec169cc2d3885a670b4cc169942d2f85a530949e1290c251f84a3d09476168e4251b85a3509466128c434bd869730b2d6225a42cb185961192a61250c249d8893909266124c42c9585923070fe0e1ec1c3b83873070de0e1b41c3583869070ce0e1941c3183861070be261781c2983852070920e10c1c208382f070560e09c1c118381f070261b5ac36b185c6f0b8dc131ac263504c67098cc1318c263110c5f178bc4314c5e2904b6b096c612d4c1da583b49076860ed042d3786a6b0b4ce0e98c2d2f87a530949e129343d2587a490948e12914252184a410947e128cc34b586963192a63252c44a48c94311282124cc2c9587923070de0e1ac1c3383863070be261781c29838520709e0e12c1c2503849070900e10c1c208383f070660e0bc1c1583827070460e07c1c0986e7b0dce6135ec26b984d63098fe1b1f8263d84c7a098ee1b1d8263984c72098de4f1b8263184c62078be0f1781e2e85b7f0b6fa1adec35bd05b770d6ec16dd42db787b63096be12d4c25a784b4d096961ed2425a385b450968612d042d3f85a7e0b4fa1a9bc7d3706a630d4c41297c252f04a53094a41293c252704a4d094981292c252506a490d4901291c252306a456e4881290c252104a41094801a8fc3d1f06a3d0d2f61a5cc64b184953092962252424a1849410b2761e4cc3495889290d2461a4841c3f8387b070ee0e1cc1c378986e070c60e1881c2c83853070a20e0fc1c1d83837070660e0bc1c168382b070540e0a41c14038270d04c0e0944c1203823070420e07c1c0985d7f0dafc175ec2ebd05d7715aec175cc2eb905d6d098f6131cc262d84c59098a61314425bf86b7e096f612de825bb8ab76096e612dc825af85b5e096ba16d7025ad84b5a096b212d6025ab85b56096aa5ed5025a984b52096a212d401da783b4e0769a169fc2d3d85a770b4e616984252784a430947e128f4251d85a390946e168d4251984a311b2f63a5cc2cad889590b2a61654424a18493b11272124cc24988592b0b2460e1fc1c3d83877070e60e17c1c2e8385b070b20e15c1c2a83853070a20e1241c21838410705e0e0ac1c13838230703e0e04c7e3786c6e1b8d62b1a86e338ac661f8c61b18825b584b63076960ed241da183b410b4de1e9ac2d3387a630949e12934251f84a331b2d63a58c74a5889491d2862250424998592b0f2460e1bc1c3583867070c60e13c1c2583849070860e1041c198382f070560e09c1c118381f07026135ec26b984c7f0d8fc131ec263d04c77158ec131cc263903c5f078bc0f1742dbf87b7b0b6ee1edcc2db684b5f096a612d3c25a684b4b0f69212d1c2da284b43096821e9fc353f07a7b0f4f41e9dc553b07a730d4e4169b4252f84a5e094a612948252784a4e0949a12930252584a4a0f4921e920252384a460f48ad0910252184a4209482129006cbd8e973092a61252c44a48494309282164ec3c998792b112521e48c3c908387f070f60e1dc1c3983859070a60e1441c1f8383b0706e0e0cc1c178382d070560e0a41c1383825070460e0841c0f838131bad6ed58c263584c63098a612dbc35b704b6b096d412d9c55b304b63096c412d7dd1af04b53096a40ed3c1da703b4d704de369ac6d33b62636a4becc94c252784a430947e128f4251d87a390946e168d4251984a311b2d63a58c74a98494309276224e42499849311d2563a48c1c378386b070ce0e18c1c2f8985e070a60e1481c2483843070820e0bc1c1583827070460e07c1c0986a6f0d4d61a99c35318fa3f0b47a3e8ec3d1c8fa370b46a3e8cc3d188696b0d2c6324ec449c8c93311262324ac64918386f070d60e19c1c318383f0707a0e0ec1c1c838370706a0e0cc1c188382f070560e09c1c118381f070261b9e836b686c7a0d8e42f180362d314580d8a41b14035ad04b580d4fe1a9ec353b86a730d4be16974352d87a590d4ae16954352986a510b49a1e90434bd869730d2b62256434a98695111282324ac64918387f070f60e1e81c3b86876070e60e17c1c2e8385b070b40e1641c2c038570d0ac0e1544c2a03853070a20e1341c188382f070560e09c1c118381f070262f5885db786b6e176d62ada85db38ab66176c61ad889d378da6b1b4ce4e98c5d1f85a3d174761e8e45d1b85a35174661e8c46cb58e96317276224e45c99889311d2563a48c1c378386b070d40e19c4c3303863070ba0e0fc1c1e8382f070560e09c1c118381f070261b5ac36b186b630d6c442d7c5daf10b53176a4169ac2d3385a630b4be1694c2d1f85a3d0d2d61a58c64a98c93b11272324cc44988592b0b2460e1bc1c3583867070c60e17c1c298383f0707a0e0ec1c1c838370706a0e0cc1c188382f070560e09c1c118381f07026179fc373f05e7d0daf61b5cc2eb58fd690bac617584363d06c720b8d4b91a02e3105c60278a4169ec353d05a790b4ee169d82d3985a710b4ce169982d3285a5f0b4a6169342d2605a410f4801a5ec34b98596b112d21658c2cb08c95311282164ac2c918387f070f60e1e81c3b86876070e60e1bc1c368386b070d40e1a41c34038670b0cc0e1944c3203863070c20e17c1c298384d070620e0bc1c1583827070460e07c1c0986d6b0dac616d8c2db110b5f176bc42d4c5da905a6f0d4d61699c2d2f87a530f4661e8c434b586963192a6324ec449c8c93311262164ac3c918386f070d60e1a81c3386866070c60e17c1c298383f0907c0e0f41c1d838390706e0e0d41c1983832070620e0c01c178382b0704e0e08c1c0f838130dcf61b9cc36bd06d7227ac416dfc2dbe86b7b0d6f416ddc35bb05b750b6de1ed8c2dae85b5c0f6a21ed402d3f85a7e0b4fa1a9bc7d3706a630d4c41a975612e06a510d4a01a8fc3d1f06a3d0d2f61a5cc64b1889510b2761e4cc3495889290d2461a4841c3f8387b070f40e1dc343b03873070de0e18c1c2e838410707e0e0ec1c1b838330705e0e0b41c158382a070520e0a01c13868260704a260901c11838210703e0e04c2ebf86d7e0baf6175e82ebb8ad760bae6175c82eb68ac7a0d8e417168be2c05c520b8a0169fc2d3d85a770b4e6169842d2685a411b2f63a5cc2cad889590b2a61654444a08592b0b2460e1fc1c3d8387a070ee261d81c398385f070ba0e16c1c2c83857070aa0e14c1c288384d070620e0bc1c1583827070460e07c1c098fb6f0d6dc36dac55b50db67156cc3ed8c35b105a6f0f4d61699c3d318d96b1d2c63a4ec449c8e93311262164ac3c918386f070d60e1a81c3389866070c60e0fc1c1e8383b070720e0dc1c1a83833070620e0bc1c1583827070460e07c1c098ad7a0dae416dfc3dbd85b770f6e616db42dae87b510f4fe1a9f83d3d87a7a0f4ee2a9d83d3986a720b4da1e975492e07a510f4a0365ec74b9889510b2761e4cc3c95889290f2461e4841c3f8387b070f40e1dc4c3b03873070ba0e1041c1f8383b0706e0e0cc1c178382d070560e0a81c14838280704e1e0981c1289824070460e0841c0f838131bad6c158c563506c625e8a4b49bc6d358da67564c6a897d412985a4d0f482365ac74b18e953112823a4ac74918386f070d60e1a81c3389866070c60e17c1c298384d070620e0bc1c1583827070460e07c1c0986c6b0d8d41adbc35b586b670d6c63ed3c7da584b491f68e3ed0c25a085a6f0d4d61699c353185a4f0b49a0e92c1d2483a470748a0e90c1d2085a3f0f476168dc3d198696b0d2c63252c44a48c94311282324ec64998592b0f2460e1bc1c3583867070c60e13c1c268384b070920e11c1c2283843070820e0fc1c1d83837070660e0ac1c15038270b04c0e08c1c0f838130dcf41b5b4363f86c7b0d8ee1b1cc362f86c5b098b21b15c362984c510b6fe1adec2dbb86b730b6be16d7435ad86b5a0f6b21ed602dab86b560b6aa16d5035a986b510b69e1ed2c2da387b430d4fe1a9f8353d86a7a0d4ee1a9d8353986a720d4be1a978352e86a5c0d4b61a9683d2c87a580d4ae1a9583d2aa62540d4a61a948352886a500f49e129383d2587a470f486129081d1f83a3e0747a1a5ec34b98695b112b21a54c34a88c94b19286164ec3c998792b112521e48c3c908387f070f60e1dc1c398385f070ba0e16c1c2c83857070aa0e14c1c288384f070960e11c1c218383b070740e0e41c1b85836070660e0c41c13858260704a0e07c1c0984d6f09adc1b5ac36b506d670dacc1b58c26b106c6b0d8c64316c5e2c90c53178a2169bc353585a670d4c60e96c1d2c85a4f0f4861a5ac34b18c95b112b23254c44a88c9430b2561e48c1c378386b070ce0e18c1c2b838550709e261381c2183842070560e0a81c1385826070460e07c1c0984e7e0daf61b5cc7eb486c7a0b6fe1adec2dbb86b730f6d216d942daf87b530d4fe1a9f8353d86a7a0d4ee1a9d8353986a720f4d21e9a03d32a42640f4be4e9783d2987a520747e0e8f81d1e8697b0d2e6225a464a98593b0f2661e4ac4494879230f2420e1fc1c3d83877070e60e1a41c328385f130bc0e14c1c290383b070740e0e41c1b85836070660e0c41c13858260704a0e07c1c0986d6b0dac6131ac1e3184c530d6d61ada835b386b660d6c642d7c5daf10b53176a412d3c25a704b4309684169bc353585a670d4c61697c3d2984a4f09486128fc251e83a3b074720e8dc1d1a83a33074621a5ac34b18c95309286324ec449c8c93311262164ac3c918386f070d60e19c1c318385f130bc0e14c1c290384f070860e0fc1c1e8383b070740e0e41c1c038370b06c0e0d41c19838310705e0e0ac1c15038270b04c0e08c1c0f838130dcf61b9cc26bd84d7a0daec1358c26378fc6e098c613188262f84c5e098ba16dfc35bd85b770d6e616dbc3db184b5f096a612d3c25a684b4b0f69212d1c2da284b43096821a9fc353f06a7b0d4f41a9dc353b06a730d4e41e9bc9d3707a630f4c41297c252f04a53094a41293c252704a4d094981292c252507a490f4901291c252307a45444881290c252104a41094800e8fc1d1f03a3d0d2f61a5cc64b184953092962252424a1849410b2761e4cc3c95889290f2461e4841c3f8387b070ee0e1cc1c378986e070c60e1881c2f838530709e0e1341c258384a070920e1201c23848460708a261101c2183841070760e0e81c1c838370b06c0e0cc1c18838270b04c0e0941c0f838130dafc2b5d82dbf87b7b0b6ee1edcc3dac85b550f4fe1a9f83d3d87a7a0f4ee2a9d83d3986a720f4b21e9603d2a95a540747e0e8f81d1e8d97b1d2e6225642c9d879330f256224a43c9187921070fe0e1ec1c3b83873070b20e1541c1d8383a070720e0dc2c1b03833070620e09c2c13038250703e0e04c263584c631f6de1adb86db58ab6a1b6ce2ad987db186b620b4de1e9ac2d3387a630949e1290c251f84a3d074760e8e41d1b83a35074660e8c46cb58e963092863a4ec449c8e93311262164ac3c918386f070d60e19c1c318384f070860e0fc1c1e8383b070720e0dc1c1a83833070620e0ac1c15038270b04c0e08c1c0f83813 18 262143 7 127 11 2047 19 524287
def cc_67_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf981fe78bbaf2071945d2b099dc7b1aa15ef46b4a95565329814d08289ce43269363498c18517e44cee4e5c21ab1f655c8769cdc519209c17131c664a5947f950c6391404c198e81b1800036 0x2b5a81e3509c5d094a212934252484a4509482128f444a48894109254124981c2e8384d158b61b14c1dad9fb4f3f6861297c252e84a5b094ae12954252984a4f09486128fc251e84a3b0946e128d425198a95b0d2a63a50c749d8e93309256124a8249304923070be1a1781c2d83853070a40e13c4c2703843070840e0fc1c178382b070540e09c2413038230703e0e04c1eb783d6e07ada271ac4e3489c63bc8c22b16c362989b62ba6c0129bc253684a6b094d21299c253284a63094c21297c252e84a5b094ae12954252984a4f09486128f44cb70996b112d22658c4cb108961a42c02a56c34a98e94309256124a8249304923070de1a1b81c368385f0d0bc0e16c1c2c83853070a40e1441c278984e070860e1081c178382b070540e09c2413038230703e0e04c26b784d6e07ad60f5a81eb383d6607ac60f588563586c63318b62f164c6298bc51096d612d8c25ad84b59096a612d4425a185a6f0f4d61699c353185a5f0b4ba1e96c2d2b85a550b49e1e90c251f83a33152d61a58c74af0e95b112b23a54cc4a908951112a03a50c24998592b0f2460e1bc1c3583867070c60e17c1c2e8385b070b20e15c1c2a83853070a20e13c1c218383f070660e0bc1c1583827070460e07c1c0983e7f07cfc0f9f44ebd89d7913ae77d5c456b586d63138fc131ec263c84c73098e4131c4263804c6b098c61314c2dbf89b7e0b6fa16df03dbd87b790b6ee16dd43db987b720f6e21edc02db787b6b0b6ce1ad8c2daf87b530969e12d342da2dc344094fe269f8253edb27c094f6129e8253c84a78094ee269d8253a89a74094e6129c8253884a70094de1a9b8253686a6c094d6129a825338aa66094ca2a990253184a62094be3e978252984a520949e1293825268997e132f6225e44cb989972112e3445c054b5869631d2a61250c2c9d8793309256124a844949c9280924c1248c24908387f0d0fc0e1f41c378686e070d60e1a41c3183862070c20e17c4c2f03853070a40e13c1c218383f070760e0e81c1b85836070660e0bc1c168382b070540e0a41c14038270904c0e0944c1203823070420e07c1c0986c6e158cc1a9bc55358aa670d4c61e9242d228396b072ce0e58c44a4889451125e224ac449388923070de0e1ac1c31838490708a0e0bc1c1583827070460e07c1c0b8881607026131ac263184b6f0d6dc12dac25b504b67156cc12d8c25b106a6f154d62a99c353184a4f09486128fc251e84a3b0f472128dc2d1a84a33094620e5ac1cb3839630929e1250c249f8493d09276224e4249b8893509266124c444978892b1124e2248c1c378386b070c60e13c1c218383f0707a0e0ec1c1d03839070700e0dc241b03835130680e0cc1c188382f070560e09c1c118381f0702e220581c0985c6f0d8dc171ac2e3505c67158cc1718c2e3105c5d0d6de2adac55b386b630b69e16d2c25a485b470b68612d042d3785a6b0b4ce1698c2d2885a3f0b476168dc2d198396b072ce0e58c2ca78594d0b296225242ca3889450b28616504449f8893b1126e224cc2c978592b0b24e1648c1c378386b070c60e13c1c268384b070920e11c1c2283843070820e0fc1c1d83837070660e0bc1c1583827070460e07c1c0b88816070261b1bc56358ac670d8c616dbc3db585b670d6c616d742da787b4b0b68e1ed0c353786a6e0f4d61e9a83d338aa660d4c61a9882d2e87a4f0949c1e92c3d2387a43094840e5ac1cb3839631129e2252c44a3889430f27e164ec2c9b879330f25e1e4b43c95889290f24e224943c9187921070de0e1ac1c318384f070960e11c1c218383f070760e0dc1c198382f0705a0e0ac1c1503829070500e09c3c1303825130480e08c1c108381f0702e220581c098ad6b0dac6131ac263184c53096de1adb825b584b6a096ce2ad9825b184b62096be3ed7825a984b520969e12d3825a685a6f0b4d61699c2d3185a5f0b4a616924252184a41072d60e59c1cb18895f112a61253c24a18493f0927a124ec449c849371126a124cc24988592f0b2561649c2c918386f070d60e19c1c318385f070a60e13c1c218383f0707a0e0ec1c1d03839070700e0dc241b03835130680e0cc1c188382f070560e09c1c118381f0702e220581c098ad6b0dac616dbc3db585b670d6c616d7c3da985b4d0d4dc2a9987d2f04a3e072d60e59c1cb18895f112a61e4fc2c9d859370f266224a444928386f070d60e18c1c2f838530707e0e0ec1c1b83833070520e0a01c12898240703e0e05c440b0381315ad61b58c563506c621f8a4169bc2d3585a670b4c61697c2d2984a4d0b463488c01cb583967072c62257c44a98894d11282164bc2c95859270b2460e1bc1c3583863070be0e14c1c26838410705e0e0ac1c13838230703e0e05c440b03813158b61b14c252f84a5b094ae1294c252784a430947a0e56c1cab839531129e2250c24978492b092541249c249304923070be0e16c1c298384f070860e0bc1c1583827070460e07c1c0b88816070262b5ac36b184c6b098c61314c2db787b6b0b6ce1ad8c2daf87b530969e12d342da2d2344094de1a9b8253584a6a094ce2a998253184a62094be3e978252984a520949e1293825268396b072ce0e58c44af889530929e1250c3c9f8593b0b26e1e4cc24978492d09256124a84494889280924e1249844928e92409246124841c378386b070ce0e18c1c2f838530709e0e10c1c1f8383b0706e0e0cc1c178382d070560e0a41c1383825070460e0841c0f838171102c0e04c562d86c530d6be2ad6c55ab86b53b269f60d0c352f8aa5b154ae1a94eb927d6243aa47f508ee991bd1233072b60e55c1ca98894f11286224fc449d8893711266224bc449588927112460e17c1c2d83857070a60e13c1c218383f070760e0dc1c198382f070560e09c1c118381f0702e220581c0983d6f07adc0f5b44e3589c69138c7bd184562d86c53136de26dac25b489b67136c612d8435af8ab5b156ae1ad4f71a7ec343134de169b44d3587a69134ce169944d3187a610d4be2a96c552b86a53d649fa490f311fe323bc046f688cc4cb70996b112d22658c4cb108961a02c02a56c34a98e9431d2763a4cc74958e923070de1a1b81c368385f0d0bc0e16c1c2c83853070a40e1441c278984e070860e1081c1f8383b070740e0dc4c1b038330705e0e0ac1c15038271304c0e08c1c0f838130dade1b5b426b584d690dace1b59436b184d61214de169b4853587a69214ce16994853187a610d4be1a96c352b86a53192d6225a464b1889610d2b61a54c64958c923070be0e16c1c2b838530705e0e0ac1c13838230703e0e04c273f06c7f0d8fc1b1ec363d06c770d8ec1b1cc363909c69138d027196723203c5d0d6f41a9fc353d86a770d4e61e9a42d3289a4f0b49a2692c3d2489a470b48a2690c3d208697b0d2e6225a44ca588949132862250464958c923070fe0e1ec1c3d038770d0ec0e1cc1c3483868070ca261901c288382f1305c0e0ac1c1383823070440e07c1c0986d6b0dad41b59c36b306d63096d612d6c25ac84b53096a21a9bc353586a670d4c64297c2d2e90a5b0f4b24295c2d2a90a530f4a2128fc25198696b0d2c63256c44ac8c953112a2124cc64958c923070de0e1ac1c35038670d0cc0e18c1c29838510707e120f81c19838320705e260b81c1583827070460e0881c0f838130dafe1b5f836bd86d7a0daee1b5d836b986d7207ada131ec263d06c76098b613164262984c51096be26d7825ae89b5c096b612d6825ac84b58096ae26d5825aacc354096a612d4825a884b500969e12d3825a686a7f0d4f61a9dc353989a5f0b4ba2696c3d2c89a570b4aa2694c3d2884a4f09486128fc251e84a3b0f472128dc2d1a84a33094621a5ec34b98995b112b22654c44a88494309276224e4249984931192563248c1c3f8387b070f40e1dc343b03873070c20e13c242703843070840e0fc1c1e8383b070740e0e41c1c038370906c0e0d44c1a03833070620e0bc4c170382b0704e0e08c1c110381f070261b5bc36b686d6b0dad21b59c36b286d630dac242dbc85b584b69216ce42d8c25b086b5f0d6b61ad5c35a985a6f0b4da169ac2d3485a670b4ca1698c2d3085a5b0b4ae1694c2d1f85a3b0b46e168cc64b588969192c62258434ad8695319276324cc2c9585923070c60e1841c2f8385b070ae0e14c1c1f8383b0706e0e0cc1c178382b0704e0e08c1c0f838130bcfe1b9f82f3e86c7f0d8fc1b1ec363d06c770d8ec1b1cc363905c6f0b8dc171b42e3605c6b0b8d4271a44e3405c670b8cc27196523205c630b8c4171842e3003c5d0d6fe1adec35bb86b730b6de16dac25b485b670b6c612d844da789b4b0969226d1c4da184b410b4f61a9e82d3c85a770b4ec169cc2d3885a670b4cc169942d2785a4d0b496169242d2385a450b486169042d1f85a3b0b46e168cc34bd869730b2d6225a42cb18596113296225244ca18894119276324cc2c9585923070fe0e1ec1c3d038770d0ec0e1cc1c378386d070d60e1a81c3483868070ce161981c3289864070c60e1841c288383f1307c0e0ec1c1b83833070640e0bc2c170382b0704e0e08c1c110381f07026175bc2eb706d6b0dad41b59c36b306d630bac41adbc35b586b670d6c642d7c85ad84b59216ae42d4c25a885a6f0d4d61699c2d2f85a5d0f4b61e9642d2b85a550f4a61e9442d1f87a3b0b46e1e8cc34b586963192b62256464a98895119276324cc2c9587923070de0e1ac1c35038670d0cc0e18c1c29838510707e260f81c1d83837070660e0c81c178782e070560e09c1c11838220703e0e04c36bf86d7e0daf61b5e836bb86d760dae61b5c81eb686c7f0d8f61b1dc363989c5f138b6131644e2b89c53098a216dfc2dbe86b7b0d6f416ddc35bb05b750b6be16d743dad87b590b6ae16d543da987b510b69e1ed2c2da387b430b4fe169f82d3e86a5f134bc1a9744d2e06a5b0d4b41a964352c06a57134ac1a956412a06a530d4a41a944352806a4f0949c1a92c352386a43094841a8fc3d1f06a3d0d2f61a5cc4cad88959132a62254464a58c9430b2761e4cc3495889290d2461a4841c3f8387b070f40e1dc343b03873070c20e13c4c270384b0708e0e10c1c210383f0f07c0e0ec1c1b83833070640e0bc1c168382b070540e0a41c14038270d04c0e0944c1203823070420e07c1c099ad6f0dadc375ac56b50dd6715acc6b58c36b104b6b096c612d6c25ac84b53096a2169bc2d3585a670b4c61697c2d2d85a590b4a61694425198d96b1d2c63a56c44ac8e953112a2124cc2c9585923070de0e1ac1c3503867130cc0e18c1c29838510707e120f81c19838320705e0e0ac1c13838230703e0e04c4ebf86d7e13af6275e84ebb8ad7613ae61b5c81eb684c7b098e61316c262c84c53098a212dfc35bf04b7b096f412ddc55bb04b73096e412d7c4daf04b5d136b812d6c25ad04b59096b012d5c4dab04b558c6a812d4c25a904b51096a012d3c25a704b4d0b4fe169ec2d3b85a730b4be169742d2d85a590b4ae169542d2985a510b4921290c25208d97b1d2e62656c44ac89953112a21250c249d8893909266124c42c9585923070fe0e1ec1c3d03877130ec0e1cc1c308384f0909c0e10c1c210383f0707a0e0ec1c1d03839070700e0dc241b03835130680e0cc1c188382f0b05c0e0ac1c1383823070440e07c1c099ad6f0dadc375ac56b50dd6715acc6b58c36b105a6f0f4d61699c3d3185a5f0b4ba1296c252c85a570b4aa1e94c25288d96b1d2c63a56c44ac8e953112a2164ac3c918386f070d60e1a81c3389866070c60e0bc3c170382b0704e0e08c1c110381f07026275fc36bf09d7b13af4275dc56bb09d730dae40f5b42dbf87b7b0b6ee1edcc2daf85b5d0f6b61ed642dab85b550f6a61ed442da686a7e154ec269784d2e09a56884a8128f86cbd8e973132b6225644ca9889510b2761e4cc44948387f070f60e1e81c3b89876070e60e1841c1f8783e070760e0dc1c1983832070520e0a01c12898240703e0e04cd5b786b6e1b6d62ada86db38ab66356c61ad882d3785a6b0b4ce1698c251f84a3d0b476168e42d1b84a350b466168c46cb58e9631d276224e47499889310b2561648c1c378386b070ce0e18c1c178382b0704e0e08c1c0f8381313afe1b5f84ebd89d7a13aee2b5d84eb986d7207ada2b1e8363909c5a848b0271484e2805a7f0b4f6169dc2d3985a5f0b4ba1696c2d2c85a570b4aa1694c2d2884a4d0b463008c06cbd8e973132b6225644ca98895111282164ac2c918387f070f60e1e81c3b89876070e60e1841c268984c070820e1001c178582e070560e09c1c11838220703e0e04c4e3786c6e138d6271a84e338ac66138c61b1881e2e84a6f094d61299c253184a5d0949e12934252584a490948e12914252184a410947a365ac74b18994b112922650c44a08492b092541249824918386f070d60e1a81c3389866070c60e1441c178482e070560e09c1c11838220703e0e04cd6b786d6e1bad62b5a86eb38ad6635ac61b58825b584b63096b612d6425a984b510b4de1e9ac2d3387a630b4be169742d2b85a550f4a6128fc6cb58e9631d2b62256474a98895109266164ac3c918386f070d60e1a81c3389866070c60e14c1c29038510707e120f81c19838320705e1e0b81c1583827070460e0881c0f83813 19 524287 8 255 11 2047 19 524287
def cc_67_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x89d510f0960a283fbb17bb78f12c9caef3626765dcebe7a96d5f2ba4153d6e997c920e4224ba410727b4d8dbb617c762bb7a487e085178e648153f22726842d7061490a9320ead00be30002f 0x6d7e0ad7605b7f07b7b05b7707b7307b5905b5505a3a0797f0697e0797b0797a079770a9760797306972079590795807955159540592d0c87f0387b0e8770387303859098550783f0383b05837038330781f0781d0381b038190781709815038130381104c6b04c630cb6f06b6e24b6b0ab6a24b670ab660cb6306b6205a6f07a6b05a6707a6304a4f04a4304a3f04a3d0592a0c86f0386b0e867038630484f038430e83f0983d0383b038390e8370983503833038310782f0382b058270382304d7b04d7304c7f06c7e04c7b04c7a04c770ac7604c7304c7205b7f07b7b05b7707b7304b5f04b5304b4f04b4d04b4b07b4904b4705b4504b4304b4105a3a0797f0697e0797b0797a079770a97607973069720495f0495e04953049520494f0494e0494d0494c0494b0494a07949079480494704946079457d144049430494204941049400592d0c87f0387b0e877038730485f038530484f0484d0384b03849048470984503843038410783f0383b05837038330781f0781d0381b03819078170981503813038110bd6a0bc6f06c6e0bc6b0ac6a0bc670ac660bc6306c6207c5d0cb6f12b6b12b670cb630bb4f0bb4b04b490bb470bb4304b4105a6f07a6b05a6707a6307a5105a3f07a3b05a3707a330c86f0386b0e867038630b84f0984d0384b038490b8470984503843038410e83f0383b0e837038330782f0382b05827038238556b0cd630cc6f8246b7f4670cc637e45f7c45305b6f07b6b05b6707b6305b5f07b5305b4f07b4b05b4707b4305a3a0796f0696e0796b0796a079670a96607963069620795f7b15e07953079520794f0494e0794b0794707943049420592d0c86f0386b0e867038630e85f038530e84f0384b0e847038430783f0383b05837038330781f0781d0381b038190781709815038130381103e7f03e7e03e7d06c7e06c7606c6e06c6c06c660dc6406a7f06a7b06a7706a7306a6f05a6d06a6b07a6906a6705a6506a6306a6107a4905a450697b069730696b089690696306961089490c92b0c9230387b0387a038790387706876038730387103867068660386503849038450382f0382b03827038230381f0381303e7f03e7e03e7d04c7b04c7304c6b04c6904c6304c6104b7f06b7e04b7b04b7a04b7706b7604b7304b7204b6f06b6e04b6d06b6c04b6b04b6a04b6904b6804b6706b6604b650db6404b6304b6204b6104b6006a7f06a7b06a7706a7306a6f05a6d06a6b07a6906a6705a6506a6306a6104a4f04a4304a3f04a3d04a3b07a3904a3705a3504a3304a310697b069730696b089690696306961049430493b0893904933049310c92b0c9230387b0387a03879038770687603873038710386706866038650384f038430383f0383d0383b03839038370383503833038310382f0382b03827038230381f0381303e7f03e7e03e7d05c7f06c7e05c7b05c7a05c7706c7605c7305c7205c6f06c6e05c6d06c6c05c6b05c6a05c6905c6805c6706c6605c650dc6405c6305c6205c6105c6005c5d06b7f06b7b06b7706b7306b6f06b6b04b6906b6706b6304b6105b4f05b4b04b4905b4705b4304b4105a7f05a7b05a7705a7305a6f05a6d05a6b05a6905a6705a6505a6305a6105a5105a3f05a3b05a3705a330697b069730696b0896906963069610594b0894905943059410c93b0c9330592b059230387b0387a03879038770687603873038710386706866038650384f0384d0384b03849038470384503843038410383f0383b03837038330382f0382b03827038230381f0381303e7f03e7e03e7d06c7f06c7b06c7706c7306c6f06c6b04c6906c6706c6304c6105b7f06b7b05b7706b7305b6f05b6d06b6b07b6905b6705b6506b6306b6105b5d05b4f07b4b05b4707b4306a7f06a7e06a7b06a7a06a7706a7606a7306a7206a6f06a6e06a6d06a6c06a6b06a6a07a6907a6806a6706a6607a650da6406a6306a6206a6106a6005a5d07a4f04a4e07a4b07a4707a4304a420697b069730696b0896906963069610c94b0c9430593b079330792b0892907923079210387b0387a03879038770687603873038710386706866038650384f0384b03847038430383f0383b03837038330382f0382d0382b03829038270382503823038210381f0381303e7f03e7e03e7d06d7b06d7306d6b0dd6906d6306d6104c7b04c7304c6b04c6904c6304c6104c5304b7f06b7e04b7b04b7a04b7706b7604b7304b7204b6f06b6e04b6d06b6c04b6b04b6a04b6904b6804b6706b6604b650db6404b6304b6204b6104b6004b5f0fb5e04b5304b5204b4f04b4e04b4d05a7f05a7b05a7705a7305a6f05a6d05a6b05a6905a6705a6505a6305a6105a5f05a5305a4904a4304a410697b069730696b0896906963069610c953049430493b0893904933049310592b059230387b0387a03879038770687603873038710386706866038650385f038530384f038430383f0383d0383b03839038370383503833038310382f0382b03827038230381f0381303e7f03e7e03e7d06d7b06d7306d6b0dd6906d6306d6105b7f06b7b05b7706b7305b6f05b6d06b6b07b6905b6705b6506b6306b6105b5f07b5305b4d06a7e06a7606a6e06a6c06a660da640fa5e04a3e0697b069730696b0896906963069610c9530593b07933089290387b0387a03879038770687603873038710386706866038650385f038530383f0383b038370383303829038250381f0381303e7f03e7e03e7d06d7b06d7306d6b0dd6906d6306d6106c7a06c7206c6a0dc6806c6206c600fc5205a7f05a7b05a7705a7305a6f05a6d05a6b05a6905a6705a6505a6305a6105a5f05a5304a4d05a31722300697b069730696b0896906963069610c953089410592b059230387b0387a03879038770687603873038710386706866038650385f038530384d0984c03841038400382f0382b03827038230381f0381303d6f03d6e03d6d06c6b06c6306c5b0dc5906c5306c5104a6f04a6d04a6b04a6704a6504a6304a5f04a5d04a5b04a5904a5704a5504a5304a5104a4f04a4304a3d0696b069630695b0895906953069510c9430492b0492a04926049230386b0386a03869038670686603863038610385706856038550384f038430382f0382b03827038230381f0381303e7f03e7e03e7d06d7b06d7306d6b0dd6906d6306d6104c7b04c7304c6b04c6904c6304c6104c5305b7f06b7b05b7706b7305b6f05b6d06b6b07b6905b6705b6506b6306b6105b5f07b5304b4f04b4d05b457234404a7f06a7e04a7d06a7c04a7b04a7a04a7706a7604a750aa7404a7304a7204a6f06a6e04a6d06a6c04a6b04a6a04a6904a6804a6706a6604a650da6404a6304a6204a6104a6004a5f0fa5e04a5304a5204a4f04a4e04a4d0697b069730696b0896906963069610c953049430593b079330492b0492a089291c9280492604923049210387b0387a03879038770687603873038710386706866038650385f038530384f038430383f0383b03837038330382f0382d0382b03829038270382503823038210381f0381303d6f03d6e03d6d06c6b06c6306c5b0dc5906c5306c5106b6f06b6b06b6706b6306b5f06b5b04b5906b5706b5304b517934f7834306a6f06a6b06a6706a6306a5f05a5d06a5b07a5906a5705a5506a5306a517724f762437523f7423b73237712330696b069630695b0895906953069510c9430c93b0c9330c92b0c9230386b0386a03869038670686603863038610385706856038550384f038430383f0383b03837038330382f0382b03827038230381f038130ad6a03c6b03c6a09c5d06b6f0ab6b0ab6706b630bb510bb4f0bb4b04b490bb470bb4304b4106a6f0aa6b0aa6706a630ba510ba4f05a4d0ba4b07a490ba4705a450ba4307a416823f6523b622375f2330a96b069630b94b089490b943089410e93b0e9330e92b0e9230386f0386b038630385d0384f0384d0383f0383b03837038330382f0382b03827038230381f0381303e7f03e7e03e7d09c7e15c7c09c7609c7406c6e0ac6609b7204b7009a7f05a7d09a7b07a7909a7705a7509a7307a7106a6f0aa6b0aa6706a6307a4905a450997e0997b08979099730997208971591700a96b06963089490e92b0e9230387f0687e0387d0386f0686e0386b0386903863038620386103849038450382f0382b0382a0382709826038230381f0381304d6f04d6e03d6b03d6a03d6703d6603d6303d6204b6b04b6306a6f0aa6b0aa6706a630fa5f05a5d0fa5b07a590fa5705a550fa5307a5104a3f04a330a96b069630e95b089590e95308951049330e92b0e9230386f0386b038630385f0385d0385b03859038570385503853038510383f038330382f0382b0382a0382709826038230381f0381303e7f03e7e03e7d09d720bd7009c7e04c7b04c7904c7304c7204c7104c7004c6b04c6304b7f09b7e04b7d6d37c04b7b04b7a04b7904b7804b7709b7604b7509b7404b7304b7204b7104b7004b6f06b6e04b6b04b6a04b670ab6604b6304b6209a7f05a7d09a7b07a7909a7705a7509a7307a7106a6f0aa6b0aa6706a6304a4f04a4304a3f04a3d04a3b07a3904a3705a3504a3304a310997e0997b08979099730997208971581700a96b06963049430493b0893904933049310e92b0e9230387f0687e0387d0386f0686e0386b038690386303862038610384f038430383f0383d0383b0383a03839038380383704836038350983403833038310382f0382b0382a0382709826038230381f0381303e7f03e7e03e7d05c7f09c7e05c7d17c7c05c7b05c7a05c7905c7805c7709c7605c7509c7405c7305c7205c7105c7005c6f06c6e05c6b05c6a05c670ac6605c6305c6205c5d09b7f09b7b04b7909b7709b7304b7106b6f0ab6b0ab6706b6305b4f05b4b04b4905b4705b4304b4105a7f05a7e05a7d05a7c05a7b05a7905a7705a7505a7309a7205a7107a7005a6f05a6b05a6705a6305a5105a3f05a3b05a3705a330997e0997b08979099730997208971571700a96b069630594b0894905943059410e93b0e9330592b059230387f0687e0387d0386f0686e0386b038690386303862038610384f0584e0384d0584c0384b038490384703845038430384203841038400383f0383b0383a0383709836038330382f0382b0382a0382705826038230381f0381306d6f06d6e03d6b03d6a03d6703d6603d6303d6206b6f0ab6b0ab6706b630fb5f0fb5b04b590fb570fb5304b5105a6f07a6b05a6706a6305a5705a5505a3f07a3b05a3707a330a96b069630e95b089590e953089510e93b0e9330592b079230386f0386b038630385f0385d0385b03859038570385503853038510383f0383b0383a0383709836038330382f0382b03827038230381f0381303e7f03e7e03e7d09d720bd7009c7f09c7b04c7909c7709c7304c7106c6f0ac6b0ac6706c6305b7f09b7e05b7d05b7c07b7b07b7905b7705b7507b7307b7207b7107b7005b6f07b6b05b6706b6305b5d05b4f07b4b05b4707b4307a7f09a7e07a7d6a27c07a7b07a7a07a7907a7807a7709a7607a7509a7407a7307a7207a7107a7006a6f06a6e07a6b07a6a07a670aa6606a6306a6205a5d07a4f04a4e07a4b07a4707a4304a420997e0997b08979099730997208971561700a96b069630e94b0e9430593b079330792b0892907923079210387f0687e0387d0386f0686e0386b038690386303862038610384f0384b0384a0384709846038430383f0383b0383a0383705836038330382f0382d0382b0382a03829038280382707826038250982403823038210381f038130ae7a03d7a09d6d04c6104c5904c5106b7e04b7a0ab7604b7204b6d0bb6c0bb5e04b5d0bb5c04b5a04b5904b580bb5604b5513b5404b5204b5104b5004b4e04b4d05a6105a5d05a5905a5505a5105a4904a41089590895108939049310386d0385d0383d0383a03839038380483603835098340383104d6f04d6e03d6b03d6a03d6703d6603d6303d620ac6b06c6321c5b0bc5921c530bc5104b6b04b6304b5b04b5904b5304b5104b4305a6f05a6b05a6705a6305a5b05a5905a5705a5305a5105a4f05a4303a3f05a3904a3304a310a96b069630e95b089590e953089510e943049330592b059230386f0386b03867038630385f0385d0385b03859038570385503853038510384f0984e03843038420383f038330382f0382b0382a0382705826038230381f0381303e7f03e7e03e7d09d7b09d7909d73685710ad6b06d6304c7b04c7904c7304c7104c6b04c6304c5304b7f09b7e04b7d6737c04b7b04b7a04b7904b7804b7709b7604b7509b7404b7304b7204b7104b7004b6f06b6e04b6b04b6a04b670ab6604b6304b6204b5f0fb5e04b5304b5204b4f04b4e04b4d05a7f05a7e05a7d05a7c05a7b05a7905a7705a7505a7309a7205a7107a7005a6f05a6b05a6705a6305a5f05a5305a4904a4304a410997e0997b08979099730997208971551700a96b069630e953049430493b0893904933049310592b059230387f0687e0387d0386f0686e0386b038690386303862038610385f0985e03853038520384f038430383f0383d0383b0383a03839038380383704836038350983403833038310382f0382b0382a0382705826038230381f038130ae7a03d7a09d6d07b6105b5d07b5905b5507b5105b4d06a7e0aa760ba6c0ba5e0ba5c0ba5613a5404a3e0895908951089290386d0385d0382903828038250982403d6b03d6a0ac6b06c6318c5b0bc5918c530bc5105a6f07a6b05a6706a6305a5f05a5d07a5b04a5905a5705a5504a5304a5105a4f07a430a96b069630e95b089590e953089510e9430592b079230386f0386b038630385f0385d0384f0984e03843038420382f0382b03827038230381f0381303e7f03e7e03e7d09d7b09d7909d73655710ad6b06d6309c7204c7005b7f05b7d07b7b07b7905b7705b7507b7307b7105b6f07b6b05b6706b6305b5f07b5305b4d09a7e6427c09a7609a7406a6e0aa660fa5e04a3e0997e0997b08979099730997208971541700a96b069630e9530593b07933089290387f0687e0387d0386f0686e0386b038690386303862038610385f0985e03853038520383f0383b0383a038370583603833038290382803825098240381f038130ae7a03d7a09d6d0ac7a06c720bc600bc5a13c580bc520bc5005a6105a5d05a5905a5505a5104a4d05a315e2300895908951089410386d0385d0384d038410ad6b06d6303b6b03b6a1fb5f0bb5e1fb530bb5205a6f05a6b05a6705a6305a5f05a5305a415d24004a3f04a3d05a3b05a3905a3704a3505a3305a310a96b069630e9530e93b089390e933089310592b059230386f0686e0386b03863038620385f0985e03853038520383f0383d0382f0382b0382a0382705826038230381f0381303e7f03e7e03e7d09d7b09d7909d73625710ad6b06d6309c7a09c7809c72614700ac6a06c620fc5205a7f05a7d05a7b05a7905a7705a7505a7305a7105a6f05a6b05a6705a6305a5f05a5304a4d05a315c2300997e0997b08979099730997208971531700a96b069630e953089410592b059230387f0687e0387d0386f0686e0386b038690386303862038610385f0985e03853038520384d038410382f0382b0382a0382705826038230381f038130ae7a03d7a09d6d04c6104c5904c5107b6105b5d07b5905b5507b5104b4d05b455e34406a7e04a7a0aa7604a7204a6104a600ba5e04a5d0ba5c04a5a04a5904a580ba5604a5513a5404a5204a5104a5004a4e04a4d08959089510492a089291c92804926049210386d0385d0382d038290382503821 19 524287 7 127 11 2047 20 1048575
def cc_67_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdec8f6134cc18b1ca7c0ad2cf67a9d4295249b54256ad8f0d6272a7eb65e8a4744bda2dd63e997c27586d54da84ee9112d23eac0dc3d31ca89a5a220907030105782f24070980038 0xae7a05d7a07d6d04c5904c5107b6106b510697e0497a0a976049720b95e0495d0b95c0495a04959049580b95604955179540495204951049500793e0493a05936049320985d0385909855038510481d0381909815038110ad6b06d6304c6b04c6304c5305b6f05b6706b6305b5f07b5304b4f04b4304a6f04a6e04a6b04a6a05a6705a6604a6304a6216a5f0ba5e16a530ba5206a3f06a3e04a3b04a3a04a3704a3604a3304a320686f0386b0a867038630d85f038530484f038430783f0383b05837038330d82f0982d0382b038290d8270982503823038210ae7b06e7304d7b04d7304d6305c7f06c7e05c7d05c7705c7506c7306c7205c6f07c6304c5f04c5305b7705b7605b7507b6f9e36e07b6307b6204b5f04b5e04b5304b5206b4f06b4e06b4d0497f0697e0497b0497a049770a97604973049720496f1296e04963049620494f0794e0494d0794c0494b0494a0494705946049450594404943049420493f0793e0493d0793c0493b0493a04939049380493707936049359d134049330493204931049300687f0387b0a877038730d86f038630485f038530784f0384b05847038430783f0783d0383b03839078370983503833038310481f0481d0381b03819048170981503813038110ae7a07d7a05d6d04c6104c5904c5105b6d05b5d0697e0497a0a9760497204961049600b95e0495d0b95c0495a04959049580b95604955239540495204951049500593e0493a0593604932038610985d0385909855038510481d03819098150381107d6f07d6d04d6b04d6904d6704d6504d6304d6114c6b0bc6914c630bc610ac5b06c5304b5b04b5304b4305a6f05a6d04a6b04a6904a6704a6504a6304a6105a5f05a5b05a5305a4f05a4304a3f04a330d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d84f038430483f038330582f0382b058270382305e7f05e7e07e7d05d7b05d7905d739b5710ad6b06d6305c7e04c7b04c7904c7304c7204c7104c7004c6b04c6304c5305b7f05b7e05b7d05b6f05b6e05b6b05b6905b6306b6205b6105b5f05b5304b4f04b4305a7208a700497f0597e0497d9a17c0497b0497a049790497804977059760497505974049730497204971049700496f0696e0496b0496a049670a96604963049620495f1295e04953049520493f0593e0493d0793c0493b0493a0493705936049350593404933049320587f0987d0387b03879058770587503873038710686f0386b0a867038630d85f038530484f038430583f0383b05837038330481f0481d0381b038190481709815038130381105d7f06d7e05d7b05d7a05d770ad7605d7305d7205d6d04c7b04c7304c5b04c5904c5304c5105b7f05b7b05b7705b7305b6104b4f04b430497f0697e0497b0497a049770a97604973049720495f0595e0495d0595c0495b0495a049590495804957059560495517954049530495204951049500493f0593e0493b0493a049370593604933049320c87f0387b0e877038730585f0585d0385b03859058570985503853038510484f038430583f0383b05837038330481f0481d0381b038190481709815038130381104c6b04c6305b6f07b6b05b6707b6304b4f04b430ca6f06a6e23a6b0aa6a23a670aa660ca6306a6204a3b04a3a0c86f0386b0e867038630484f038430783f0383b05837038330e82f0982d0382b038290e82709825038230382104d7b04d7305c7f07c7b05c7707c7305c6d04c5f04c5307b7f06b7e07b7b07b7a07b770ab7607b7306b7205b6d04b5f04b5e04b5304b520497f0697e0497b0497a049770a97604973049720494f0794e0494b0494a049470594604943049420493f0793e0493d0793c0493b0493a049390493804937079360493597134049330493204931049300c87f0387b0e877038730485f038530784f0384b05847038430783f0783d0383b03839078370983503833038310481f0481d0381b03819048170981503813038110bd6a0bc6f06c6e0bc6b0ac6a0bc670ac660bc6306c6204c5d04b6b04b6304b510ca6f12a6b12a670ca630ba4f05a4d0ba4b07a490ba4705a450ba4307a4104a3f04a330c86f0386b0e867038630b84f0984d0384b038490b8470984503843038410483f038330e82f0382b0e827038239f56b0cd6304c6b04c6304c530cb6f9c36b993670cb639835f9635304b4f04b430496f0696e0496b0496a049670a96604963049620495f9515e04953049520493f0793e0493b0493a049370593604933049320c86f0386b0e867038630e85f038530484f038430e83f0383b0e837038330481f0481d0381b038190481709815038130381105c6305c6206b6f0ab6b0ab6706b6311b4f11b4b04b4911b4711b4304b4105a6f05a6b05a6705a6305a4305a4105a3f05a3b05a3705a330686f0386b0a867038630d84f0984d0384b038490d8470984503843038410d83f0383b0d837038330582f0382b058270382306e7206d6d06c7f0ac7b0ac7706c730ac5f0ac5b04c590ac570ac5304c5105b7f05b7b05b7705b7305b5f05b5d05b5b05b5905b5705b5505b5305b5105b4f05b4b05b4705b4308a4a05a320597f0697e0597b0597a059770a97605973059720595f0a95e0595d0a95c0595b0595a0595905958059570a9560595593154059530595205951059500594f0494e0594b0594705943049420592d0687f0387b0a877038730a85f0985d0385b038590a8570985503853038510d84f0384b0d847038430583f0383b05837038330581f0581d0381b03819058170981503813038110ae7a04d6d04c6104c5105b5d05b5905b5505b5105a320697e0597a0a976059720b95e0595d0b95c0595a05959059580b95605955159540595205951059500494e049420592d0985d0385909855038510581d0381909815038110ad6b06d6304c6304c5305b6f05b6e05b6b05b6305b6219b5f0bb5e19b530bb5204b4f04b4e04b4304b4205a6f05a6b05a6705a6305a5f05a5304a4f04a4304a3304a310686f0386b0a867038630d85f038530484f038430d83f0983d0383b038390d8370983503833038310582f0382b05827038230ae7b06e7306d7e04d7304d7204d6304c6f9146e04c6304c6204c5f04c5e04c5d05b7f05b7b05b7705b7305b6f05b6304b5f04b5304b4f04b4d04b4b05b4904b4705b4504b4304b4104a4a08a4805a320597f0697e0597b0597a059770a97605973059720596f1296e05963059620495f0495e04953049520494f0494e0494d0494c0494b0494a059490594804947049460594590144049430494204941049400592d0687f0387b0a877038730d86f038630485f038530484f0484d0384b03849048470984503843038410583f0383b05837038330581f0581d0381b03819058170981503813038110ae7a04d7a05b6105b5d05b5905b5505b5108a5a08a5805a320697e0597a0a976059720596d0b96c0b95e0595d0b95c0595a05959059580b95605955279540595205951059500592d038610985d0385909855038510581d03819098150381104d6f04d6d05d6b05d6905d6704d6505d6305d611ec6b0bc691ec630bc610ac5b06c5305a5f05a5b05a5705a5305a4f05a43059220d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d84f038430582f0382b058270382304e7d8e5710ad6b06d6306c6205b7d05b7c05b7107b7005b6f05b6b05b6705b6305b5f05b5305a320597d8d17c05971059700596f0696e0596b0596a059670a96605963059620595f1295e05953059520592d0987d038710686f0386b0a867038630d85f038530583f0383b05837038330581f0581d0381b038190581709815038130381106d7e0ad7605b7f05b7b05b7705b7305b5905b5505a320597f0697e0597b0597a059770a9760597305972059590595805955159540592d0c87f0387b0e8770387303859098550583f0383b05837038330581f0581d0381b038190581709815038130381104c6b04c630cb6f06b6e20b6b0ab6a20b670ab660cb6306b6205a6f05a6b05a6705a6304a4f04a4304a3304a310c86f0386b0e867038630484f038430e83f0983d0383b038390e8370983503833038310582f0382b058270382304d7b04d7304c7f06c7e04c7b04c7a04c770ac7604c7304c7205b7f05b7b05b7705b7304b5f04b5304b4f04b4d04b4b05b4904b4705b4504b4304b4104a4a08a4805a320597f0697e0597b0597a059770a97605973059720495f0495e04953049520494f0494e0494d0494c0494b0494a05949059480494704946059458a144049430494204941049400592d0c87f0387b0e877038730485f038530484f0484d0384b03849048470984503843038410583f0383b05837038330581f0581d0381b03819058170981503813038110bc6f06c6e0bc6b0ac6a0bc670ac660bc6306c6205c5d0cb6f12b6b12b670cb630bb4f0bb4b04b490bb470bb4304b4105a6f05a6b05a6705a6305a5d05a3f05a3b05a3705a330c86f0386b0e867038630b84f0984d0384b038490b8470984503843038410e83f0383b0e837038330582f0382b05827038239256b0cd630cc6f8f46b8c4670cc638b45f8945305b6f05b6b05b6705b6305b5f05b5305b4f05b4b05b4705b4308a4a05a320596f0696e0596b0596a059670a96605963059620595f8815e05953059520594f0494e0594b0594705943049420592d0c86f0386b0e867038630e85f038530e84f0384b0e847038430583f0383b05837038330581f0581d0381b038190581709815038130381106c6306c6206b6f0ab6b0ab6706b6311b4f11b4b04b4911b4711b4304b4105a6f07a6b05a6706a6305a4f05a4d05a3f07a3b05a3707a330686f0386b0a867038630d84f0984d0384b038490d8470984503843038410d83f0383b0d837038330782f0382b058270382306e7206d6d06c7f0ac7b0ac7706c730ac5f0ac5b04c590ac570ac5304c5105b7f07b7b05b7706b7305b5f05b5d07b5b07b5905b5705b5507b5307b5105b4f07b4b05b4707b4305a3a0697f0697e0797b0797a079770a97606973069720796d0b96c0795f0a95e0795d0a95c0795b0795a0795907958079570a9560795586154079530795207951079500794f0494e0794b0794707943049420592d0687f0387b0a877038730a85f0985d0385b038590a8570985503853038510d84f0384b0d847038430783f0383b05837038330781f0781d0381b03819078170981503813038110ae7a04d6d04c6104c5105b5d07b5905b5507b5105a3a0697e0797a0a976069720b95e0795d0b95c0795a07959079580b95607955159540795207951079500494e049420592d0985d0385909855038510781d0381909815038110ad6b06d6304c6304c5306b6f06b6e07b6b06b6306b6218b5f0bb5e18b530bb5204b4f04b4e04b4304b4205a6f07a6b05a6706a6305a5f07a5304a4f04a4304a3f04a3d0592a0686f0386b0a867038630d85f038530484f038430d83f0983d0383b038390d8370983503833038310782f0382b05827038230ae7b06e7306d7e04d7304d7204d6304c6f8446e04c6304c6204c5f04c5e04c5d05b7f07b7b05b7706b7305b6f07b6304b5f04b5304b4f04b4d04b4b07b4904b4705b4504b4304b4105a3a0697f0697e0797b0797a079770a97606973069720796f1296e07963079620495f0495e0495d0495c0795504953049520494f0494e0494d0494c0494b0494a079490794804947049460794583144049430494204941049400592d0687f0387b0a877038730d86f038630485f038530484f0484d0384b03849048470984503843038410783f0383b05837038330781f0781d0381b03819078170981503813038110ae7a04d7a07b6105b5d07b5905b5507b5105a3a0697e0797a0a9760697207961079600b95e0795d0b95c0795a07959079580b95607955249540795207951079500592d038610985d0385909855038510781d03819098150381104d6f04d6d06d6b06d6907d6704d6506d6306d6118c6b0bc6918c630bc610ac5b06c5305a5f07a5b05a5706a5305a4f07a430d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d84f038430782f0382b058270382304e7d815710ad6b06d6306c6205b7d05b7c07b7107b7005b6f07b6b05b6706b6305b5f07b5308a7005a3a0797d8017c07971079700696f0696e0796b0796a079670a96606963069620795f1295e07953079520794d0494c0592d0987d038710686f0386b0a867038630d85f038530783f0383b05837038330781f0781d0381b0381907817098150381303811 18 262143 7 127 11 2047 20 1048575
def cc_67_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xba562d724af6cea3359c59256b588f9a0eaa7954dd3246eebda925642c57d2759ead3cd6484dd131c3faa4f49439084c9b52f660aca2248d47da91be705a2b120903b1a0a4900052 0x6d7e04d7304d7204c5f04c5e04c5d06b7f0ab7b0ab7706b7304b5f04b5304b4f04b4d04b4b07b4904b4705b4504b4304b4106a7204a4a08a480697f0697e0897b0897a089770a97606973069720495f0495e0495d0495c0895504953049520494f0494e0494d0494c0494b0494a0894908948049470494608945bf144049430494204941049400893f0793e0893b0593a089370593608933079320687f0387b0a877038730485f038530484f0484d0384b03849048470984503843038410d83f0383b0d837038330881f0881d0381b038190881709815038130381104d6f04d6d06d6b06d6908d6704d6506d6306d6112a6f05a6d12a6b07a6912a6705a6512a6307a6106a5f0aa5b0aa5706a530d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d82f0382b0d8270382304e7d0bd7006c6205b7d07b7106b6f0ab6b0ab6706b6308a7006a620897dbd17c08971089700696f0696e0896b0896a089670a96606963069620894d0494c0893f0793e0893b0593a089370593608933079320987d038710686f0386b0a867038630d83f0383b0d837038330881f0881d0381b038190881709815038130381106c6f0ac6b0ac6706c6305b6f05b6706b6305b4f07b4b05b4707b4306a6f06a6e08a6b05a6a05a6705a6606a6306a6212a4f04a4e12a4b12a4712a4304a4206a3f06a3e05a3b05a3a05a3705a3607a3306a320686f0386b0a867038630d84f0384b0d847038430783f0383b05837038330d82f0982d0382b038290d82709825038230382106d7f0ad7b0ad7706d7305c7f06c7e05c7d05c7705c7506c7306c7205c5f07c5b05c5707c5305b7705b7605b7507b5f04b5e07b5b07b5707b5304b5206b4f06b4e06b4d06a7207a3a08a380697f0697e0897b0897a089770a97606973069720895f0495e0895b0895708953049520794f0794e0794d0794c0594b0594a0594705946089450594407943079420793f0793e0793d0793c0793b0793a0893908938079370793608935bb134079330793207931079300687f0387b0a877038730d85f0385b0d857038530784f0384b05847038430783f0783d0383b03839078370983503833038310881f0881d0381b038190881709815038130381107d6f07d6d06d6b06d6908d6707d6506d6306d6112b6f12b6b04b6912b6712b6304b6106b5f0ab5b0ab5706b5305a6f05a6d05a6b05a6905a6705a6505a6305a6105a5f05a5b05a5305a3f05a3b05a3705a330d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d83f0383b0d837038330582f0382b058270382305e7f05e7e07e7d05d720bd7005c7f05c7b04c7905c7705c7304c7106c6f0ac6b0ac6706c6305b7f05b7e05b7d05b6f05b6e05b6b05b6905b6306b6205b6105b4f05b4b05b4705b4305a7208a7006a620597f0597e0897db917c0597b0597a059790597805977059760597505974059730597208971089700696f0696e0896b0896a089670a96606963069620894f0494e0894b0894708943049420593f0593e0893d0793c0593b0593a0593705936059350593405933059320587f0987d0387b03879058770587503873038710686f0386b0a867038630d84f0384b0d847038430583f0383b05837038330881f0881d0381b038190881709815038130381104c6b04c630cb6f06b6e14b6b0ab6a14b670ab660cb6306b6204b4f04b4e04b4304b4205a6f05a6b05a6705a6304a4305a3f05a3b05a3905a3305a310c86f0386b0e867038630484f038430e83f0983d0383b038390e8370983503833038310582f0382b058270382304d7b04d7304c7f06c7e04c7b04c7a04c770ac7604c7304c7204c5f04c5e04c5d05b7f05b7b05b7705b7305b5904b5304b5108a720897f0697e0897b0897a089770a97608973069720495f0495e04953049520494f0494e0494d0494c0494b0494a0894908948049470494608945b7144049430494204941049400593f0593e0593b0593a059370593605933059320c87f0387b0e877038730485f038530484f0484d0384b03849048470984503843038410583f0383b05837038330881f0881d0381b038190881709815038130381105b6f07b6b05b6707b630ca6f06a6e20a6b0aa6a20a670aa660ca6306a6204a3f04a3e05a3b05a3a05a3705a3607a3304a320c86f0386b0e867038630783f0383b05837038330e82f0982d0382b038290e82709825038230382105c7f07c7b05c7707c7305c5d06b7e0ab7604b4e08a720897f0697e0897b0897a089770a97608973069720794f0794e0594b0594a05947059460794307942089390893808935b51340c87f0387b0e877038730784f0384b058470384303839098350881f0881d0381b03819088170981503813038110cc6f06c6e14c6b0ac6a14c670ac660cc6306c6205a6f05a6b05a6705a6304a4f04a4d05a4b05a4905a4704a4505a4305a41089620c86f0386b0e867038630e84f0984d0384b038490e8470984503843038410582f0382b05827038230ad7a06d7205b7f05b7b05b7705b7304b5d05b41b134008a7208a500897f0697e0897b0897a089770a97608973069720895db315c08951089500593f0593e0593b0593a059370593605933059320c87f0387b0e877038730985d038510583f0383b05837038330881f0881d0381b038190881709815038130381104b6f04b6b04b6704b6304b4d08a6204a3a0896f0696e0896b0896a089670a96608963069620493f0493e0493b0493a049370493604933049320c86f0386b0e867038630483f0383b04837038330881f0881d0381b038190881709815038130381104c6b04c6305b6f07b6b05b6707b6304b4f0ca6f06a6e25a6b0aa6a25a670aa660ca6306a6204a4f04a4e04a4304a4205a3b05a3a05a3705a3607a33089620c86f0386b0e867038630484f038430783f0383b05837038330e82f0982d0382b038290e82709825038230382104d7b04d7305c7f07c7b05c7707c7304c5f04c5d05c55b145404b7f06b7e04b7b04b7a04b770ab7604b7304b7204b5f04b5e04b5d08a7204a3a08a380897f0697e0897b0897a089770a97608973069720495f0495e04953049520794f0794e0594b0594a059470594607943079420493f0493e0493d0493c0493b0493a0893908938049370493608935b0134049330493204931049300c87f0387b0e877038730485f038530784f0384b05847038430483f0483d0383b03839048370983503833038310881f0881d0381b03819088170981503813038110cc6fbe46bbc4670cc630cb6fba36bb83670cb63b634fb434bb2347af34308a620896f0696e0896b0896a089670a96608963069620894f0494e0894b0894708943049420893f0793e0893b0593a089370593608933079320c86f0386b0e867038630e84f0384b0e847038430e83f0383b0e837038330881f0881d0381b038190881709815038130381106a6f0aa6b0aa6706a6311a4f05a4d11a4b07a4911a4705a4511a4307a410686f0386b0a867038630d84f0984d0384b038490d8470984503843038410d82f0382b0d8270382306e7206d6d06b7f0ab7b0ab7706b730ab5f05b5d0ab5b07b590ab5705b550ab5307b5108a3a0697e0a9760a95e0a95c0a956ad1540793e059360687f0387b0a877038730a85f0985d0385b038590a8570985503853038510d83f0383b0d8370383303819098150ae7a05d7a07d6d07b6106b5105a3a0697e0a9760b95e0b95c0b956179540793e059360985d03859098550385103819098150ad6b06d6305b6f05b6706b6305b5f07b5305a6705a6616a5f0ba5e16a530ba5206a3f06a3e0686f0386b0a867038630d85f038530783f0383b05837038330d82f0982d0382b038290d8270982503823038210ae7b06e7305c7f06c7e05c7d05c7705c7506c7306c7205c6f07c6305b7705b7605b7507b6fab36e07b6307b6206b4f06b4e06b4d05a4a07a3a08a380697e0a9761296e0794e059460793e0793c07936aa1340687f0387b0a877038730d86f038630784f0384b05847038430783f0783d0383b038390783709835038330383103819098150ae7a07d7a05d6d05b6d05b5d08a5a08a5805a3a0697e0a9760b96c0b95e0b95c0b956269540593e05936038610985d038590985503851038190981507d6f07d6d14c6b0bc6914c630bc610ac5b06c5305a6f05a6d05a5f05a5b05a5305a4f05a430592a0d86f0986d0386b038690d8670986503863038610685f0385b0a857038530d84f038430582f0382b058270382305e7f05e7e07e7d05d7b05d7905d73a85710ad6b06d6305c7204c7005b7f05b7e05b7d05b6f05b6e05b6b05b6905b6306b6205b6105b5f05b5305a3a0597ea717c05976059740696e0a9661295e0593e059360587f0987d0387b03879058770587503873038710686f0386b0a867038630d85f038530583f0383b0583703833038190981505d7f06d7e05d7b05d7a05d770ad7605d7305d7205d6d05b7f05b7b05b7705b7305b6105a3a0697e0a9760595e0595c05956179540593e059360c87f0387b0e877038730585f0585d0385b03859058570985503853038510583f0383b0583703833038190981505b6f07b6b05b6707b630ca6f06a6e22a6b0aa6a22a670aa660ca6306a620c86f0386b0e867038630783f0383b05837038330e82f0982d0382b038290e82709825038230382105c7f07c7b05c7707c7305c6d07b7f06b7e07b7b07b7a07b770ab7607b7306b7205b6d05a4a07a3a08a380697e0a9760794e059460793e0793c07936a41340c87f0387b0e877038730784f0384b05847038430783f0783d0383b038390783709835038330383103819098150bc6f06c6e0bc6b0ac6a0bc670ac660bc6306c620ca6f12a6b12a670ca630ba4f05a4d0ba4b07a490ba4705a450ba4307a410c86f0386b0e867038630b84f0984d0384b038490b8470984503843038410e82f0382b0e82703823ac56b0cd630cb6fa936ba63670cb63a535fa335308a3a0696e0a966a215e0793e059360c86f0386b0e867038630e85f038530e83f0383b0e83703833038190981504c6304c6204b6b04b6306a6f0aa6b0aa6706a6311a4f05a4d11a4b07a4911a4705a4511a4307a4104a3f04a330686f0386b0a867038630d84f0984d0384b038490d8470984503843038410483f038330d82f0382b0d8270382306e7206d6d04c7b04c7304c5b04c5904c5304c5106b7f0ab7b0ab7706b730ab5f05b5d0ab5b07b590ab5705b550ab5307b5104b4f04b430497f0697e0497b0497a049770a97604973049720496d0b96c0495f0a95e0495d0a95c0495b0495a0495904958049570a95604955a0154049530495204951049500493f0793e0493b0493a049370593604933049320687f0387b0a877038730a85f0985d0385b038590a8570985503853038510484f038430d83f0383b0d837038330481f0481d0381b0381904817098150381303811 18 262143 7 127 11 2047 20 1048575
def cc_67_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8643205287c69dd1416dcd19faf6584d95816500d9400644198c0a5c4d93f644ae9d20964545d0e8d3e6a8e0b236240c4a82b6b896ae1fcbc739719c645e12114c8361e05508002a 0x6d6206b6a05a5d05a3d0696a08932089300983d0383909835038310381106e7206c7e06c7a06c7606c7205b6d04b4d06a7a08a4208a400b94e0694d0b94c0694a06949069480b94606945de1440694206941069400593e0593a05936059320692d0984d038490984503841038210681d0681a038190381806816098150f8140381106d6b06d6314c5f0bc5e14c530bc5205a6f05a6b05a6705a6305a5f05a5304a4f04a4d05a4b05a4905a4704a4505a4305a41089520686f0386b06867038630e85f038530e84f0984d0384b038490e8470984503843038410582f0382b058270382306e7b06e7306d7a06d72dd56205b7f05b7b05b7705b7305b6f05b6304b5d05b41da34006a7a08a6208a500696fce16e06963069620695ddc15c06951069500694d0494c0593f0593e0693d0793c0593b0593a0593705936059350593405933059320692d0687f0387b06877038730e86f038630985d038510583f0383b0583703833038210681f0681d0381b0681a0381903818068170681609815c4014038130381106d6b06d6304b6f04b6b04b6704b6304b5f04b5304b4d06a6a08a5204a3a0695fcd15e06953069520493f0493e0493d0493c0493b0493a049370493606935d813404933049320692d0686f0386b06867038630e85f038530483f0383b0483703833038210681f0681d0381b0681a0381903818068170681609815c3014038130381106e7a06d7e06d7a06d7606d7204d6d04c6104c5107b6106a7a08a5208a500696d0b96c0b95e0695d0b95c0695a06959069580b95606955159540695206951069500494e049420793e0593a05936069320692d0b86d0985d038590985503851038210681d0681a038190381806816098150f8140381106c5b06c5304a5bd724fd42430695a089420892a0685f0385b06857038530e84f038430e82f0382b0e827038230381108940d73440ba600895006a6c04a64d524c08928038280e824d44540bb6c06a7c04a7404a5c07a4c05a4408928038280e82406d6b06d6304c6b04c6304c5305b6f06b6b05b6706b6305b5f07b5304b4f04b4d05b45d834404a6b04a6ad625f0ba5ed32530ba5204a4f04a4e04a4304a4205a3b05a3a05a3705a3606a330696a089520892a0686f0386b06867038630e85f038530484f038430783f0383b05837038330e82f0982d0382b038290e8270982503823038210381106e7b06e7304d7b04d7304d6305c7f06c7b05c7706c7305c6f07c6304c5f04c5d05c55da45404b7f06b7e04b7b04b7a04b7706b7604b7304b7204b6fd936e04b6304b6204b5f04b5e04b5d06a7a08a6204a3a08a380696fcc16e06963069620495f0495e04953049520694f0794e0594b0594a059470594606943069420493f0493e0493d0493c0493b0493a0693906938049370493606935d2134049330493204931049300692d0687f0387b06877038730e86f038630485f038530784f0384b05847038430483f0483d0383b0383904837098350383303831038210681f0681d0381b0681a0381903818068170681609815c2014038130381106e7206d6d04c5904c5106b7e04b7a06b7604b7204b6d0bb6c0bb5e04b5d0bb5c04b5a04b5904b580bb5604b5511b5404b5204b5104b5004b4e04b4d05a6d05a5d05a5905a5505a5105a4904a410985d0385909855038510483d03839098350383106e7206d6d05b6d05b5d07b5905b5507b5105b4d06a7e06a760ba6c0ba5e0ba5c0ba5611a5404a3e0985d038590985503851038290982506e7206d6d06c7a06c720bc5a11c580bc520bc5005a6d05a5d05a5905a5505a5104a4d05a31cd230089400985d0385909855038510984d0384106d6206c5d04a5d04a4d04a4904a4504a4104a3d0492a0984d03849098450384106e7206d6d04c5904c5105b6d05b5d07b5905b5507b5104b4d05b45cd34406a7e04a7a06a7604a7204a6d0ba6c0ba5e04a5d0ba5c04a5a04a5904a580ba5604a5511a5404a5204a5104a5004a4e04a4d0492a089280985d0385909855038510482d03829098250382106d6206c5d06b6f06b6b06b6706b630bb5d0bb4f0bb4b04b490bb470bb4304b4106a6f06a6b06a6706a630ba5d0ba4f05a4d0ba4b07a490ba4705a450ba4307a41d023fcf23bce237cc2330686f0386b06867038630b84f0984d0384b038490b8470984503843038410e83f0383b0e837038330e82f0382b0e8270382306c6e06c6606a6f06a6b06a6706a6307a4905a450386b09849098450982f0982b09827098230881104c6b04c6304b6f06b6e04b6b04b6a04b6706b6604b6304b6206a6f06a6b06a6706a6304a4f04a4304a3f04a3d04a3b07a3904a3705a3504a3304a310386b0484f048430483f0483d0483b09839048370983504833048310982f0982b09827098230881105c6f06c6e05c6b05c6a05c6706c6605c6305c6205c5d06b6f06b6b06b6706b6305b4f05b4b04b4905b4705b4304b4105a6f05a6b05a6705a6305a5105a3f05a3b05a3705a330386b0584f0584d0584b09849058470984505843058410983f0983b09837098330582f0582b05827058230881106c6f06c6b06c6706c6305b6f06b6b05b6706b6305b5d05b4f07b4b05b4707b4306a6f06a6e06a6b06a6a06a6706a6606a6306a6205a5d07a4f04a4e07a4b07a4707a4304a420386b0984f0984b09847098430783f0583b05837078330782f0782d0782b09829078270982507823078210881106d6b06d6304c6b04c6304c5304b6f06b6e04b6b04b6a04b6706b6604b6304b6204b5f0fb5e04b5304b5204b4f04b4e04b4d05a6f05a6b05a6705a6305a5f05a5305a4904a4304a410386b0985f098530484f048430483f0483d0483b09839048370983504833048310582f0582b05827058230881106d6b06d6305b6f06b6b05b6706b6305b5f07b5305b4d06a6e06a660fa5e04a3e0386b0985f098530783f0583b058370783309829098250881106d6b06d6306c6a06c620fc5205a6f05a6b05a6705a6305a5f05a5304a4d05a31c3230089400386b0985f098530984d098410582f0582b05827058230881106c5b06c5304a5f04a5b04a5704a5304a4f04a4304a3d0492a0385b0984f098430482f0482b04827048230881106d6b06d6304c6b04c6304c5305b6f06b6b05b6706b6305b5f07b5304b4f04b4d05b45c334404a6f06a6e04a6b04a6a04a6706a6604a6304a6204a5f0fa5e04a5304a5204a4f04a4e04a4d0492a089280386b0985f098530484f048430783f0583b05837078330482f0482d0482b09829048270982504823048210881106c5b06c5306b5f06b5b06b5706b53ca34fc934306a5f06a5b06a5706a53c824fc7243c623fc523bc4237c22330385b0984f098430983f0983b09837098330982f0982b09827098230881106d6b06d6306c6f06c6b06c6706c63f845fef45306b6f06b6b06b6706b63ee35fe5353e234fdf34bdb347d134306a6a08a520695fcb15e06953069520694f0494e0694b0694706943049420693f0793e0693b0593a069370593606933069320692d0686f0386b06867038630e85f038530e84f0384b0e847038430e83f0383b0e83703833038210681f0681d0381b0681a0381903818068170681609815c1014038130381104c6306b6f06b6e08b6b06b6306b6204b4f04b4e04b4304b4206a6f0aa6b0aa6706a6304a4f04a4312a3f05a3d12a3b07a3912a3705a3512a3307a310686f0386b0a867038630484f038430d83f0983d0383b038390d8370983503833038310d82f0382b0d82703823 18 262143 7 127 11 2047 20 1048575
def cc_67_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8636dff33794d1d02a68579833c5aebd6a035a605680359811660059605608a5369923553cf7cf2823c804f1023bc10ef003ba04e98a34cb4a4dd23cac77af11790322707a9c003d 0x573d81b9cc09af604d73026b18131fc0d8fc04c7b0263d0131dc158ec04c73026390131bc258dc04c630263101317c098bc04c5d02dbf816dec0b6ee05b7302db7816d8c0b6b204b53025a881a9c8112de0c96e044b1822588092be0495e024a98125480929e0494e024a6812530092960494a044a48225200928e04946044a28325100928604942024a08125000b27e0593e02c9d8164e80b26e0593602c998164c80d25a0687f01c3d82a1dc070e60d86f01c3181217c070a60484f0242680e12c070920484704c2280e10c070820583f01c1d8160dc070660881f0440e80e06c070320881704c0a80e04c070220ae7b037398171fc0f8f605c77036398171bc0f8c605c5d035bf02add8256dc04b4e035390225bc192dc08963044b101e53c0f29c0594b02ca501651c0b28c0794303ca10224e411270089350649a01a4b40d0fe0387b0543b80e1cc1b0de0386303c2780e12c0b08e0384301c1c8260d41103e0881d01c0d80e0641102e0981501c0980e04415cf606e73056bd01b5c825ac405b7f02dbd816ddc0b6e605b6f02db1812d740b682fb340035390225bc192dc08963044b1022574192b808951044a80164fc0b27c0593b02c9d0164dc0b26c0593302c9901a4b40d0fe0387b0543b80e1cc1b0de0386304c2e80e1440b07e0383b02c1b80e0cc1103e0881d01c0d80e0641102e0981501c0980e04415ad606d63025b7812dac096ce04b63025af812d4c0969a06a620251d02257c192bc08953044a90124fc0927c0493b0249d0124dc0926c049330249901a4b40d0de0386b0543380e18c1b0be038530241f80e0ec0906e038330440f82207407036038190440b82605407026038110573d81b9cc09af604d73026b18171fc0f8f605c77036398171bc0f8c604c5f0262e817155f68a804b7f035bf012dec096f404b77055bb012dcc096e404b6f095b7012d8c096c404b5f025af012d740d4e404a3a0451c0225bc192dc08963044b101257c092bc04953024a901e53c0f29c0594b02ca501651c0b28c0794303ca10124fc0927c0493d0249e0124ec09274089390449c0124dc0926c089350649a0124cc09264049310249801a4b40d0fe0387b0543b80e1cc1b0de038630242f80e14c0f09e0384b02c2380e10c0907e0483d01c1d80e0e40906e0983501c1980e0c41103e0881d01c0d80e0641102e0981501c0980e04415ad606d630363782b1ac158ce06c638122fc0514c0d6de0ab6b055b381ad8e006beff3537f1a7bf4d2df868efa3430353102257c192bc08953044a902253c0929c0894b044a382250c092840893f03c9f0224ec0b2740893702c9b0224cc0f2640692d0343780e1ac150ce0386306c2f80e14c1b09e0384b06c2380e10c1b07e0383b06c1b80e0cc1103e0881d01c0d80e0641102e0981501c0980e0440dafc06d76035bf81adec0d6ee06b7303dac816d540d4f40696d05cb601a5640d2b0069550acaa01a4fc0f27c0693b02c9d01a4dc0b26c069330349901a4b40d0fe0387b0343b80e1cc070b2098550741f80e0ec1d06e0383301c1081a07c0d03a0381b0340d00e06407030068170340b026055940280381301c0881ed31ec49005a447991a3d8d300f68005a4403da60168f1e4460089407991e01ed21e468806a7c0253a02e9b0094b805a4c0449400e0a01d04804c6b02631812dac096d406a6f0353581a99c0d4c604a4f02521bdc8fc0b47af523b03d1cbd08dc0b46af123303d1881a5a80d0de0386b0343380e18c0909e038430741f8260f407076038390741b8260d407066038310741780e0ac1d04e0382301c088135ec09ae604c7f0363f0131ec098f404c770363b0131cc098e406b7f035bd81addc0d6e604b5f025a9812d3c0969a04b4b03da4812d1c0b68a04b43025a081a9e8092be0495e024a98125480929e0494e024a6812530092960494a034a481a5200928e04946034a2bc05100928604942024a08125000d27e0793e0349d8164e80d26e059360349981a4c80d25a0687f01c3d81a1dc070e60485f01c2981213c0909a0384b01c2481211c1308a0384301c2083a0fc070760e83701c1980e0840d03e0681d01c0d81a06807032038180340b81a0581302ac901401c0980e0440bafe06d7e02ebd8175e80baee06d7602eb98175c80bada06c7f0363d81b1dc0d8e605c5f02e2d8131640b8ae05c5302628816dfc0b6f605b7702db9816d840b69e05b4b02da3816d0c0d4f40696d05cb601657c0b2bc0595d02cae01656c0b2b406959034ac01655c0b2ac069550bcaa01654c0b2a40595102ca801a53c0929c0694b034a381a50c092840593f02c9f0164ec0b2740593702c9b0164cc0b2640692d0343f80e1ec0d0ee0387302c2f816174070b60385902c2b826154070a6038510742780e12c1d08e0384302c1f80e0ec0b06e0383301c1081a07c0d03a0381b0340d00e06407030068170340b026055900280381301c08bb0960094a0e9244761ae0128f00b6b804a5c74120022541d249804b5c741aa01a9f00f4e80ba6c03d2601691011250038280741201b1bc0d8d606c6703631816dbc0d6d605b67035b1816d740b69e07b4b02da381ed0c0d4d606a6a76927812939d6496ea247739218129080b47605a3a034b501a1bc070d60686701c3183a13c070960e84701c2181e0fc070760583701c1983a0bc1305a0382b01c1483a09c1304a0382301c1080e0440dafe06d7b036bb81b5cc0b8fe06c7b02e3b81b1cc0b8da05c5f03e2d81715c0f8a606b7f035bf01adec0d6f406b77035bb01adcc0d6e405b6d03daf812d780f6b607b5703da9812d480d4f40695f024af01a56c0d2ae06953024a901a53c0f29c0594b02ca501651c0b28c06943034a101a4fc0f27c0693d03c9e01a4ec0d274069390349c01a4dc0f26c069357309a01a4cc0d264069310349801a4b40d0fe0387b0343b80e1cc1d0be0385b0742b80e14c0f09e0384b02c2380e10c0f07e0783d01c1d80e0e40f06e0983501c1980e0c4070420681f0340e80e06c0d0340381901c0c01a05c0d02c098156380a00e04c0702206d7e036bd01b5d80dae404d6d026308131440b6da06a7a034b682e5b0172bc0695d05cae01a5680d2b20695805cab01a5542b2a806952034a881a5400929c0494202c9f0164e80b26c0593203496826174070b20985501c2880e0840d03a0681a01c0c80e0600d02c0981507c0a00e0440dad606d630263581318c098a604b6b025b5052d7c176bc14b5305da9012d3c0969c04b43025a10169bc0b4d605a6702d3181697c0b4a604a4302d1f8168ec0b47205a3302d1881a1bc070d60686701c3183a17c070a60484f01c2183a0fc1307a0383b01c1c83a0dc1306a0383301c188160bc070560582701c1181b9ec0dce604d7b026b981358c098fe06c7e0263d8131e8098ee06c76026398131c8098dee446e02631813188098be04c5e0262e816dfc0b6f605b7702db9816dbc0b6c605b59025a9812d440d4f408a62034b7b405b80d2c606962024af812578092ba0495c034aa81254c092a40494f024a7012534092980494b024a501a5240d29004947024a301a515c628804943024a1012504092800593f02c9f0164ec0b2740593702c9b0164cc0b2640692d0343f80e1ec0d0ee038730743780e18c090be0385302427812134070960384902423826114070860384102c1f80e0ec0b06e0383301c1081a07c0d03a0381b0340d00e06407030068170340b0260558c0280381301c0881b5f80daf406d76036b901ed84096a206a7a034b682e5b0172bc0695d05cae01a5680d2b20695805cab01a5542f2a806952034a881a5400f27c0593a02c9b01a4c80d25a0985d01c2c826154070a2038210340e81a06807032038180340b0260541f02803811036b581b58c0b6de06b6b02db381ad8c0b6be07b5302da686697c174bc19a5305d290128fc0947c05a3b02d1d0168dc0b46c06a330251901a1bc070d60686701c3183a17c070a60783f01c1d8160dc070660e82f04c1680e0ac070520e82704c1280e08c0704206e7b037398171fc0d8f605c77036398171bc0f8c605c5d035bf01add9c26dc04b4e0353d0229880d2decf16e034b181a5880d29e0794e034a681e5300b2960594a02ca38165180d28a05944034a181a5080d272069380349ab804d00d25a0687f01c3d81a1dc070e60e86f01c3181e13c070960584701c2180e0e41306a038210340f81a074070360681a01c0c80e0600d02e0681604c0ab140500702603811 18 262143 7 127 11 2047 21 2097151
def cc_67_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb48cebea7a8cde8ea99f8866aa793eda3ca6878f6092a7e089e0af6c185ae046ae15923358b7d4cac532014c01510412caf47a71053339eecca3b2da9c9641208a059520b560005a 0x1b9c80dada05b7f03dbd816ddc0d6e605b5f02dae81ed6c0f6b205b5702daa81ed4c0f6a205b4d0353f02a9d8154bc0aa5c0552b47c9500947c0a97b034b982a56c112b20a953044a88164ec0f266089290343f80e1ec150ee038730542f826174070b6038590542b826154070a60385103c1f80e0ec0b06e0383301c148260941b03e0381302d3781a9ac0b4ce06a6302d278169340949604a4902d238169140d48604a4102d1e81a5ac0d2c60c94b044a483250c112820592b03c9181a1bc070d60686701c3186613c1309a0384b01c2486611c1308a0384301c2081e0bc070560582701c1183207c0702606e7a036b6816dfc0d6f605b77035b9816d7c0b6ba06b5b035ad01ed640f6b005b57035ab016d540b6a806b53035a8816d340d4fc06a760352f01a9700d4ad1d2540251f01a5ec0d2e60695b044ac81a54c0d2a20593b03c998224a40d0fe0387b0343b80e1cc0d0be0685d01c2d80e1640d0ae0985501c2980e1440f07e0383b02c1b80e0cc07052098250640f80e04c178de06c6e05e3582b1a8178ce0ac6605e3181b1880b4de07a6b02d3381e98c0f4a204a430252084a5adc22c60b94b044a482e50c112820592b03c9183e1bc070d60f86701c3182e13c1309a0384b01c2482e11c1308a0384301c2081e0bc070560582701c1183e07c070271e56b8e2b1816dbc0f6d605b6703db1816d7c0f6a605b4d0353702a99a364bc04a3e7e8b5b7c58d682a60593b03c998224a4e80de0386b3183380e18c860be0385303c1f80e0ec0b06e0383301c148260941603e03813036b10169bc0b4d605a6702d318128fc0947a05a3b02d1c8168dc0946a05a3302d1882a5ac0d2c61193b0449c8464cc112620592b02c9181a1bc070d60a86701c318360fc1307a0383b01c1c8360dc1306a0383301c188160bc070560582701c1183607c0702606e72036b682b1e8158f006c720363802b16a328b00ac52056280169fc0b4f605a7702d3981697c0b4ba05a5b02d2c81695c0b4aa05a5302d288129340b4630d230054bd81a5cc152b608959054a9822544112820592b02c9181a1fc070f60a87701c3982a17c130ba0385b01c2c82a15c130aa0385301c28826134070820582f01c1581609c070460d81f01c098169bc0b4d605a6702d318128fc0947a05a3b02d1c8168dc0946a05a3302d1881a5ac0d2c60c93b0449c8324cc112620592b02c9181a1bc070d60686701c3185a0fc1307a0383b01c1c85a0dc1306a0383301c188160bc070560582701c1183207c0702606e7a036b681b1e8158f006c720363802f1800d8b5174580362901b1400d6b404b5802d3f8169ec0b4ee05a7302d2f8169740b4b606a5a02d2c81e9600b4ae05a5602d2a8169500b4a605a51025268168c6124600697b034b981a56c112b206953034a88225040b256059230343f80e1ec0d0ee038730342f81a174070b6038590342b826154070a60385104c2680e1040b05e0382b02c1380e08c1903e0381305eb102edbc0d6dc0bb6b055b502ed9c156cc0bb63035b10169bc0b4d605a6702d318169740947e04a3d094b5b7458c172760893905c998224c40b2560592307c3780e1ac1f0ce0386305c1f8260f4070760383905c1b8260d4070660383102c1780e0ac0b04e0382307c0f80e04e30ad7165630563501b18a2a8a405a6f02d3581699c0b4c605a5f02d298129340b463082307e0b5b6c58d642a60894102c9581648ce60de0386b3003380e18c820be0385304c2680e1040b05e0382b02c1380e08c1403e0381302631813188096d604b63025a5812d240968604b4102d3781e9ac0b4ce06a6302d278169340b48e05a4503d218128fc152d60696308ca58225242328608941024998164ac0f2460686f01c3582a19c070c60d84f04c2680e12c070920d84704c2280e10c070820483f01c1981e0bc070560582701c1183607c0702606e72036b68131ec098e604c5b0262c81314c098a205b7f03dbd816ddc0d6e605b5f02dae81ed6c0f6b205b5702daa81ed4c0f6a204b4f025a6816d161a68804a7f0353f0129ec094f404a770553b0129cc094e404a6d05d3601297c154bc04a5d0552e01296c094b404a590252c01295c154ac04a558992a01294c094a404a510252801293c0949c04a4d054bd81a5cc152b608959054a9822544092860593b03c998124ac09254089298309401249809246049210343f80e1ec150ee038730542f826174070b6038590542b826154070a6038510242780e10c0f07e0383b02c1b80e0cc0905e0482d01c1580e0a40904e0982501c1180e0841b03e0381301e2e4308d0070b009854056b000f172164680984c01c2001b5a8098d604c6a025b5812d8c0969604b49025a1812d040b4de06a6b02d3381a98c0b49e05a4d02d238169140d48604a3f0251e8168d6144680696b034b183252c112920c943044a08124cc0b256079230343780e1ac0d0ce038638882782613407096038498802382611407086038410241f80e0cc0f05e0382b02c1380e08c1903e038130373d01b5b4098f604c730262d813164098a604c5102dbf81adec0b6ee06b7302daf816d740d6b607b5902dab816d540d6a606b51025a7812d340b68b093440253f81a9f8094f604a7a0253b81a9d8094e604a720252f81a978094ba06a5c0252d812968094b204a580252b81a958094ab0f25402529812948094a204a50025278129380949a0697b034b981a56c112b206953034a881250c0b27607933024958124a811253051280249301248c092420687f01c3d81a1dc070e60685f0342e80e16c070b20685704c2a80e14c070a20484f01c2181e0fc070760583701c198120bc0905a0382b01c1481209c1304a0382301c1083207c0702606d620362e8129bc094d604a67025318129740949e04a4d025258129240948e04a45025218129040947a0a96b034b182a52c112920a943044a08124ac09254049260249181a1bc070d60a86701c3182a13c1309a0384b01c2482a11c1308a0384301c208120bc070560482701c1183607c070260ac500362d012d6c0d2b6069530649d8324cc0d0be0385b0342b80e14e1807e0383b8581b80e0cc1903e03813036b501b174094de04a6b0253381298c0949e04a4d025258129280949204a480252381a9180948b0a244025218129040947a0696b034b181a52c1129206943034a08124ac09254049260249181a1bc070d60686701c3181a13c0d09a0384b01c2481a11c1308a0384301c208120bc070560482701c1183207c070270d45b84a2981297c094b604a570252981293c0948604a3d7d8adb6854d622860492b02495012498092467205f01c2d97015c070a64004f01c218120bc070560482701c1182407c070260bd6a05e3781b1b8178d60ac6a05e3382b198178c606c620262e812dac096c604b51025a1812d040b4de07a6b02d3381e98c0f4a204a3f094b5b6458c172960894905ca1822504092660592b03c9183e1bc070d60f86701c3182e1741709e0984d01c2580e1241708e0984501c2180e1040907e0383303c1780e0ac0b04e0382307c0f80e04c0dac406c5d025b5812d8c0969604b49025a1812d040b4de07a6b02d3381a98c0b49e05a4d03d2581e9240b48e05a4503d2181e9040947e0696f044b582259c0d2c60894f044a682252c1129208947044a282250c112820493f0249981e4bc0b2560686f01c3582a19c070c60a84f04c2680e12c070920a84704c2280e10c070820483f01c1981e0bc070560582701c1182207c070360881701c0981b5a80d8ba04b6b025b1812d2c0969204b43025a08169bc0d4d605a670353181693c0b49a06a4b03d2481691c0b48a06a43035208128fc0d2de0696b034b381a58c0d29e0694d034a58225240d28e08945034a181a5040927e0493303c978164ac0d0de0386b0343380e18c0d09e0684d01c2580e1240d08e0984501c2180e1040907e0383303c1780e0ac0b04e038230440f80e06c1102e038138322dc1514c096b604b53025a181697c0f4b605a5703d2981693c0f48604a3f0251982257c112b608957044a982253c112860493f0249981e4bc0b2561c85f01c2d87215c070a61c84f01c218120fc070660782f01c1581609c070460881f01c0d82205c070271256b872b18131ac098c604c5302db781edac0b6ce07b6302daf81ed4c0969e04b4d02da2c20d10094de06a6e025358129a8094ce0aa6602531812988094bf0725e025298129480949e04a4e02526be85ada22c6af153024a18164ec0f2660492b024950224a6082500492602491812484e20de0386b2d03380e18c7c0be038530242780e10c0f07e0383b02c1b80e0cc0905e0482d01c1580e0a40904e0982501c1180e0841003e03813036bf02b5d80d6fe0ab7b055bb81adcc0f6b205b5503539022564112b008955064aa0224fc0f27c0893b02c9d0224dc0b26c0893303c9901a4b40d0fe0387b0543b80e1cc070b20985506c1f80e0ec1b06e038330440f82207407036038190440b8260540702603811026bd8135cc098fe06c7e0263d8131e8098ee0ac76026398131c80d6fe0ab7b055bb81adcc096be04b53025a7812d340969607b49025a3816d140968604b4103539012928114900495f024af01254c092a40494f024a7012534092980494b024a50225241129004947024a30225141928804943024a1012504092800893f03c9f0224ec0b2740893702c9b0224cc0f2640692d0343f80e1ec150ee038730242f80e14c0909e0484d01c2580e1240908e0984501c2180e1041b07e0383b06c1b80e0cc1103e0881d01c0d80e0641102e0981501c0980e0440bafe06d7e02ebd8175e80baee0ad7602eb98175c80bada06c7f0563d82b1dc0d8e605c5f02e2d8131640b8ae05c5302628816dfc0b6f605b7702db9816d840b69e05b4b02da3816d0c0d4e40595f02caf0165740b2b80595b02cad022564112b00595702cab022554192a80595302ca90165440b2a00894f024a702252c1128e08943024a10164fc0b27c0593b02c9d0164dc0b26c0593302c9901a4b40d0fe0387b0543b80e1cc0b0be0585d01c2d80e1640b0ae0985501c2980e1441b09e0384b06c2380e10c0b07e0383b02c1b80e0cc1103e0881d01c0d80e0641102e0981501c0980e0440dafe0ad7b056bb81b5cc0b8fe07c7b02e3b81b1cc0b8da05c5f03e2d81715c0f8a606b7f035bf01edec0f6f407b77055bb01adcc0d6e405b6d03daf812d780f6b607b5703da9812d480d4e407a3a0451c02257c092bc0895b044ab82254c092a40794f03ca701652c0b2940594702ca301e50c0f2840793f03c9f01e4f40f2780793b03c9d0224e4112700793703c9b0224d4192680793303c9901e4c40f2600692d0343f80e1ec150ee0387306c2f80e16c1b0ae0385303c2780e12c0b08e0384303c1f81e0f4070760383903c1b8260d407066038310440f82207407036038190440b8260540702603811 18 262143 7 127 11 2047 21 2097151
def cc_67_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xea7238db8dc6e340e2c90e71818bf8d2e9a9b0f32aa339f36e6235926c619617ecf1e7a7730ddb4af6177972a6552f13bb248cc4f3df356f0be2f2436c792f1297831b104cf40026 0x175bc0badc07d6d02e358171a40b8c7424610562d81b14c0b6de05b6b025b4816d9c0b6c604b61035af82ad6c156ae06b53a09a7cfcd0c0b4de05a6e02d3681697c0b4bc05a5b02d2c81694c0d4a405a5102d2781690c0b47e05a3b02d1b8168cc0b2d60596902cb1822584152b6069535c0a1a984ed322660592b02c918161bc130da0386b01c3481619c0b0ca0386301c3081a17c070b60a85701c2983613c070860d83f01c1d8360dc070660582f01c1581609c070460d81f01c0981b5f80daec05b7f02dbe81adec0d6f405b77035bb016dd40f6b205b5502d3f8169f80b4fa06a6d05d3601a9640d4b006a550ad2a01a8fc0f47c06a3d034bd81a5cc112b20593b03c9981a4ac11252069230349081a1fc070f60687701c3980e164130aa0783f01c1d8160dc070660682f0341680e0ac0d0540382901c1401a09c0d04c098259c81200e08c070420c81f01c098131ac098c605b6f02db7012dac096d404b67025b3012d8c096c405a6f02d3681a9ac0d4d405a67035330169940949e04a430251f8128f40f47607a390251b8128d40946604a31034b581a58c092860c93b0449c8324cc112620592b03c9181a1bc070d60686701c3181213c070861283f04c1e80e0ec070721283704c1a80e0cc070620782f01c1581609c070460c81f01c098135ec09ae604c7f0363f0131ec098f404c770363b0131cc098e405b7f02dbe81adec0d6f405b77035bb016dd4096be04b53025a7812d340969607b49025a3816d140968604b4102d3f8169f80b4fa04a5f0252f01294c094a404a4f025270129340949804a4b0252501a9240d49004a470252301a9167848804a43025210129040948006a3f03d1f01a8f40d2f606973024a981252c1129204943024a08164ec0f2660692b0449481a48c0d2420687f01c3d81a1dc070e60485f01c2981213c0909a0384b01c2481211c1308a0384301c2081e0fc070760583701c1981a0bc0d05a0382b0341500e0a4070500682703413026096700480382301c1083207c0702606d6202e318171880d8ba06b6f035b581ad9c0d6c60bb5d05da782ed2c096920bb4705da1812d040b4de06a6b02d3381e9440f48607a4102d1f81e8ec0b46e07a33034b581a58c172960894905ca1822504192760c93302c9581e48c0d0de0386b0343380e18c1709e0984d01c2580e1241708e0984501c2180e1041f07e0383b07c1b80e0cc0f05e0382b02c1380e08c1903e038130363701b1980b4de06a6b02d3381e9240b48a0596f01cb581a59c0d2c60994904ca281e4bc072560592703c9181a1ac0d0c60884902c1581e08c13036098130263581318c096de06b6e025b5812da8096ce06b66025b1812d880b4de06a6b02d3381293c0948604a3f0251e8128ec0f47204a3702d1a8128cc094620596f01cb581a59c0d2c60494f024a18124fc0927a0493b04c9c8124dc1326a049330249881e4bc072560592703c9181a1ac0d0c6048430241d8220e4090660483102c1581e08c13036098130362d81b14c0d6be06b5b035ab81ad4e7269f3834302d2f81a96c0b4ae06a5302d2781e90c0b47e07a3b02d1b81e8cc0b2be0395b034ab81a54c1329e0994304c9f8264ec1326e0993303c9780e4ac0b24e079230342d81a14c190860c83b064198160ac0f0460981b04c0981b5ac0dac606c6f0363581b19c0d8c73d45f9da29816dbc0b6da06b6b035b5016d9c0d6cc05b6502daf81ed4c0b69e07b4b02da381ed0c0b4de05a6e02d3681a97e744bc06a530352901a93c0949c06a4b0352381a90c0948406a3f03d1f01a8f40d2d606963064a983252c192860593b03c9981a4ac11252069230349081a1bc070d60686701c3191c17c070a63604f01c258ac11c070860783f01c1d8160dc070660682f0341680e0ac0d0540382901c1401a09c0d04c098259b81200e08c070420c81f01c098139f80b8fe06c7e02e3d8171e80b8ee06c7602e398171c80b8d205c6802e3285f1900b8ba06b7a02d3f8169ec0b4ee05a7302d348169940b4a20697b034b98225a40b2960894902ca18165040b256059230343f80e1ec0d0ee0387301c348261940b09e0584d01c2580e1240b08e0984501c2180e1040b05e0382b02c1380e08c1903e0381302ebf81b5f80baf605d7a02ebb82b5d80bae605d7202eb681b1f8098e604c720262d813164098a604c51025af816d78096ba05b5c025ad812d68096b204b58025ab816d58096aa17b54025a9812d48096a204b50025a7812d380969a05a7f02d3d8169dc0b4e605a610252781290c0947e04a3d0251d8168e40946e05a35025198128c4152f60697302cad8225640b2a605951024a18124ec1127204933024988164ac0b2460687f01c3d82a1dc070e60585f02c2e80e16c070b20585704c2a80e14c070a20484f01c218120fc0907a0383b01c1c8120dc1306a0383301c188160bc070560582701c1183607c0702604e7d02e3e85f1f00b8e205c7002e3781b1b80b8d605c6a02e3382b1980b8c605c6202e2e81ad880b4fa05a7c02d3881e9c00b4de05a6b02d3381698c0b4a208971054b581a58c0b2960894902ca18165040b2560592304c3e80e1c40d0de0386b0543380e18c0b09e0584d01c2580e1240b08e0984501c2180e1040b05e0382b02c1380e08c1b03e0381302e3781b1b80b8d605c6a02e3381b1980b8c605c6202e2e812dac0969604b49025a1812d04074d606a670353181693c0b49a05a4b04d2481691c1348a05a4302d208128fc094660596f02cb581659c0b2c6059510249f8124cc0b25e0592b02c9381648c0d0d60686302c258221240b08605841024198260ac130460581b02c098175fc0dafc05d7b02ebd0175dc0daec05d7302eb90175b4098f604c7a0363b01316c098b204c5302628812db4176d804b5f02daf012d740b6b804b5b025ad012d64096b004b5702dab012d542f6a804b53025a9012d44096a004b4f025a7012d340b4fe05a7b02d3b8169cc0b4c204a4f025218128fc0947a04a3b02d1c8128dc0b46a04a330251881a5ec0d2e60595b044ac81654c0b2a2049430249d8224e4092660493102c9581648c0d0fe0387b0343b80e1cc0b0be0585d01c2d80e1640b0ae0985501c2980e1440909e038430241f8120f4070760483a01c1c80e0e00906e0483604c1acc80d0070660383102c1780e0ac0b04e038230640f80e04c0b8de06c6e02e358171a80b8ce0ac6602e318171880b8bb3536f9a1b5cccd9e626c605b4f02da5812d240b68e05b43025a08169bc0b4d605a6702d318169440b47e05a3b02d1b8168ce002d6ee16302ca58225240b286059415289da604cc0b256059233b83780e1acd60ce0386302c27816134070960384902c2382611407086038411a81f80e0ec5406e0383302c1780e0ac0b04e038230700f80e04c09ade04d6e036b581b5a80dace06d66036b18135880d6d405a6f0353581699c0d4c60696b034b183256c112b20c953044a88164ac0f2460686f01c3581a19c070c61285f04c2e80e16c070b21285704c2a80e14c070a20782f01c1581609c070460c81f01c098139f80d8f405b7f035bd816ddc0d6e607b6902db2816d740d4fe06a7e0353e81a9f00d4f606a7a0353b81a9d80f4ea0aa740353981a9c80f4d207a6803d32cbc9900b4ba0697b034b98225a40b2760793303c958224a40f246079210343f80e1ec0d0ee0387301c348261940f07e0383b02c1b80e0cc0f05e0782d01c1580e0a40f04e0982501c1180e0841903e038130263181adbc0d6dc07b6b035b181ad880969e04b4e025a1812d080b4de07a6b02d3381a98c0949e04a430251f8128f4152d606963024a184a4ec1127212933044988164ac0f2460686f01c3582a19c070c60484f01c218360fc1307a0383b01c1c8360dc1306a0383301c1881e0bc070560582701c1183607c0702606d7e026b98135c8098be04c5e0262e816dfc0f6f605b77035b9816db4096be04b53025a7812d340969607b49025a3816d140968604b410353f81a9f80f4f607a7a03d3b82a9d80d4e606a7202d3681297c094bc04a5d0252e01e954094a604a52025278129380949a04a4c025258129280f49207a48025238129180f48b2d244025218129080948204a40054bd81a5cc092a60494b044a481250c092820593b03c9981e4ac112520792303c9081a1fc070f60a87701c3981217c070a60484f0242680e12c070920484704c2280e10c070820783f01c1d8160dc070660782f03c1680e0ac070520782704c1280e08c070420d81f01c098135bc09ada06d6b036b481f59c09aca06d63036b081697c0f4b605a570352984a5ac112d212963044b082a56c0d2a60592b03c918361bc130da0386b01c3483619c130ca0386301c3081a17c070b60a85701c2981e0bc070560582701c1183607c0702604e7d05eb801b1880b6fa05b7c03db881edc00b6de07b6b02db381ad8c0b6ba07a7d9593e01e9c40f4e006a6f0353701e9b40d4d807a6b03d3501e99c154cc07a650553201a98c0d4c405a5d03d26812930112e20a96b034b18164ec0f2660792b0449481e48c0f2420987d01c3881a1bc070d60a86701c3181e0fc070760583701c1981e0bc0f05a0382b01c1481e09c1304a0382301c1083607c0702604c6b0263501b1980d6d606b6a035b381ad980d6c604b4f025a7012d0c0968405a6f0353581699c0d4c605a5d0252781290c0947e04a3d034b581a58c092860c93b0449c8324cc112620592b03c9181a1bc070d60686701c3181213c070861283f04c1e80e0ec070721283704c1a80e0cc070620782f01c1581609c070460c81f01c098131ac076d606b67035b1812d3c0968605a6f0353581699c0d4c605a5d0252781290c0b47e07a3b02d1b81e8cc0d2de0696e034b581a5a80d2ce06966034b181a5880b2ba0494f024a701250c092840793f04c9f01e4ec0f2740793704c9b01e4cc0f2640686b0343181210c130760983302c1581e08c0f0360881903c0981e04409af604d7a036bb01317c098bc04c5d02dbf81adec0b6ee06b7302db6812d7c096a604b4f025a6812d2c0f69204b4702da2812d0c0968206a7f0353f01a9ec0d4f406a770353b01a9cc0d4e405a6d0252f812978094a604a52025278129380949a04a4c025258129280f49207a48025238129180f48b29244025218129080948204a40034bd81a5cc092a60494b044a481250c092820593b03c9981e4ac112520792303c9081a1fc070f60687701c3981217c070a60484f0242680e12c090940384901c2401211c0908c098459402200e10c070820783f01c1d8160dc070660782f03c1680e0ac070520782704c1280e08c070420c81f01c09cb91be588d72a46793a31816dbc0f6d605b6703db1816d740b69e07b4b02da381ed0c0f4de06a6e03d3581e9a80f4ce0aa6603d3181a9880b4ba07a4f0252701e92c0f48e07a43025213fc5adca2c6a314b4b0a18164ec0f2660792b0449481e48c0f2427606f01c359a419c070c63304f01c258a011c070860783f01c1d8160dc070660782f03c1680e0ac070520782704c1280e08c070420d01f01c0981318c098c404b6b025b1812d2c0969204b43025a08169bc0b4d605a6702d3181693c0b49605a4902d21816904094660a96b034b184652c1129211943044a08124cc0b256059230343780e1ac150ce0386306c27826134070960384906c2382611407086038410241f80e0cc0b05e0382b02c1380e08c1b03e038130373901b5b4098f604c730262d813164098a604c51025bf81adf8096f604b7a025bb82add8096e604b72025af82ad78096ba0ab5c025ad812d68096b204b58025ab82ad58096ab25354025a9812d48096a204b50025a7812d380969a05a7f02d3d8169dc0b4e605a5f02d2e81696c0b4b205a5702d2a81694c0b4a205a4902521812904152f606973054ad822564152a608951024a18124ec1127204933024988164ac0b2460687f01c3d82a1dc070e60a85f04c2e80e16c070b20a85704c2a80e14c070a20484f01c218120fc0907a0383b01c1c8120dc1306a0383301c188160bc070560582701c1183607c0702604c6b02635012dac096c604b4b025a4812d0c0968205a6f02d3581699c0b4c605a4f02d258169240b48605a410251981a5ac0d2c60c94b044a483250c112820493302c9581648c0d0de0386b0343380e18c2d09e0984d01c2580e1242d08e0984501c2180e1040907e0383302c1780e0ac0b04e038230640f80e04c0dcf406d6d0263d8131cc098b604c5a0262c8131600d8ac04c5302628812dfc0d6fc04b7b025bd012ddc0d6ec04b73025b9012d7c0d6bc04b5d035ae012d6c096b404b59025ac012d5c0d6ac04b55919aa012d4c096a404b51025a8012d3c0969c04b4d02d3f8169ec0b4ee05a7302d2f8169740b4b605a5902d2b8169540b4a605a5102d2481290c094820697b034b981a56c112b206953034a881250c0927608939024998124c40b256059230343f80e1ec0d0ee038730342f81a174070b6038590342b826154070a6038510242780e10c0907e0483d01c1d80e0e40906e0983501c1980e0c40b05e0382b02c1380e08c1903e0381305e3781b1b8178d60ac6a05e3382b198178c606c620262e812dac096c604b51025a1812d040b4de05a6b02d3381698c0b4ba04a33094b5b9058c172960894905ca1822504092660592b02c9183e1bc070d60f86701c3182e13c1309a0384b01c2482e11c1308a0384301c208120fc070660582f01c1581609c070460f81f01c09c915ae44ac604c6b0263181314c096de06b6e025b5812da8096ce0ab66025b1812d88096bf2135e025a9812d480969e04b4e025a68169bc0b4d605a6702d3181697c0b4a605a4902521812905fc2d6e21635b0a981250c0927608939024998124c40b256059233a83780e1accc0ce038632282f80e14c0909e038430241f8120f407076038390241b8260d4070660383102c1780e0ac0b04e038230600f80e04c0b4de07a6b02d3381a98c0b49e05a4d025258129240b48e05a4503d21812904152d60696308ca5822524232860894102c9581e48c0d0de0386b0543380e18c1b09e0984d01c2580e1241b08e0984501c2180e1040f05e0382b02c1380e08c1b03e03813 18 262143 7 127 11 2047 21 2097151
def cc_67_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x2e23cb10f2afa9a7c8686b19a0f6522c9068628b286281f8417ae65d1356d4e19c32604d950624b12113323e0d8c7622ace087481a6ec4fb40d6d0006b 0x36b101b1740d6de0ab6b055b381ad8c1569e0ab4b025a482ad1c1568604b410353782a9ac154ce06a63055278169341549607a49055238169141548607a419211fc788ee3046f12233054b581a58c1529608949054a1822505582769f13349095a1448c0d0de0386b0543380e18c1509e0984d01c2580e1241508e0984501c2180e1041b07e0383b06c1b80e0cc1b05e0382b06c1380e08c1b03e03813036b501b1740d6de06b6b035b381ad8c0d69e06b4b025a481ad1c0d68604b410353781a9ac0d4ce06a63035278169340d49607a49035238169140d48606a419111fc708ee2c46f0e233034b581a58c0d29608949034a181a504192760c9330649583248c0d0de0386b0343380e18c0d09e0684d01c2580e1240d08e0984501c2180e1047607e0383b1801b80e0cc4a05e0382b0d01380e08c1903e03813036b101318c098c406a6f0353581a99c0d4c60ba4f02d2682e92c0f4920ba4702d2282e90c0f4820696b034b182e52c112920b943044a08324ac192460686f01c3581a19c070c60b84f04c2680e12c070920b84704c2280e10c070820f82f01c1583e09c070460c81f01c098135b80d8d606c63aba2c81ada80d4de06a6b0353381a98c0f4b205a559a927cb890c0d2d606963044ac83250c192560c9230343780e1ac0d0ce0386301c2c8261549a09e038431181780e0ac3004e038230640f80e04c15ad404c5d025b1812d440968604b410353782a9ac154ce06a6305d278169341749607a4905d238169141748607a410251f8128cc152d60696305ca5822524172860894102499a444ad082460686f01c3582a19c070c60b84f04c2680e12c070920b84704c2280e10c070820483f01c198360bc070560d82701c1183607c070260ad6b036b181b1b8098c604c6202629812d7eaa6bc04b53025a9012d3c0969c04b4d0353782a9ac154ce06a639a12fcb094c0949e04a430251f8128f40947607a390251b8168d40946604a31054b581a58d7c2a6049430249d8224e4092660493147895a0848c0d0de0386b0543380e18c1b0be038530242780e10c0907e0483d01c1d80e0e40906e0983501c1980e0c41b05e0382b06c1380e08c1b03e03813056b50131ac098d406a6f0553582a99c0d4c60ba5105d278169341749607a4905d238169141748607a41054b581a58c172a20b94b044a482e50c112828e12b4089181a1bc070d60a86701c3180e1441709e0984d01c2580e1241708e0984501c2180e1041b05e0382b06c1380e08c1b03e03813026b6d4d184158b606c53035a90169b40f4c206a5f0552d82a95c0d4a73324f95121822584152b6069535e0a1a304acfe2460986d01c3081a17c070b60a85701c2983613c070860d82f01c1583609c070460d81f01c0981b588098ba04b6b025a8812d0c0968206a6f0353581a99c0d4c60ba5d05d278169341749607a4905d238169141748607a410251f8128cc0d2d60696305ca58225241728608941024998324ac192460686f01c3581a19c070c60b84f04c2680e12c070920b84704c2280e10c070820483f01c1983e0bc070560f82701c1183207c0702606c5b03629812d6c096a604b4301d2d81a95c0d4a609a4f04d218128fc094660695f034ad81a55c0d2a73214f940a18124fc092660992f04c9582649c132460685b0342983210c090660982b04c1183206c1902606d6b036b18131ac098d406c6602629812d7ea26bc04b53025a9012d3c0969c04b4d0353781a9ac0d4ce06a639892fc9c94c0949e04a430251f8128f40947607a390251b8168d40946604a31034b581a58c192a6049430249d8224e409266049310649583248c0d0de0386b0343380e18c960be038530242780e10c0907e0483d01c1d8120e807072038380241b8120d81306b5003401c1980e0c44205e0382b0b01380e08c1903e038130363702b19a964df4726ba0933cf498c0f49205a45810b5be058c112928b12b3f0919e41bc070d66e06701c3180e1241308a2002f01c1585409c070461001f01c098131ac098c604b6f035b7012dac096d404b67055b3012d8c096c54926fa2935cfc99e764c604a4f025218128fc0947a04a3b03d1c8128dc0b46a04a3302518c045adde2c6049430249d8224e40926604931448959f048cf00de0386b3603380e18c0909e038430241f8120f407076038390241b8260d407066038310f01780e0ac2604e038230780f80e04c0dac406c63036310171740d6de06b6b035b381ad8c1769e0bb4b025a482ed1c1768604b4102d3581699c0b4c605a5d02d278169340b47e05a3b02d1b8168cc0d2d60696305ca582252417286089410649d8324cc0b256059230343780e1ac0d0ce0386305c27826134070960384905c23826114070860384107c1f80e0ec1f06e0383302c1780e0ac0b04e038230640f80e04c0bcfe06e7e02f3e81b1f80d8ec05c6e02e360171982b8c805a7b0353d0169e40b4ee05a7602d398169c40b4ce05a6602d328169240b48a0697b034b98165ac112d20596302cb08225240b256059230343f80e1ec0d0ee0387302c378161b4070d60386902c33826194070c60386101c248261140b05e0382b02c1380e08c1903e03813026b78135b40dad606d69026b381359409ac604d61025ad812d4c094de04a6d025358129a40b4ce05a65025318129840b4b606a5a02d2b8169580b4a604a3f025198325ac112d20c963044b081a56c0d2a60493302c9581648c250de0986d01c3580e1a4250ce0986501c3180e1840d0be0385b0342b80e14c0907e0383302c1780e0ac0b04e038230640f80e04c0bcfe06e7e02f3e8131ec098e604c6b0263481318c098c204b7f035bf012df40d6f804b7b025bd012ddc0d6ec04b75055ba012dcc096e404b6f02db7012db40b6d804b6b025b5012da4096d004b6702db3012d96946c804b63025b1012d84096c005a7b0353d0169e40b4ee05a7602d398169c40b4ce05a6602d3281293c0948604a3f0251e8128ec0b47204a3702d1a8128cc094620697b034b98165ac112d20596302cb081250c0927608939024998124c40b256059230343f80e1ec0d0ee0387302c378161b4070d60386902c33826194070c6038610242780e10c0907e0483d01c1d80e0e40906e0983501c1980e0c40b05e0382b02c1380e08c1903e0381302eb781b5b80bada06c6b0363181716e988b205c5302e2881adbc0d6d606b67035b1816d7c0b6b604b5902dab816d4c096a34b34fa49a18169ac0d4d405a6902d338169980b4c605a6102d2b8169580b4aa05a4f02d218168fc0b47605a3702d1981a5ac0d2c60595b044ac81654c0b2a20c9430649d8324cc0b256059230343780e1ac0d0ce0386302c2f816174070b60385902c2b826154070a6038512482780e10c7007e0383b1681b80e0cc0b05e0382b02c1380e08c1903e03813036bf02b5d80b6fe06b7e02dbe816ddc0b6ea06b73035b901ed640b6aa05a7702d3b0169d40f4b207a5803d2a8569500d47e06a3e0351e82a5ec0d2e60895902c9d81e4cc0f2560892903c9181e4840d0fe0387b0543b80e1cc070b20985503c1f80e0ec0b06e0383303c1781e0b4070560382903c13826094070460382106c0f80e04c098d604c63025b7812db8096d604b6a02db3816d98096c604b6202d378169b40b4ce05a650353181293c0948604a3f0251e81a8ec0d47204a370251a8128cc094620a96b034b181250c2527608939094998224c40b256079230343780e1ac150ce038630242780e10c1b07e0983d01c1d80e0e41b06e0983501c1980e0c40f05e0382b02c1380e08c1b03e03813026bd8135cc098fe06c7e0263d8131e8098ee0ac76026398131c80b6fe06b7e02dbe816ddc0b6ea06b73035b9012d7c096a604b4f025a6812d2c0969407b4903da4012d1c0968c05b4502da2012d0c0968205a7702d3b0169d4094be04a5e025298129480949e04a4e025268129300949604a4a03d2481e9200948e04a4603d22d189100948604a42025208129000d47e06a3e0351e82a5ec0d2e604953024a5822524092860494102c9d81e4cc0f2560892903c9181e4840d0fe0387b0543b80e1cc090be0385302427812134070960384902423826114070860384103c1f80e0ec0b06e0383303c1781e0b4070560382903c13826094070460382106c0f80e04c15ad405c6b02e3501f1740d6de0ab6b055b381ad8c1769e0bb4b025a482ed1c1768604b4102d3781699c0d4c607a510352181a9040b47e07a3b02d1b81e8cc152d60696305ca582252417286089415589da784cc0b256079230343780e1ac150ce0386305c27826134070960384905c23826114070860384106c1f80e0ec1b06e0383303c1780e0ac0b04e0382306c0f80e04c15ad606d630363782b1ac158ce06c63a3a2fd1514c0b6de06b6e02db6816d9c0b6ca06b63035b1016d7c0f6a605b4f03da5816d1c0f68605a6702d330169940f4bf4425e03d2981e9480f49e04a4e03d2581e91c0f48604a420351f81a8f80d47a0a96b034b1ae854d522969c14302c9d81e4cc0f2560892903c9181e4840d0de0386b0543380e18c1b0be0385306c2780e12c1b08e0384303c1f80e0ec0b06e0383303c1781e0b4070560382903c13826094070460382106c0f80e04c15ad407c6b03e350171740d6de0ab6b055b381ad8c176a20bb4f05da5812d241768e0bb43025a08169bc0b4d605a6302d2e81693c0b49a05a3f02d1d8168dc0b4660a96b034b182e544172960894905ca1822505502769b13302c9581648c0d0de0386b0543380e18c070a20b84f04c2680e12c070920b84704c2280e10c070820d83f01c1d8360dc070660582f01c1581609c070460d81f01c098179fc0bcfc07e7d02e3f0571f00b8ec05c740363702b1980b6e404b7002d3f8169f80b4fa05a6f02d370169ac0b4d205a63035310169840b49205a4502cbd8165e40b2e608971054b581a58c112920592b02c918161fc130fa0387b01c3c8161dc0b0ea0387301c3881a1bc070d60a86701c3180e1241308a0582f01c1581609c070460d81f01c098135bc09adc07d6b03eb501359c09acc04d63026b1012dac096c605a6f02d3581698c0b4be05a5d0252d812964094ae04a55025298129440947e04a33054b581a58c252b608959094a9822544092660592b02c9181a1bc070d60a86701c3183617c130ba0385b01c2c83615c130aa0385301c288120fc070660582f01c1581609c070460d81f01c098179fc0bcfc07e7d02eb902f5c00b8fc04c7b0263c8131cc098e404c71026380131ac098c604b7f02dbf012df6806f804b7b025bd012de4096f004b7702dbb012dd40b6e804b73025b9012dc4096e004b6f035b7012db40d6d804b6b025b5012d9c156cc04b65055b2012d8c096c405a7f02d3f0169f40b4de05a6e02d358169a40b4c606a6202d3081293c0948604a3f0251e8128ec0947405a3903d1c0128dc0946c05a3502d1a0128cc094620597b02cbc8165cc112e20a96b034b181250c0927608939024998124c40b2560592302c3f8261f4070f60387902c3b8161d4070e6038710343780e1ac150ce038630242780e10c0907e0483d01c1d80e0e40906e0983501c1980e0c40b05e0382b02c1380e08c1b03e03813 18 262143 7 127 11 2047 21 2097151
def cur_67 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_67_10 (Nat.sub p 320)) (cc_67_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_67_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_67_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_67_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_67_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_67_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_67_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_67_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_67_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_67_0 p) (Nat.blt p 32)
def f_67 : Nat → Nat × Nat := unpackForestF 0xc5b00c53abc5900b5faab5e00b5ba9c6100b57a835ea803400b5300b4f00b43a4c59a4b4fa5364a4b4300a5fa245fa3244a2453a225e00a5b9fc619fb4fa037c9fb4300a579bc5f9e2449bc539ba5e9c34f9c3439b82400a5398b6f98b6b98b679903498b6300a4f97a6493c6f96a4493c6b95a7c93c67942449404493c6300a4392b5490d6b91b5490d6390b5e00a3f8fa548dd6b8ea548dd638da5e00a3b8cc588ad6b8bc588ad638ac5200a3789a548256b8804f8804787a548256384c5b8583f858378524484c53823448225e82c5b82c538212800a337d45f7d4537d35f7d3537d34f7d34b7d3477dc547d3430095b60c5f78a3f7b34c78a3b78a3779a3c7934478a337814460c5360b5f73a4f7635c73a4b73a4774a4c7435473a437313460b5371c6e7194460b4f7036e7013460b4b6f1446e5626e15c60b47694546936e69b446bb4469a5f6aa4c6a45469a536913460b436623f6623b6623766b44662336095e6134f613436124f612436123f6123b6123761b446123360814009535f94457c6b5e97c57c675d93457b6b5c97c57b675b94457b4f5a93457b4b5995c57b47584545813457b4300943569545156b5536e551345136b53d715397c513675135f52134513535115e0093b501544ad6b4eb6e4e9344ab6b4d5714d17c4ab674ab5f4b9344ab534a95e00933499544456b4846e481444446b46d714697c444674445f45144444534415e0092b431543dd6b41c6e419443dc6b405714017c3dc673dc5f3e9443dc533d95e0092338b4f38b4338a4f38a4338a3f38a3b38a373934438a330085f284612834f36b7c283432824f3527c2824333d7133b7c2823f325713227c2823b30d7130c70282372dd712ec612eb602db442da7c2823328b4f28b4328a4f28a4328a3f28a3b28a372934428a332816000857274641f36f263541f363254641f26f242541f263233541f23f222541f23b214581f2371fb441fa541f2330084f1e35419d6319b5e1cb6419a6f1ba4419a6319a5f1a24419a530083f18c581456314452174681426f1625c142631425f14a5c1425300837132540ed63122640ec6f112440ec630ec5f0fa440ec530ea5e0082f0db58095630cb680946f0bb48094630945f0a3480945309352008270145f014530135f013530134f0134b0134704c540134301a3f01a3b01a370234401a330115e0081f0003f 9 11
set_option maxHeartbeats 0 in
theorem rc_67 : dagCheckRootsV4 fullMask g_67 ep_67 346 bds_67 (dagTraceF fullMask rootStock 11 f_67) (cur_67 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_67_10 : treeBlockF 320 346 (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) = true := by decide +kernel
theorem nj_67_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_67_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_67_1 h1 h2)
theorem nj_67_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_1 (fun _ h1 h2 => treeBlockF_at nb_67_2 h1 h2)
theorem nj_67_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_2 (fun _ h1 h2 => treeBlockF_at nb_67_3 h1 h2)
theorem nj_67_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_3 (fun _ h1 h2 => treeBlockF_at nb_67_4 h1 h2)
theorem nj_67_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_4 (fun _ h1 h2 => treeBlockF_at nb_67_5 h1 h2)
theorem nj_67_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_5 (fun _ h1 h2 => treeBlockF_at nb_67_6 h1 h2)
theorem nj_67_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_6 (fun _ h1 h2 => treeBlockF_at nb_67_7 h1 h2)
theorem nj_67_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_7 (fun _ h1 h2 => treeBlockF_at nb_67_8 h1 h2)
theorem nj_67_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_8 (fun _ h1 h2 => treeBlockF_at nb_67_9 h1 h2)
theorem nj_67_10 : ∀ i, 0 ≤ i → i < 346 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := block_join nj_67_9 (fun _ h1 h2 => treeBlockF_at nb_67_10 h1 h2)
theorem nc_67 : ∀ i, 0 ≤ i → i < 346 → (dagCheckNodeV4 fullMask g_67 ep_67 bds_67 346 (dagTraceF fullMask rootStock 11 f_67) cur_67) i = true := nj_67_10
theorem lb_67 : LowerBin fullMask rootStock g_67 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_67 kn_67 sub_67 gl_67 rc_67 nc_67

def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [16, 17]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4276677288 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276677288 * 2 ^ 32 + 4007716992)) (13 - 1) := by
  rw [show canon fullMask (4276677288 * 2 ^ 32 + 4007716992) = g_67 by decide]
  exact lb_67

end PEqualNP.Outside.L_meta_92323

theorem PEqualNP.Outside.L_meta_92323 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677288 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677288 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92323.table2_from_lowerBin (4276677288 * 2 ^ 32 + 4007716992) 13 PEqualNP.Outside.L_meta_92323.root_lb PEqualNP.Outside.L_meta_92323.wg 18 rfl PEqualNP.Outside.L_meta_92323.wfits PEqualNP.Outside.L_meta_92323.weval
