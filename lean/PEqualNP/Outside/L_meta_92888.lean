import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92888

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
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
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
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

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

def m_0 : Nat := 0xf0000000f0
def s_0 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_0 : Nat := 0x1000000070
def ep_0 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_0 : ep_0 = edgePack 0xf0000000f0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf0000000f000
def s_1 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_1 : Nat := 0x100000007000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_1 : ep_1 = edgePack 0xf0000000f000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa00aa
def s_2 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_2 : Nat := 0x2002a
def ep_2 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa00aa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xcc00cc
def s_3 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_3 : Nat := 0x4004c
def ep_3 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_3 : ep_3 = edgePack 0xcc00cc g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f0
def s_4 : List Nat := [0x500050, 0x300030, 0xf0]
def g_4 : Nat := 0x100070
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_4 : ep_4 = edgePack 0xf000f0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0x55550000
def s_5 : List Nat := [0x11110000, 0x5050000, 0x550000]
def g_5 : Nat := 0x1150000
def ep_5 : Nat := 0x140000000000000104000000000000011000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x55550000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0x55550000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x5555000000000000
def s_6 : List Nat := [0x1111000000000000, 0x505000000000000, 0x55000000000000]
def g_6 : Nat := 0x115000000000000
def ep_6 : Nat := 0x14000000000000010400000000000001100000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x5555000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x5555000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x33330000
def s_7 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_7 : Nat := 0x1130000
def ep_7 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_7 : ep_7 = edgePack 0x33330000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0x3333000000000000
def s_8 : List Nat := [0x1111000000000000, 0x303000000000000, 0x33000000000000]
def g_8 : Nat := 0x113000000000000
def ep_8 : Nat := 0x12000000000000010200000000000000000000000000000110000000000000
theorem epk_8 : ep_8 = edgePack 0x3333000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x3333000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xf0f0000
def s_9 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_9 : Nat := 0x1070000
def ep_9 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_9 : ep_9 = edgePack 0xf0f0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_11 : Nat := 0xff0000
def s_11 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_11 : Nat := 0x170000
def ep_11 : Nat := 0x6000000000000001200000000000000140000
theorem epk_11 : ep_11 = edgePack 0xff0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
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

def m_13 : Nat := 0xaa00aa00aa00aa
def s_13 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_13 : Nat := 0x2000a0002002a
def ep_13 : Nat := 0x20000000080000002800000000000000000002000a0002000800020000000200200000000000000000
theorem epk_13 : ep_13 = edgePack 0xaa00aa00aa00aa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_13 : ∀ b ∈ bds_13, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc
def s_14 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_14 : Nat := 0x4000c0004004c
def ep_14 : Nat := 0x40000000080000004800000000000000000004000c0004000800000000000000000004000000040040
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf000f000f000f0
def s_15 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_15 : Nat := 0x10001000100070
def ep_15 : Nat := 0x6000000000000000600000000000000000000000000000000000100010001000200010001000100040
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf000f000f000f000
def s_16 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_16 : Nat := 0x100000007000
def ep_16 : Nat := 0x600000001000000070000000000000000000000000000000000000001000000020000000100000004000
theorem epk_16 : ep_16 = edgePack 0xf000f000f000f000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff
def s_17 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_17 : Nat := 0x1f0000007f
def ep_17 : Nat := 0x60000000000000000000000000000000000000000e0000000800000010000000200000001000000040
theorem epk_17 : ep_17 = edgePack 0xff000000ff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff000000ff00
def s_18 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_18 : Nat := 0x110000007f00
def ep_18 : Nat := 0x6e0000000000000000000000000000000000000000000000080000001100000020000000110000004000
theorem epk_18 : ep_18 = edgePack 0xff000000ff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_18 : ∀ b ∈ bds_18, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x55555555
def s_19 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_19 : Nat := 0x1155555
def ep_19 : Nat := 0x54400000000000140000000000000104000000000000011000000000000000000000
theorem epk_19 : ep_19 = edgePack 0x55555555 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaaaaaa
def s_20 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_20 : Nat := 0x22a2a
def ep_20 : Nat := 0x2a280000000000020000000000000002080800000000000220200000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaaaaaa g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x5555555500000000
def s_21 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_21 : Nat := 0x115111500000000
def ep_21 : Nat := 0x1000000000000014000400000000010400040000000001101110000000000000000000000000
theorem epk_21 : ep_21 = edgePack 0x5555555500000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x33333333
def s_22 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_22 : Nat := 0x1133333
def ep_22 : Nat := 0x32200000000000120000000000000102000000000000000000000000000001100000
theorem epk_22 : ep_22 = edgePack 0x33333333 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccc
def s_23 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_23 : Nat := 0x44c4c
def ep_23 : Nat := 0x4c480000000000040000000000000004080800000000000000000000000000044040
theorem epk_23 : ep_23 = edgePack 0xcccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x3333333300000000
def s_24 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_24 : Nat := 0x113111300000000
def ep_24 : Nat := 0x1000000000000012000200000000010200020000000000000000000000000110111000000000
theorem epk_24 : ep_24 = edgePack 0x3333333300000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f
def s_25 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_25 : Nat := 0x1070f0f
def ep_25 : Nat := 0xe080000000000060000000000000000000000000000010200000000000001040000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f0
def s_26 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_26 : Nat := 0x107070
def ep_26 : Nat := 0x70600000000000100000000000000000000000000000001020200000000000104040
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f00000000
def s_27 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_27 : Nat := 0x107010f00000000
def ep_27 : Nat := 0x8000000000006000e00000000000000000000000001020100000000000104010000000000
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff
def s_28 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_28 : Nat := 0x17007f
def ep_28 : Nat := 0x680000000000000000000000000006000800000000001200200000000000140040
theorem epk_28 : ep_28 = edgePack 0xff00ff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_11, s_11, 4, g_11)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_11
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 43 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 43 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00
def s_29 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_29 : Nat := 0x1007f00
def ep_29 : Nat := 0x7e000000000000000000000000000100080000000000010020000000000001004000
theorem epk_29 : ep_29 = edgePack 0xff00ff00 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_29 : KnownBin bds_29 := by intro b hb; simp [bds_29] at hb
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_29] at hb
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_29] at hb
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb49682d05a0b4149290520a4148290520949282504a09410921042084108210420748e81d03a0740c901c001 0x1124c852040531f280e83c701a360b1a048b34855a0284f13260884c40221e0b0e04852482520108e07460284c1022060f02069ea3fe91df28df7467a13fc49de04dee267592fa095ce49e5247203f8c1dbc0dd9066c02f5c15a409cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a04074d5a3160c15285088e9c3260c12204050508040000000000 0x3f271f134f094764938461c344d91c6a8d332799134bc985e912d4996244a8a65251262413234 7 127 2 3 10 1023 17 131071
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_29_2 (Nat.sub p 64)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xf938f934063fed28ed24063b0637e3440633d638d634053fc93cc934053b0537be440533b24cb244052fa54ca544052b05279a340523043f043b7e4c7e407d4c7d400437683c6834682c68240433042f042b4f484f404d3c4d300427384c3844382c38240423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 64 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 64 (dagTraceF m_29 s_29 5 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 64 (dagTraceF m_29 s_29 5 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 64 (dagTraceF m_29 s_29 5 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 64 (dagTraceF m_29 s_29 5 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000
def s_30 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_30 : Nat := 0x1170000
def ep_30 : Nat := 0x160000000000000106000000000000011200000000000001140000
theorem epk_30 : ep_30 = edgePack 0xffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_7
  · exact lb_9
  · exact lb_11
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_31 : Nat := 0xffff000000000000
def s_31 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_31 : Nat := 0x117000000000000
def ep_31 : Nat := 0x16000000000000010600000000000001120000000000000114000000000000
theorem epk_31 : ep_31 = edgePack 0xffff000000000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_10
  · exact lb_12
theorem sub_31 : ∀ b ∈ bds_31, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_31_1 (Nat.sub p 32)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 43 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 43 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 43 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 43 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 43 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 43 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := nj_31_1
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0x5555555555555555
def s_32 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_32 : Nat := 0x115111501155555
def ep_32 : Nat := 0x444000001000000054400014000400140000010400040104000001101110011000000000000000000000
theorem epk_32 : ep_32 = edgePack 0x5555555555555555 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_21, s_21, 5, g_21)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_5
  · exact lb_21
theorem sub_32 : ∀ b ∈ bds_32, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x124292049024811c28e047023810467e13f01f80fc07a13d01e80f406e33701b80d816a0b501a80d016802d1c0d8001 0x14480444ca5cc250b238aa340d38a1341438043414480444835c7b506a4c62440d2859241428042432302244223433442a5c1a540d28112414280424db4fd34bbb479b43924f8a4b724752434a3f423b3a370a330d4f0d4b0d470d430d3f0d3b0d370d330d2f0d2b0d270d23044f044b144a044704460443043f043b04370433042f042b04270423041f041e041b041704130c12001f 13 8191 6 63 10 1023 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0xe9e1d2f12e62500e8f48e291a51340e86193c325bf5c7ea0191d7262e445a48190c31f863b0c6e2d1052e123414a82490319801f 5 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 28 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 28 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 28 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 28 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xaaaaaaaaaaaaaaaa
def s_33 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_33 : Nat := 0x2000a00022a2a
def ep_33 : Nat := 0x2a200000000800002a280002000a000200000002000a0002080800020000000220200000000000000000
theorem epk_33 : ep_33 = edgePack 0xaaaaaaaaaaaaaaaa g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_33 : ∀ b ∈ bds_33, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x3333333333333333
def s_34 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_34 : Nat := 0x113111301133333
def ep_34 : Nat := 0x222000001000000032200012000200120000010200020102000000000000000000000110111001100000
theorem epk_34 : ep_34 = edgePack 0x3333333333333333 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 5, g_22), (m_7, s_7, 4, g_7), (m_24, s_24, 5, g_24)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_22
  · exact lb_7
  · exact lb_24
theorem sub_34 : ∀ b ∈ bds_34, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x124292049024811c28e047023810467e13f01f80fc07a13d01e80f406e33701b80d816a0b501a80d016802d1c0d8001 0x14480444ca5cc250b238aa340d38a1341438043414480444835c7b506a4c62440d2859241428042432302244223433442a5c1a540d28112414280424db4fd34bbb479b43924f8a4b724752434a3f423b3a370a330d4f0d4b0d470d430d3f0d3b0d370d330d2f0d2b0d270d23044f044b144a044704460443043f043b04370433042f042b04270423041f041e041b041704130c12001f 13 8191 6 63 10 1023 16 65535
def f_34 : Nat → Nat × Nat := unpackForestF 0xe9e1d2f12e62500e8f48e291a51340e86193c325bf5c7ea0191d7262e445a48190c31f863b0c6e2d1052e123414a82490319801f 5 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 28 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 28 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 28 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xcccccccccccccccc
def s_35 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_35 : Nat := 0x4000c00044c4c
def ep_35 : Nat := 0x4c400000000800004c480004000c000400000004000c0004080800000000000000000004000000044040
theorem epk_35 : ep_35 = edgePack 0xcccccccccccccccc g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_35 : ∀ b ∈ bds_35, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 5 f_35) (cur_35 0) s_35 5 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 5 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xf0f0f0f0f0f0f0f
def s_36 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_36 : Nat := 0x107010f01070f0f
def ep_36 : Nat := 0xe000000000800000e080006000e00060000000000000000000001020100010200000104010001040000
theorem epk_36 : ep_36 = edgePack 0xf0f0f0f0f0f0f0f g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 5, g_25), (m_9, s_9, 4, g_9), (m_27, s_27, 5, g_27)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_9
  · exact lb_27
theorem sub_36 : ∀ b ∈ bds_36, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x12c09604a0648324092048064010478203f09f80fc07a13d01e80f406e33701a84d406a03309980cc06602d180d8001 0x60d02c4696344c22a5c8e2a4681938a09a0a0e010682828041240d71e6a0d24c6122064a16248282804120a0a01048745832281097064a8192810920a0a01049b34fd1a5e4d1e6687224f8925b891d4486923f411d948dc2466194f0ca58651c3286193f0c9d864dc3266192f0c958649c3246084f04258211c1086083f041d820dc1066082f04158a0a8104e082604118207c103c081b040b8204c3024001f 13 8191 6 63 11 2047 17 131071
def f_36 : Nat → Nat × Nat := unpackForestF 0xb4f0b4b0b47a454a238b344a234a1340b430a4f0a4b7b5c7b500a475a4c5a4459240a430a3f0a3b345834500a37125c125411240a33001f 5 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 28 bds_36 (dagTraceF m_36 s_36 6 f_36) (cur_36 0) s_36 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 28 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 28 (dagTraceF m_36 s_36 6 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 28 (dagTraceF m_36 s_36 6 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xf0f0f0f0f0f0f0f0
def s_37 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_37 : Nat := 0x10101000107070
def ep_37 : Nat := 0x606000001000000070600010000000100000000000000000000000101010001020200010101000104040
theorem epk_37 : ep_37 = edgePack 0xf0f0f0f0f0f0f0f0 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_26, s_26, 5, g_26), (m_0, s_0, 4, g_0), (m_16, s_16, 5, g_16)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_26
  · exact lb_0
  · exact lb_16
theorem sub_37 : ∀ b ∈ bds_37, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a002fc1703b801c00d826c031140e0001 0x3a480a443a380a345340434033400a5c3a50295c8150185c70505140404034540a3c3a3020381834a34f934b634713430a4f0a4e0a4b0a470a433a420a3f0a3e0a3b0a370a333a32294f294b29472943293f293b29372933092f292d092b092709250923184f184b18471843183f183b18371833082f082b08270823181f181e181b181718132812001f 13 8191 6 63 11 2047 16 65535
def f_37 : Nat → Nat × Nat := unpackForestF 0xb4f2d2f950e140b47850204051510382d0c01f 3 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 11 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 11 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 11 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 11 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xff00ff00ff00ff
def s_38 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_38 : Nat := 0x17001f0017007f
def ep_38 : Nat := 0x60000000080000006800000000000000000006000e0006000800120010001200200014001000140040
theorem epk_38 : ep_38 = edgePack 0xff00ff00ff00ff g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_28
theorem sub_38 : ∀ b ∈ bds_38, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 7 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xff00ff00ff00ff00
def s_39 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_39 : Nat := 0x100110001007f00
def ep_39 : Nat := 0x6e000000100000007e000000000000000000010000000100080001001100010020000100110001004000
theorem epk_39 : ep_39 = edgePack 0xff00ff00ff00ff00 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_29, s_29, 6, g_29)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_29
theorem sub_39 : ∀ b ∈ bds_39, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 6 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xffff0000ffff
def s_40 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_40 : Nat := 0x111f00007f7f
def ep_40 : Nat := 0x6e6000000000000000000000000e000000000000000e0000080800001110000020200000111000004040
theorem epk_40 : ep_40 = edgePack 0xffff0000ffff g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_0, s_0, 4, g_0), (m_18, s_18, 5, g_18)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_0
  · exact lb_18
theorem sub_40 : ∀ b ∈ bds_40, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x12c09604a0648324092049024030478203f09f80fc07a13d01e80f406e33701a84d406a03309980cc06602d180d8001 0x60d02a0695344c22a068e2e4682938049a580e28068282c041240d71e6a0d04c6022060f16068282c04120a0b01048745832281017060a8183c101a0a0b01049b34fd1a5e4d1e66861a4f0d258691c34861a3f0d1d868dc3466094f04a58251c1286093f049d824dc1266092f0497024ac124e09230c914813e2096e0475021a40fd007650370819860bc305618270c118207c503a081b040b820541026001f 13 8191 6 63 11 2047 17 131071
def f_40 : Nat → Nat × Nat := unpackForestF 0xb4f0b4b0b47a454a234a038ab44a0340b43084f084b7b5c7b500847584c584458340843083f083b345834500837105c105410340833001f 5 11
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 28 bds_40 (dagTraceF m_40 s_40 6 f_40) (cur_40 0) s_40 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40 : treeBlockF 0 28 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 28 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 28 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := fun _ h1 h2 => treeBlockF_at nb_40 h1 h2
theorem lb_40 : LowerBin m_40 s_40 g_40 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xffff0000ffff0000
def s_41 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_41 : Nat := 0x117000001170000
def ep_41 : Nat := 0x16000000160000010600000106000001120000011200000114000001140000
theorem epk_41 : ep_41 = edgePack 0xffff0000ffff0000 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_30, s_30, 7, g_30)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_30
theorem sub_41 : ∀ b ∈ bds_41, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x2 0xfef 2 3 2 3 5 31 6 63
def f_41 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 0 bds_41 (dagTraceF m_41 s_41 6 f_41) (cur_41 0) s_41 6 = true := by decide +kernel
theorem nc_41 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_41 g_41 ep_41 bds_41 0 (dagTraceF m_41 s_41 6 f_41) cur_41 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_41 : LowerBin m_41 s_41 g_41 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xffffffff
def s_42 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_42 : Nat := 0x1177f7f
def ep_42 : Nat := 0x7e680000000000160000000000000106080800000000011220200000000001144040
theorem epk_42 : ep_42 = edgePack 0xffffffff g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28), (m_30, s_30, 7, g_30), (m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25), (m_19, s_19, 5, g_19), (m_26, s_26, 5, g_26), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_29, s_29, 6, g_29)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_30
  · exact lb_23
  · exact lb_25
  · exact lb_19
  · exact lb_26
  · exact lb_20
  · exact lb_22
  · exact lb_29
theorem sub_42 : ∀ b ∈ bds_42, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x209cd78d35b95468ab57ccc559352fcd41750ef2d32530a2cd1f13452540eeb415cc002a80001 0x2c5f2c5e2c5d2b5b4b5a2b594b574b562b532b514b474b464b456a5f4a5b4a576a536a4f3a4d6a4b5a496a473a456a435a412a3f7a3b7a372a33095f095b09570953094f094d094b09490947094509430941093f093b09370933092f092b09270923185f185d185b185718551853184f184d184b18491847184518431841183f183b18371833182f182b18271823081f181d081b0817081508132c5f4c5e2c5d2c572c552c532c522b574b562b552b4f2b4e2b4d4a5f4a5b4a574a532a4f2a4b2a472a432a3f2a3d2a3b5a392a373a352a332a31095f095b09570953094f094b09470943093f093d093b09390937093509330931092f092b09270923185f185b18571853184f184d184b184718451843183f183d183b18391837183518331831182f182b18271823081f181d081b0817081508132c5f2c5e2c5d4b5f4b5e6b5d4b4f4b4e2b4b2b492b434b422b41c3404a5f3a5d4a5b4a594a573a554a535a514a4f4a4b4a474a432a3f7a3b7a372a33095f095e095d095c095b0959095709550953495209518950094f094b09470943093f093b09370933092f092b09270923185f185d185b18591857185518531851184f184d184b184718451843183f183d183b183718351833182f182b18271823081f181d081b0817081508132b4f4b4e2b4d4a4f4a4b4a474a432a3f2a3b2a372a33094f094e094b094709434942093f093b09370933092f092b09270923184f184b18471843183f183d183b183718351833182f182b18271823081f181d081b0817081508132c5f2c5d2c5b2c5a2c574c562c55c4542b5f6b5e2b5d2b4f2b4e2b4d6a5f4a5b4a576a532a4f2a4b2a472a432a3f2a3d2a3b5a392a373a352a332a31095f095b09570953094f094b09470943093f093d093b09390937093509330931092f092b09270923185f185b18571853184f184b18471843183f183d183b18391837183518331831182f182b18271823081f181d081b0817081508133c5f5c5e3c5d6b5f4b5b4b576b533b4f3b4d3b4b2b493b477b453b432b413a5b4a5a3a593a573a563a533a513a473a463a453a3f3a3b3a373a33095f095b09570953094f094d094b09490947094509430941093f093b09370933092f092b09270923185f185d185b185718551853184f184d184b18491847184518431841183f183b18371833182f182b18271823081f181d081b0817081508134c5f4c5b4c574c533b5f4b5e3b5d3b573b554b534b523b4f5b4b3b475b433a573a563a554a4f2a4e4a4b4a4a4a477a464a432a424a3f5a3e4a3d095f095b09570953094f094b09470943093f093b09370933092f092d092b09290927092509230921185f185b18571853184f184b18471843183f183d183b183718351833182f182d182b18291827182518231821081f181d081b0817081508133c5f3c5e4c5d3b5f7b5d3b5b2b593b573b553b532b514b4f4b4b4b474b433a5f3a5e3a5d3a4f3a4e3a4b3a493a434a423a4172403a3f3a3b3a373a33095f095e095d095c095b0959095709550953395209518950094f094b09470943093f093b09370933092f092b09270923185f185d185b18591857185518531851184f184d184b184718451843183f183b18371833182f182d182b182718251823081f181d081b0817081508133b4f3b4b3b473b433a4f3a4e5a4d5a3f5a3b5a375a33094f094e094b094709433942093f093b09370933092f092b09270923184f184b18471843183f183b18371833182f182d182b182718251823081f181d081b0817081508136c5f4c5b4c576c533b5f3b5d4b5b4b5a3b574b563b5573543b4f5b4b3b475b433a5f3a5e3a5d5a4f2a4e5a4b5a4a5a477a465a432a424a3f4a3e4a3d095f095b09570953094f094b09470943093f093b09370933092f092d092b09290927092509230921185f185b18571853184f184b18471843183f183b18371833182f182d182b18291827182518231821081f181d081b0817081508132c5f2c5b2c572c532b5f6b5e2b5b2b5a2b574b562b532b522b4f2b4e2b4d3a5f3a5b3a573a532a4b2a4a3a492a472a462a432a412a372a363a35095f095b09570953094f094b09470943093f093d093b09390937093509330931092f092b09270923185f185b18571853184f184d184b184718451843183f183d183b18391837183518331831182f182b18271823081f181d081b0817081508137c5f2c5b7c572c533b5f5b5b3b575b532b4f2b4e3b4d3b473b452b432b425a5f6a5e5a5b4a5a5a574a565a535a523a473a463a452a3f2a3e2a3d095f095b09570953094f094b09470943093f093b09370933092f092d092b09290927092509230921185f185b18571853184f184b18471843183f183d183b183718351833182f182d182b18291827182518231821081f181d081b0817081508133c5f3c5e3c5b4c5a3c573c563c536c527b5f2b5b7b572b533b4f3b4e5b4d3a5f3a5b3a573a532a4f2a4e2a4d2a3f2a3e3a3b3a392a332a323a312230095f095b09570953094f094e094d094c094b0949094709450943394209418940093f093b09370933092f092b09270923185f185b18571853184f184d184b18491847184518431841183f183d183b183718351833182f182d182b182718251823081f181d081b0817081508133b4f3b4b3b473b432a4f2a4b2a472a432a3f3a3e2a3d094f094b09470943093f093e093b093709333932092f092b09270923184f184b18471843183f183b18371833182f182d182b182718251823081f181d081b0817081508132c5f2c5b2c572c533b5f5b5b3b575b532b4f2b4d2b4b2b4a2b472b463b4523442a5f6a5e2a5b2a5a2a574a562a532a522a4f2a4e2a4d2a3f5a3e2a3d095f095b09570953094f094b09470943093f093b09370933092f092d092b09290927092509230921185f185b18571853184f184b18471843183f183b18371833182f182d182b18291827182518231821081f181d081b081708150813f34fe34bd347b343a24f924b82476243523f423b32371233094f094b09470943093f093b09370933092f092b09270923184f184b18471843183f183b18371833182f182b18271823081f181d081b081708150813001f 18 262143 7 127 11 2047 16 65535
def f_42 : Nat → Nat × Nat := unpackForestF 0x169e2d2c5a3e4541686293c5258a4776a8290c51f8a3b146e4d10519801f 4 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 16 bds_42 (dagTraceF m_42 s_42 8 f_42) (cur_42 0) s_42 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42 : treeBlockF 0 16 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 16 (dagTraceF m_42 s_42 8 f_42) cur_42) = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 16 (dagTraceF m_42 s_42 8 f_42) cur_42) i = true := fun _ h1 h2 => treeBlockF_at nb_42 h1 h2
theorem lb_42 : LowerBin m_42 s_42 g_42 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0xffffffff00000000
def s_43 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_43 : Nat := 0x117111f00000000
def ep_43 : Nat := 0x1008000000000016000e000000000106000e0000000001121110000000000114111000000000
theorem epk_43 : ep_43 = edgePack 0xffffffff00000000 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_31, s_31, 7, g_31)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_31
theorem sub_43 : ∀ b ∈ bds_43, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_43 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 0 bds_43 (dagTraceF m_43 s_43 7 f_43) (cur_43 0) s_43 7 = true := by decide +kernel
theorem nc_43 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_43 g_43 ep_43 bds_43 0 (dagTraceF m_43 s_43 7 f_43) cur_43 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_43 : LowerBin m_43 s_43 g_43 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0x9999999999999999
def s_44 : List Nat := [0x1111111111111111, 0x909090909090909, 0x99009900990099, 0x999900009999, 0x99999999]
def g_44 : Nat := 0x111111901111919
def ep_44 : Nat := 0x80000001008000018080010000800100000010000080100080800000000000000000000000000000000
theorem epk_44 : ep_44 = edgePack 0x9999999999999999 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_44 : KnownBin bds_44 := by intro b hb; simp [bds_44] at hb
theorem sub_44 : ∀ b ∈ bds_44, 0x9999999999999999 &&& b.1 = b.1 := by intro b hb; simp [bds_44] at hb
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_44] at hb
def cc_44_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20d102803400a004f067811c88c0c506203100880410e08100180040020010007c13d05e80f017803c01e00f00780312c0e0001 0x7ca60e9241a0784012878230e03e1b064320a860130b01e0203a10090580e0182c02258260f0481a080240c088160902012040240f0941c118341f050320905a0e0a81813028250404806078080ee6b4fcc6978ad1ef9a1dda4fb84976e91ec121d7a3faa4774e8de9119d014f9f2973051e44a1c613f87277064de0499be12f7b256f049dd491ba04f71096d2129a023b08465f086bc0fd5c1f2a83b5406ea20cd18192282f440567a0a8f01392026220464207c5c0f0a81b1402e2204c04090001f 13 8191 6 63 10 1023 19 524287
def cc_44_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82288460180200789e0745b26c1a1681a0609805c5705c152541324c121481020b8200440100000 0x8612a1046820fa00327e09950257c0783812540a1a12474901c8406e0a162345a491a138644d188145e051693058481312410091413410481301076929c2466c8f9aa326653981425c4e95936544b9192d320a548214e0752815460701020 10 1023 4 15 10 1023 18 262143
def cc_44_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8461084201802007c5785855150540501134410140100400f13c0f03c0f012c31084110401000400 0x98102e14cb2092ea4ab691ab23e988f5b12db4496c029360856824ac072684c98532983ca40d280245a092784a9c11a683e980f6582d800aa50269209640248e07850127e0915134680916824 10 1023 4 15 10 1023 18 262143
def cc_44_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0956328c2217cdf07c1d2705c070193641906058060180600db304c0300b12c0b02842804401 0x201263fa4427068fc0a1f4120c81c0702010091e81e3c83025048ee061d80a38044672a8e60f1c81a1a0247008cce115bc1f278326e05a860a9b413360256b048d40783c093384866248c60919da73034d5d492ca90590a69c14520092c4104d0123001c 10 1023 4 15 10 1023 19 524287
def cc_44_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0e0e0e0b6b0b0b0b0b0b0868080808064606060604440403923200b0801 0x9e6b93ad42712e4da509a0b9321425ca64b14495279284d24c0c49014904711e8d2381c468348b279144d2240c4401485049044c21826420408248836070280814024 8 255 3 7 10 1023 19 524287
def cc_44_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x93466310380401e4e270365b0d1683413e8a4420500802e960a23b1c0e05428108802402 0x3111c61a34c2271824d3001c5f834340497a122f02219824ba051720910c2c1c0543204862092d9265aa44b425166490c01a59028b10486c0f1001817824ae2515a490b81a56028ab0485a092a426540402b0494c0a2941251824a209142110800e07810 9 511 3 7 10 1023 19 524287
def cc_44_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x2c51a10993060c183060180000000000 0x1a00933c24670445d0789e0c32d2e65250c92b9905431c2e63050 7 127 3 7 10 1023 19 524287
def cur_44 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_44_6 (Nat.sub p 192)) (cc_44_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_44_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_44_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_44_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_44_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_44_0 p) (Nat.blt p 32)
def f_44 : Nat → Nat × Nat := unpackForestF 0x34024ce123384401d3c074bc69731a50c65731950c6173185001d1efe38bf8d2fd38bf4d2fc38bf0d00743bc122f0440193ee428b9090064b0191ec64cb1912c528b1492c428b10900643018fead28ab492ac28ab090063ba8132a040018de9428a50900633a30928448a1110054f0152e675c99d42665c99942645c991400547925324944924f249349206248140150e36388d8d234388d0d0053f884f22134880622014014ee104c850921040014de0a44014cdf64c7d911f4287d090052f014ade43c790c0052776061d8140148c044f720f1c8340112da8466a0f9a82d6a099a8256a091a81e01128044762d39992462905894d63091884101119801c0110c043f58929714c589196125590916029010f9581c010ec0437520f14834010cd4024471291c46470f91c3d470b51c26470951c24470780432010bc042b3e128f8463e0f8f8323e098f81e010a8042725928e640391009646370a0963e258c8d13825538c5343105095422f050953a2c4c0b120254d8952e25084a1342507498102505404262307004230107c604a1f53060461d490603e180c8683c180a8602601078581c0106c0417120f048340104c4024021280846020f82c440b0900832020b42024020a8082602094082402078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 209 bds_44 (dagTraceF m_44 s_44 6 f_44) (cur_44 0) s_44 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_0 : treeBlockF 0 32 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_1 : treeBlockF 32 64 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_2 : treeBlockF 64 96 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_3 : treeBlockF 96 128 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_4 : treeBlockF 128 160 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_5 : treeBlockF 160 192 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_44_6 : treeBlockF 192 209 (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) = true := by decide +kernel
theorem nj_44_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_44_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_44_1 h1 h2)
theorem nj_44_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join nj_44_1 (fun _ h1 h2 => treeBlockF_at nb_44_2 h1 h2)
theorem nj_44_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join nj_44_2 (fun _ h1 h2 => treeBlockF_at nb_44_3 h1 h2)
theorem nj_44_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join nj_44_3 (fun _ h1 h2 => treeBlockF_at nb_44_4 h1 h2)
theorem nj_44_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join nj_44_4 (fun _ h1 h2 => treeBlockF_at nb_44_5 h1 h2)
theorem nj_44_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := block_join nj_44_5 (fun _ h1 h2 => treeBlockF_at nb_44_6 h1 h2)
theorem nc_44 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_44 g_44 ep_44 bds_44 209 (dagTraceF m_44 s_44 6 f_44) cur_44) i = true := nj_44_6
theorem lb_44 : LowerBin m_44 s_44 g_44 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xffff0000ffff00
def s_45 : List Nat := [0x55550000555500, 0x33330000333300, 0xf0f00000f0f00, 0xff000000ff00, 0xffff00]
def g_45 : Nat := 0x17110000177f00
def ep_45 : Nat := 0x6e0000000000000000000000000000000000000600000006080000121100001220000014110000144000
theorem epk_45 : ep_45 = edgePack 0xffff0000ffff00 g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_12, s_12, 4, g_12)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_18
  · exact lb_1
  · exact lb_12
theorem sub_45 : ∀ b ∈ bds_45, 0xffff0000ffff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_45_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc607084c202fc3bf02f81bd06f01ba0ac88b106b83ad06a83a906983a506883a202880a1067c29f027819e02741981601854b0ae901a8001 0x1c23001b34001e15c00095000a12c01c14c00912c01703401a12c00292800601c01734400501c01b454002a3801923400093801813400412c00083801603400093800094801414400292c00094001215c00095000292c00092800093801013400292c00093000e14c00094000292c00923000812400602400823400623400934400292800712400082800502400c23f00b23b00a23700423300293f00293b00293700293300292f00292b00292700292300083f00083b00083700083300082f00082b00082700082300081f00081b00081700081302034f01f34b01d34701534301324f002a4b011247002a4300f23f002a3b00d237002a3300094f00094b00094700094300093f00093b00093700093300092f00292e00092d00312c00092b00092700092500092300092200084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081700081600081510f34f10834b1003470c03430bb24f002a4b0b5247002a430ad23f002a3b0a0237002a3300194f00094b00194700094300193f00093b00193700093300192f08812e00092b00192700092307912206e04f00084b05e04700084304f03f00083b03803700083300282f00082b02902700082300081f02101e00201da8e34fa6834ba3834784d34382724f81124b7e12477bd24377923f75e23b6ea2376be23369f14f67b14b65c14762214360313f5dc13b5ba13758013353a12f53212b4e31274ba12349004f46804b4360473fd0433d303f3a803b37103733503331a02f2f202b2aa02728102322101f17201e16a01b16301711201300101200001f 14 16383 6 63 11 2047 24 16777215
def cc_45_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f123818e023418b0a2816a81a026801a0068019046305842610184061017445c05643560cce33300cc03204c803200c802b1c0a90104001 0x1089301520412347e028f0d11e1183d3507648802932722f4d45a968ad2514a41ad463560169c02d36292682a495a48a0a906211ec32350129a0252404a28094101272024c5f09700922010b4e8159c8270084d7207c020e40419008310103c0207404a4019446a6b8d0d400cae0095001468024e00c9a2f4585c8a00653004a000a34014a0025400c9600a4001280064b1b9af3635a666acc8d4989a73034a5a68cb0d08152d2b25605494a8918051f00a3d0527c024f40c9e009390126a024c80498809300525c024a4049100921012400a0f8041e8282e010520208804108081e0103a94d012a2a02a3848468024e00c9a0083846068a0d3d39a5a6347446860a93c152582a47054860a8fc151d82a37054660253c04a58094701286024fc049d8093701266024bc049580927012460213c04258084701086020fc041d8083701066020bc04168082b0104e0209404118081f0103c0207460960b12c 14 16383 6 63 11 2047 19 524287
def cc_45_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa905306885401a004e0a6833408e3450a1850038004001e867de3e01f00f806c4360141ca004c11e20c0c5821c40e0040c104002 0x18bc0317769aeda359966abacd4751a6e8345ce4ba0a965992a82a51cc49b9491404ae80959012aa0254404a480941c025c0248af82f0085dbe09c0212404210084101074e80d8040f0081d0168960d0004a800b48032b802541e01a58454054715c8d0049c019347a06802d10049c00940a42580653004a05112ca44880a8e2891a5d45ab88ad6cd7ad1ad59356ac6a402d3805a6d524da848ac48f4151cd3235054620252404a08093d01272024d40498d012e01244021280424b904601082e40d8041a8081e0103b3097015280195c012a11d15005a202a3894468024e00c9a3d0347806802d4239a00095076088024e00c9a4212c0127002d0004a04112c01080028c00418400140124002080149840124 13 8191 6 63 11 2047 19 524287
def cc_45_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x82020808106001791d3ab4d052c24a052024609102410d0404100f83207880020006471900601141044310043040c0024307081420110001 0x7d03c7c3448045402a387f234009387e134008387b0348734f8634b823477a34302a4f02a4b02a4702a4302a3f02a3b02a3702a330094f0094b00947009430093f0093b00937009330092f0192e0092d0084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081d0081b00817008150081300c54583400095000b5c0195c0095000c5400948009507112c0195c009507012c7125402a487024400c5e00c5d7835d773554e34d7634975345563417425d732553724d02a497224502a4100959009510094d0094900945009416f12e009220085a008595f056008515f046008450081e0081d6945400b5402a386c23400938019343d0343c03400c5069340009503b03400948019446412c0094800c50009506312c0085000b40008406201400a300083002940621346425c02a50632446101400b5c 14 16383 6 63 11 2047 20 1048575
def cc_45_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa17d03d85e81ea2f30b981cc0e40f203883a87d406a02f19780b815c02819343941b6505582801400a004822010628204004000 0x2a489f24402a389d234009489934002a588e2549b15c01950971349503497344953449945402a38982340193896134008389403402b4e02b4d9224d8e2459114e0194d00849008417103d63035018168b0158514c008408f34a8e34602a3e02a3d8d13e0193d00839008315202d41025018168a01500940008406203400930008304002402a4a8b24602a3a8a2360092e009290092200921009200084a610460083a3f0360282e008290082200821008200181e0081d9e34f9c34b9a3479334302a4f02a4b02a4a02a479024602a4302a3f02a3b02a3a02a378c23602a330194f0194b01947019430193f0193b01937019330092f0092e0092d6f04f0084b60047008435003f0083b3e037008330282f0082b008290282700823008210181701816890158514481230803408425c02a508315c009507d0248114c7c034 13 8191 6 63 11 2047 20 1048575
def cc_45_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb102c01ae0a41e8f063428b0a24287098a5620180260018005b156815808e9e3808dc13700c853008c003000c002b14a4227089420094000 0x1944009480194402c5e02c5dac34dbf349be345b034102a5a02a59b825602a51b824602a450194dbd14a0094900948029460194501944009410292e029227405d660553704d00849bc045008410281e1301d9212ca5244a723400b5c019340195c0192c0195c0095002c5e02c5dba35db3359a9355b9351b825e02a5db824e02a4902a4202a4102a3aa42360295e0195d0195c0095901955b715200951009500292e0192d9012c0192502922b605d0085933055008517304d650450282d2b0250281e1101d0093801934a7234009380193400838b1034019340093801934b435eb335ab2356b035202b4e02b4d02a4a02a49a324602a41a323602a350193daf13a0093900938029360193501934009310292e029225504d440453103d00839ae035008310281e0f01d00948019448f12c0195c009508e12caa05c00850a6254a7234a7350a6340a52500195c0193c00a4c019240194c0192c0194c00940ac45eab45aa9456a845202b4e02b4d02a5aa4256a324e02a4da323e02a3902a3202a310294e0194d0194c0094901945a214200941009400292e0192d8c12c0192502922a104d008492d045008415403d430350282d2a0250281e0d01d 14 16383 6 63 11 2047 20 1048575
def cc_45_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205902c814c69e24f027033809a0cd02603108860bf11f02f417a03d01e80f40780b619b00d026803305884c40600a52c04a000 0xdf454de238dd23400938dc1343d034d9128d7124d5028c3024d9344d7344d5344da454d025ccf24c00a3cd8128d6124d4028c20241701cd245400938019341601c3c3443c344cb01ccc03eca032c702ac30269501e7c012c803cc601cc6234c7344c501cc3344d034dcf34ace346cd345c9344c402a00829c2026008219401e7b012f345df045afe456fc455f5454f435ef335df234ef034db023dee23a02a3902a38ec236eb235e823402a310193de313a0093900938e01360193501934009319312e7a1225603ddb03a0083900838d3036d1035c1034008312201e1501d 13 8191 6 63 11 2047 20 1048575
def cc_45_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e28e08a28a08a08818808428025f15e05835805615034e14263e23262a42a02a02241e21e01e01c11060e10e0026001 0xff35cce034fd35ccd034cc024f8124cb024f712cca034fb34efa34def23aed236f914ef6142e713ae21369912e801225803ddf03ada036d2035c90342501e1b01df145400b54d00343c034f145400b44cf034d9034ef454a7234e613802934de038d8034e5128d7024ed45402a3ce4128e1124dd028d60240193c009309812c7f120ea12ee91222401e1901de5234d5034e5344e7454e6238e42340193400838d4034c3024e245400a3c02928e1124dc028c20243c034 12 4095 5 31 11 2047 20 1048575
def cc_45_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8300810480817f827f807f807f807d847d017c027b0267a73b59398339802c9a2c012b812a03268725032500181a170216021483138213011183108200210000 0x23e6b91e350004a8006140014680093800c1c465162308a00094000c200028d0014a00095000520002502426bd2035a8e9ab470d4a3669d1a34a8b9a3458d08054b515256015254509180147c00a3d0149f0024f40127200935004990024c4012600292e0049480248801242009200041f0020f40107200835014190020c4030600082e0041480a088010420081e0040958517ebe8b75d457ac229d58d7c056b754357015a9d48d3c0569750347015a180297c014b600a570052980293c0149600a47005218028fe9a47c00a3b0051b8028cc014640095f004af00256c072b400957004ab00254c072a40094f004a700252c0729400947004a300250c072840093f0049f0024ec07274009370049b0024cc052640092f004970024b4042580092b0049500249c0124c009250042fd14178010b60085a0042bcec158010a60085200427cbc138010960084a00423c8811801086008420041f80a0f8010760083a0041bc4c0d80106600832004178020b80105a0081f0040f00207403298009404f89642d179e68bb0e35a869acc1cd59e66a307346861a2ab09340549311245015208065340129201945004a0a784b90e2447805d3502a9381340109310045004208a00784003aff3447e9aa3c4d00032b80095078a2a00a8e14e4680093800c9a0020e07a0680193c004982744b21c8bd0d45d8322abc114a186ad06355859a73c0d356647a02a398511a80a8c40327a0093900c9a8024c53825c861222e826920114b407a008398481a8020c44e03c1f01d005ae3c4d30016b8f134c004ac0065510824000c5c7c9183dc8c1ec6800195c81896006570012a10645e7922ec1cd79e86bb0734e831a4bf8d09f8682f53408292e80a965524aa02a51820af006574032b80095900caac08548012a2009504d09720848a020ba008592582a802144ee09a680452e01e9180d44c03c1d01d 16 65535 7 127 11 2047 21 2097151
def cc_45_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8902240860d8e3620584160057c15f017c05f0160757055c05700da13504d403500c443100ac62b00ac0280ca002800943028c0020000000 0xc50004a800e140018bc00c5da21aecdcd66566ab42351a09a6cfcd167c4ba02a598e92a80a9467a49b3c245004ae802564012aa00951004a4802504010bc0085d0042c802154070a40085100c2800213801092038420042080e0e80106c0081e00409002d126a68000b4800c1c4d515005471342340049c0064d00307000834005a24e916a728ad3835e9b9ad4d8d5a666a400b4e005a6cc89366248b1b23d0151ccc08d40546200949004a08024f401272009350049880e1280109200846004208020f4070740083900c1c0020d80106a008310040f002048030912c25c01528002540030a127454005a200a8e254468019340041a002d424e68000950005a0002500070812e45e96a2d4ad15a528a52835a931ab002d380169b2524d01524c5c914054832423d9191a8025340129200945004a08024e4012620385a0042b0021380109a008490042280e10801082018400041f0020e407064008310040f0020480129001848 14 16383 6 63 11 2047 21 2097151
def cc_45_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd06b50aa0ea41a8068c5953a50187361817641d4168359c157415425308ba52d04b012b04ac02a04a802a00261090024003180c00300003 0x30b15c45000d36002980012d803968004b200e5803a2595e06c004344ac190010c14b05c9f82a4e41324c0881b12c9a826568110322581701cad22a0064d001068018300b00e571590056915b344005240069100129803948004a200e5002a2593304c0042456411001080018400052c006950012b803958004aa00e540262594806c9e832484170010b15705400428006160034d800a60a791e0025b0072d00096401cb00444b2aa0d8008688e8320021828e0b93c0540141e4540d00306000a4800d22002530072900094401ca003c4b2640b9240548d826002122a60880084000c24006970014a14e23c004ae00e560012a80395006896544170010b117054004284c4132460880283c8a01a00e560072a00394801ca000ad6a9e6ac02b4aa71a30028f80147a0095e01cad002558072a40094e01ca5002518072840093e0149d0024e40727000936014990024c4052600092e004968064a80124c009250049200648801074008390141b0020c40304c008250040f002074018a935340005ae003150018bc00c5da61aed2cd565c69b4a349a49a2cccd06904bb472559092680a9268c48a02a41004ac8025440129a00949004a2802504070b4008590042b0021440109a0384a004248061200108c00845004208020780102540454005aa00a8e286468019340041a0031428068000950 14 16383 6 63 11 2047 21 2097151
def cc_45_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb780b682b680b503b500b481b480b480b382b380b2039f268aa9880585858188810180817a8c6629404c3d853b05380637813701310c0c4a0b81060b0581000b 0x17c2405f81717c3540024a0019245e80d1752305dc131753440024a001924624d3d8834b61cd1d8234360093d7f24b5f491d7b2435e48fd7823b5d88dd7423300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300213c0084b00211c008430020fc0083b0020dc008330020bc0282e0020b40081f0020780081d878d3e1934b850d1de634378893c02a4b77491c02a437588fc02a3b72c8dc02a3300653c0094b00651c009430064fc0093b0064dc009330064bc0092b00649c0092371013c0084b6f011c008436c80fc0083b6940dc0083300a0bd9902d0020ad8a0275cc0940082300207d6b01e0080740085c00616000854006140f401c00213001848002110018403c80716e4500069b000a600021b00186800219001860430070f101c29c0716e56400ad216d34400292001a4400e52000944002130018480021100184042c070f434f3c8d2d0c34742cd0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0094f00252c0094700250c0093f0024ec009370024cc0092f0064b80092b00249c009230024880084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f0020780081d5c517d7045b5bd15d6c45300ad7c02b5b00ad5c02b5300ad3c02b4b00ad1c02b4300297c00a5b00295c00a5300293c00a4b00291c00a430028fc01a3e0028ec00a370028cc00a3200257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092e0024b400927002494009230024880085f0021780085b00616800857002158008530061480084f0021380084b00612800847002118008430061080083f0020f80083b0060e8008370020d8008330060c8008270020980082500207c0081e0020756b01c00297003a5800295003a500a00b000a4c00e92000a4400e9002702c59914000a6c00e9a000a6400e9802602c0940b02402c59959002b48594d1000a4c00e92000a4400e90000948006510038480021102202c5a517d6845b59d15d6445300ad7c02b5b00ad5c02b5300ad3c02b4b00ad1c02b4300297c00a5e00296c03a5a00295c00a5600294c03a5200293c00a4e00292c03a4a00291c00a4600290c03a420028fc00a3e0028ec02a3a0028dc00a360028cc02a3200257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092e0024b40085f00216c0085700214c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b80082d0840b00081f0020780081b00206400813002048008110061000095c00e5600095400e5402012c5301b1410644b817000858588150008500060c00094c00e5200094400e5001f12c4e8171280544dc1300084858011000840 16 65535 7 127 11 2047 22 4194303
def cc_45_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0730b885c01d04419e0810018003c11e00ec17603711a84d40641b009800b43132090048020110008004002000238100002000 0x19e03c0400e674d100e03800828cfa2a00a8e3384680093800c9a0020e3360680401cd21a7e8cd2f4268f9a3430152780a92c0548e02a430151f80a8ec0546e02a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042780212c0108e008430041f8020ec0106e008330041380a0980104a0081f0040f0020740603800a34c79aa0028d001250019240051a630d10014680092800c920029230208800a50c79205f8170014717a034005206308c2ee0999835ecb9ad658d5b2a6a59434ec99a5648d1b226859025e0152d638958054a58d24e0152562c9180548400a3e0051e8024f40127200935004988024b401252009250049080a0f80107a0282e0041680a0b00105200822004108020780103b86340c322a6148e3084680093800c9a0020e30606981044 13 8191 6 63 11 2047 21 2097151
def cc_45_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0fc1c1ec00b84b80b80b80b42b40aa5aa073c7207016e16e06456216205a45a058154252117e141121101084061003 0x2d70018bc00c5de19aeee0d675e6abc1351e01a4efcd077c4ba02a59cb12a80a944012ba00959004aa8025440129200941de82f0021777a09c008490042100210401075a7036004168020940103c0081ddba2a002d100127000838005a86dcd0005471b52340049c0064d046069bb45edd2296e4d7b706b5b6356da1a9002d380169b9423d0151cecc8d40546200949004a08024f401272009350049880212801093a604600420e980d80106a0082d004128020780103a00b44d59a000a8e35c4680093800c9a08c0d001691ab4540049c6a01500107000828119a86a090001499b145ed822d6bd15b5a8a5ac35ed51a9002d380169ba924d01524e48914054820094d004a480251401282009390049880216b4e0ada604e00426e980f80107200832004188020b40104a0081e0040e83007016039a0230cf9a0688170010a00a01ccf0926748d3400980901c 12 4095 5 31 11 2047 21 2097151
def cc_45_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x941bc71e00f007803c01ccae0358c2c01600b005422811400a004d1a6052465bc2d01490a4052027113802f81410a00294102004 0x2942fc0481201c0162f00b177c26bbdb359e91aaf80d47be4bc02a5def92700a9240548402a410151d7388d8032ba0095900caa8025440325a01925ef02e8021672c0aa0085101416e380940503c1101d1211a0024e00326800838ec81a0028e2f40481001cee1af76cd6bb46add8352015a700ad340549402a49e692300a9079a46c02a3500c9e8024e40326a00931ca01e8020e7ae06a0083101416e340940503c0f01d00cae002543a60b800850e812a0908d00127001934121a8740d039e4a000a4c005205dc0901c039d545eea22d74915ba28a402b4e015a680a96b9c4adcd24e01526f348f80547202a32015188065340129201945004a08064b40324bcc04d00424e48114010820282dc581280a0781a03bc7454005aa0024e00107000c50e39a0003178018bbca359e49a8ec4d3790693c6345da1a0e6093405493c524501520802564012a20094d004a4802514012820085a0042cef4158010a3bd046004228020b40104a0081e0040e80315005471c22340049c0064d04606800b5cd5a2a0024e35008800838 13 8191 5 31 11 2047 21 2097151
def cc_45_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xe237007801a86d0168034019c1ce0660700d7c1be05f02f81781b03511e803400a004f06781246414a0010007430ac0500088001 0x2024548048e1ff2340024e1ef1340060d1f60287f515000a3c00a4a1fc1247d40a1e80247e08d1f61347e0d11f63447e9151f92387dc8d0009387d44d0230347c00a1f03447cd15000a3c7c84a1f11247bc0a1e802400a8e1842340024e00193466c0b183024060071ea0287a84a1ec12a7ac499e902a0020a5e80260020860b45d82916a124568411560c4540a0d7a0b35d09cd3a0a34d7608f60823a00a8e402a388188da0523580c8d002a310064f5fe13a0024e4009387ec4d8019350064d000931724175bf0556e8135aa0456d00f5f403a0020e4008387b80d9ed03579c0d0008316680b58202542c0781501d0029218102405007002c5e00b175d534d794d25e4345760d0402a5a00a965df25600a945df24600a9140194d002524019450025059804d002125e30450021040282d6400940281e04c075cf2440908d0009380064d000b5c 13 8191 6 63 11 2047 22 4194303
def cc_45_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1ace1cc1cc0cc099a9429029008a359958056156054154054050234e3022c22c02061c21061000e1064022020020001 0x8917a0b45d874d6a1c359860d5a0b351860d182634575493402a4988091402a4100653400949006514009416c41340084987c114008416ec0f5ac0356900b5890253d00782001d84cd121135487517a1c45d85d1560a452098d5a17355088d3a0a34d76c8f402a3986c8d402a310064f4009390064d400931728175c00556e00f4008398680d40083168c0b5880253c80781f01d002d702534c002d702534c834d01a202c0780721745e09d1761835e0a0d761834e85cd2612342840d060c34085897402a5974895402a510065740095900655400951854174008596bc154008516840b5870254300781d01d84cd721135c6800b01c01c83cd3a0e34d8248ea072368084e9fd136834135ab0457e80e9f303667c0b5860253c40781b01d09515000b5409515000b44825150242348044e0029347e40e1f20348004a1f802881d15002a3c7fc4a1fc1247dc0a1f10240680720402d610094a701e064076002347c04d200344 12 4095 5 31 11 2047 22 4194303
def cc_45_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd303a407440e782cd059a03281e402c8018a0e6d54d809b0134066804d009a01261e44148808e071c02340c5828b01100e20043815b58016c0000000 0x20d000a34002132363440028d000a4800e12000a508e4900038500028e0038380029023623000e1024235e904d6a403568fcd4a3e34e8f4d2a3c3468ecd0a3a25e00a96a3825600a94a3724e00a92a3524600a90800a3e0028f40093d0024e4009350024c40092d0024a4009250024840083e0020f40083c0020e40083500a0c8008310020b80082d0020a40082500a0880082100a0800081e00204a303408c11522f2388b88d0009380064d0038380020d00384800211229240002170038508a4d50038380020d22423000213003840890d123334f8c8d2e313478b4d0e2c24f8ac92e2a2478a090e2723f8988ee2523788c8cc0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b80082b00209c0082300a0880081f0020780081b00205c0081300204a7f45f9f516e7b4579d514e7335f00ad6e7135700ad4e6f34f00ad2e6d34700ad0c00a5f00296c00a5700294c00a4f00292c00a4700290c00a3f0028ec00a370028cc0095f9985780095b0025680095797c558009530025480094f9545380094b0025280094792c518009430025080093f00a4f80093d90c4f00093b0024e8009378d04d8009358884d0009330024c80092f0024b80092d00217c0085e00216c0385a00215c0085600214c0385200213c0084e00212c0384a00211c0084600210c038420020fc0083e0020ec0383a0020dc008360020cc028320020ac0082a0020a40082700209800823002088008210080800081700205800815 15 32767 7 127 11 2047 22 4194303
def cc_45_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f027039c026c19b0264299024c69301d1f7305c817009c006c11ac16b01a0368011e146051414110fc23e04f02342016f04040c10204002 0x25a454002d10008340020d000b50968d0002a389608d0009380064d0038380020d25e45e97514a5c35e96cd6a5935695cd4800b4e002d363e23d00a8e65623500a8c4009490025040093d0024e4009350024c40084d00e128008460021140083d00e0e8008390020d8008350020d0008310020780081200211000b44938d000085c00a8e2512340064d003838002d224e4540024e00083495117a5345a94915a5045293cd7a4d352002d3800b4d93093402a498f091402a4100253400949002514009410024e40093100e168008560021380084d00213000849002114038420021040083e0020f40083500e0c80081e0020480c01002c04247340002170038500280424623402404008010918d100701091d15002a389148d0009380064d0038380020d004010928d3e4934b920d1e4434300a93c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00a0a8008270020980082300207c0081e00206c0081900205c008130020480081100c040008440028d00085c8e4d5000a34 14 16383 6 63 11 2047 22 4194303
def cc_45_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606e4db60ea8ca906905a3068039a1a194830de0b750da8b670d70b590d38b4e012c34b012c049092402a7ca41290094424048432100021 0x83c9b05b26216496c530009489f8510009409244f232134002130038480021100384007c0827a3400021501e0109e51427c16c0025a2521640025824813c8c44d00086c00e1a00086400e1801d0200700427a15c9385524713c8c04d01b0200680427813c8b84d01902000a8e22e2340064d00083c00e0e0180109e559002b489dcd1000a480069126b16c9845925d15c9345525714c002522761440025024413c8b44d00084c00e1200084400e100150200029200084c0500424215c002562741540025400293c8e84d00085c00e1600085400e14013020002940008540480427216c0025a2401640025800293c8e04d00086c00e1a00086400e180110200028e00083c0400423e14c002522701440025000293c8dc4d00084c00e1200084400e1000f020002900008440380426e15c0025623c1540025400293c8d44d00085c00e1600085400e1400d0209a515000b540020d000c509a4d0000c5e0031766c3599acd465434d9a8d266834595cd064224d00a9266724500a904009590025440094d002524009450025040085d00e168008560021540084d00e1280084900211800845002110008410020780081200315002a389908d00193400e0e000b5c939150009380020d000c5e0031766535d96cd665235598cd4662349984d066025d00a9664025500a9440095d00256400955002544009490025040085e0021740085c0021640085500e148008510021380084d0021140384200e0e80083600207800812 14 16383 6 63 11 2047 22 4194303
def cc_45_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf217e207c00f781ef01a6734c06686cd019a03281d61eab035406a40d480a9015202883c31c86010c0208241007c0cf801f003c835b3c1d34340800d 0x2a256400ad22a134400292002a4400e52000944a3013002848a7c1100284000b1528d34000ad7002c5e00b1769d35da70d568a34da6cd269a345a30d0402a5900a94402a4d00292402a450029040295d00a5540194d002524019450025040385900e1440084d00e1240084500e1040281e00a04a9545400ad52872340024e0019340020d002c50a54d0002a5000b17802c5da60d768f359a20d5697351a58d369434500a97400a5900a95400a5100a92402a41006574009590065540095100a5340294500a4b402925002174038590021540385100e1240384100a0780281200ad128d34000ad228d4540028e2872340024e00193400e0e000834a4916a91456a40d7a8f35aa38d5a8c35200ad3802b4d00a92402a4100a8f400a3900a8d400a3100a534029450064f4009390064d40093100e124038410020f4038390020d40383100a078028120029400195c00254003850a1115002b44a1c8d0009380064d00083400ad428434000a9428a45ea2516a88456a1914a8535aa0cd5802b4e00ad3402a4d00292402a4500290402a3900a8c40194d002524019450025040293d00a4d40292d00a4940084d00e1240084500e1040383900e0c40281e00a04aa845fa9916ea3457a7914c02b5f00ad6c02b5700ad4c02b4f00ad2c02b4700ad0c02a5f00296c02a5700294c02a4f00292c02a4700290c02a3f00a8f400a3b00a8dc02a350028cc0095f00e56c0095700e54c0094f00e52c0094700e50c0093f0024f40293b00a4e80093700a4d8009350024bc0292e0024ac0092700248c0292200a17e9905e00a16c0285a00a15e9305600a14c0285200a13e8b04e00a12c0284a00a11e8204600a10c028420020fc0083e0020f40082f0020b80282b0060a802827006098008230020880281f00e0780281d0021325415c002562801540025425e14c93c5124a13c8cc4d00085c00e1600085400e14020020 15 32767 7 127 11 2047 22 4194303
def cc_45_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf17be037c06f01de01bc035c3d5acab015602a80d500aa0154028c3d0829e07380a641b6ac1e9e3c006030c00120c2400480028d030406000c00003 0x2d7003b58002d5003b50b00d22bf34000a9000293cab04c00085c00e142ba340ae915002a38ae48d0019380024d0038380020d2bd34faf0d2ebb347ae0d0c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082900209c008230020840081f00206c0081a00205c0081600204eb3340acd15002a38ac88d000938ac44d0038380020d00384800211002a400021700385000e0e00083400a8c00084c00e102b634fad4d2eb4347ac0d0eaf24f00a92eae24700a90ead23f00a8eeac23700a8cc0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0084f00212c0084700210c0083f0020ec008370020cc0082f0020b80082b00209c0082300a0880081f0020780081b00205c0081300204af045fbb916eec457b9d14c00b5f002d7800b5bb84d6800b57002d5800b53b6cd4800b4f002d3800b4bb48d2800b47002d1800b43b28d0ac725f00a96ec425700a94ec124f00a92ebe24700a90c00a3f0028f803a3d00257c0095b00255c0095300253c0094b00251c009430024fc0093e0024f6b713c0024ec009390024dc009350024cc009320024c6ab1300024bc0092b00249c0092300217c0085b00215c0085300213c0084b00211c008430020fc0083e0020f40082f0020b80082b0020a40082300a0880082100207c0081e00206c0081700204c00812a741b296064a2817002858aa415002850a4817285054a3c13002848a9c11002840a89142a536c00ad800096c00e582a406c00a1a28806400a1829c05ca501529104ca0c1128d04ca80112a0454a1c8d000834 15 32767 7 127 11 2047 22 4194303
def cc_45_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8704382144d7a6a0b5019c6c646303105842c2047d23811448a045022810c47a623d118088230a1708b803161800b080a8002000 0xc50b74d42e0459b7d146c835db14d5400a5e002976de24eb4c92adc246b2c90802a3e00e8e803a3600a8c80092d0024a4009250024840085d0021540082d0020a4008250020840081e00204800a44b64d12d625800211002a480025200194400e122d6450002d72da45eb6114ac334db00d16d725eb5496ad4256b4c94800a4600291402a3e00e8e803a3600a8c80092d0024a4009250024840084d0021140082d0020a4008250020840081e00204acd25400291000b50b34d0002a3c00e8d00092800649003828002092d145eb4114ac234dafcd16cf25eb3896acc256b2c94800a4e00293402a3e00e8e803a3600a8c80092d0024a4009250024840084d0021140082d0020a4008250020840081e00204800a54b24da2c8360002d7003b58002d5003b5000a4f2af13000e1600085400297000b6c00eda000b6400ed82c6358b14d4002a5000a4f2ae1300021b003860002912c3358b08d4000b4c00ed2000b4400ed000293cab44c00384800211000a4c 13 8191 5 31 11 2047 22 4194303
def cc_45_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xe501be1b780ef00c6318c031806281c3058603080d41a5b9ab6014c429804b1094050c3a1803f087610d829291240248008418e841c0204680800002 0x2a380028d0009380064d0028380020d000b44c00d7aff35abf8d5afd35200ed3803b4dbf0936fb2450028f402a390028d402a310064f4009390064d40093100e124038410020f4028390020d40283100e0780381200297002a380020d000b40be517af845abdd15af645200ed3803b4d00293402a4900291402a41bd48f6f4235006534009490065140094100e4b403925002134028490021140284100e0e40383100e07803812c6117f1645bc4d15f0f453c38d7c02b5bc34d5c02b53c30d3c02b4bc2cd1c02b4300a97c00a5b00a95c00a5300a93c00a4b00a91c00a4300a8fc03a3d0028ec02a3700e8d400a3300257c0395b00255c0395300253c0394b00251c039430024fc0293e0024f4009370024d40293300a4c80092f00e4b80092b00249c0092300e4880385fc181780385b00e16803857c041580385300e1480384fbe81380384b00e12803847bcc1180384300e108008370020d8008350020bc0082e00a0ac0182a00a09c0182600208c0082200a07c0281e00a07400b5cbc4d6000b54b4cd42da348b44d02bd13cad84c2e6368b80d8000b4cbbcd2000b44b38d02bc13cad44c2eb450ba914000b6cb54da000b64bb4d82bb13cad04c2d6358bacd42ba13cacc4c002a300064b00092000e082e5258b6492003a30ae44b2b2120ba9592e4368b7cd82d8358b40d4000b4cba4d2000b44b2cd0002a48ba09100094800a512b813cac04c00384800211000a44b94d12d625800211002a380024e00193400e0e000c58b99166e4451b24d76c635500295800a55b8c93ad524ab8891ace24200a8f803a3a00e8d802a320024b40092900249400921002174008550020b4008290020940082100207800812b7495000a44 15 32767 7 127 11 2047 22 4194303
def cc_45_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xda01b2075c15f987496e801c0238006c08d605ac032076400c6058412b0b4e108c20f841b0836006c00d409a801d303a006c10d801a0200680000000 0x21728723400e0e31f45ec7916b1d456c7114800b4e002d3402a4d00a92402a4500a90402a3900a8c40094d002524009450025040084d002124008450021040083d0020d40081e00204b3345fcc516f2f457cad14c02b5f00ad6c02b5700ad4c02b4f00ad2c02b4700ad0c00a5fca097800a5b00296800a57c9495800a5300294800a4fc8093800a4b00292800a47c6c91800a4300290800a3f00a8f800a3d00257c0095b00255c0095300253c0094b00251c009430024fc0093b0024dc009330024bc0092d0024ac0092900249c0092500248c0092100217c0085b00215c0085300213c0084b00211c008430020ec0283a0020e4008370020d8008330020c4008270020980082500207c0081e00206c0081700204c00812be417003858c6415003850bfc13003848c5c1100384000215312450c54db002b60c501b003868bdc190038600020f002a380020d31256400ad231134400292002a4400e52000944bf413003848c401100384000e56000954c201b30306400217003858002150038500025b0039600021b00386800219003860c1c1730205400e52000944bf0172f50540021300384800211003840002570039500021700385800215003850bec132f404400315003c5e00f176f934dc28d2709345bf4d070825dc1c95400a4d00a92400a4500a9040194d002524019450025040385900e1440084d00a1240084500a1040381e00e04802a380020d000c5000f17803c5dc14d76ff359bdcd570435100297402a5900295402a51c0c93702245006574009590065540095100e4b403925002174028590021540285100e1240384100e07803812 15 32767 7 127 11 2047 22 4194303
def cc_45_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb01ae13580eb00d601a80b4c0e980b738d92db0034046800c8119002e875d00ba016c1280b5000a000e0c1c0036043c607800f001e00301800c0000 0xb500065700095000e14003a34ce8d4003a500028e33f35ecf8d6b3d356cf0d4800b4e00ad2802b46002d0b3b25ace495b3824ecdc90803a3e00e8f40193d0024e4019350024c40392d00e4940083d00e0e40083500e0c40382900e0840381e00e04b6f45fdb916f6c457d9d14f6535fd8cd6f5f357d74d4f5c34fd68d2f58347d5cd0c03a5f00296c03a5700294c03a4f00292c03a4700290c03a3f0028ec03a370028cc0095f00e56c0095700e54c0094f0025340394b00e52800947d54518009450024fc0393b0024dc039330024bc0392e0024ac0092700248c0392200e17f4d05e00e16c0385a00e15f4005600e14c0385200213c0084e0021340383f00a0f80383b00e0e803837cd80d80383300a0c80082f0020b80382b0060a803827006098008230020880381f00e0780381dc7c97000a58cd095000a50c8c93000a48cc891000a40cb91433026c0029a31d2640029800086c00e1828723400e0e32e56400ad232d344c8493000a48cb091000a400025200294400e1200084400317800c5dc7cd372a349ca4d172134100a96402a5100a93402a4900a91402a41002534009490025140094100217400855002134008490021140084100207800812a1c8d00383800317800c5dc9cd7723359c74d572635100a97402a5900a95402a5100a92402a4100257400959002554009510021740085900215400851002134008450020780081200a8e2872340024e00193400e0e000834c90d7b2335ac88d5b21352002d3800b4d00a92402a4100a8f402a3900a8d402a310024f4009390024d400931002134008450020f4008390020d40083100207800812 15 32767 7 127 11 2047 22 4194303
def cc_45_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d04c08c00be1be0bc1ac8a828ed8e08e08e08648418408404dc4c04a14814804804804044004004003c23c001e000 0xa0f003838d780d00283000e52000944002130028480021100384000a0f338034d6c0d35905c00e4e00093400a133370440020f0038380020d0028300020e400831002d3803b4d0025240094100e16b410560021380384dd581300083e0020f40081e00204b49454002d5353234d484d002c5400f17803c5dd50d6751351d30d3400b49d2cd1400b41d409774f255cfc93402a49d3891402a4100e57403955006534009490065140094100e16403851002134038490021140384100e07803812d24d0000b5cd2515348234d1c4d00383800b1434335000f17803c5dd30d7400b59d2cd5400b51d28d2746341d1497402a59cf495402a51d1093742245006574009590065540095100e53403945002174038590021540385100e1240384100e0eb4103600e07803812 12 4095 5 31 11 2047 22 4194303
def cc_45_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9395202a00d400a0113e06584cb009601280a4c0c901841c6f34dc01b012e105c00b0116002c005408a010d8d1b002a1854007860f00180c300000c 0x38435ee0cd6b82356e04d4802b4e00ed2803b4600ad0b8025edfc94b7b24ade491800a360028d40093d0024e4009350024c40092d0024940083d0020e4008350020c40082d0020940081e00204b7d35cdecd7002b5000e97000a5800295002a5000e0a00082400293000c5c00f16000c5400b1437924c00a9037723000217003850ddcd137625c0020d003a4c00317b74452002d3803b4d00252400941002158008550021380384ddcc0f8038320020780081200317c00c5e00316fa645a00315c00c5600314fa2452e7cd7f9d35be68d5f94353002d3c00b4e00ed379225fe3896f8c257e1494c00a4fdf893400a4b00292400a4700291400a4300a9077c23fde88ef78237dd48cc0095f00256c0095700254c0094f0025340094b00252400947002514009430025040093f0024ec009370024cc0092f0024ac0092700248c0085f00216f7205a00215c0085600214c0084f0021380084d0020fc0083e0020ec008390020cf550320020c40082f0020ac0082700208c0081f0020780081b00205c0081300204b7005400e52000944d501b34a0640021300384800211003840dad1436d06cd4c17348054d4817347054dad5936a348da4d1000a48da0910039480025135106cd181900084c00e1200084400e1035006cd101933f05c00e1636605400e1400284ccec1100283c00e0e36403400a0c3430540021133a034d891b3614600025b003960d801b003868cf419003860d3c1734205400a0f339034 15 32767 7 127 11 2047 22 4194303
def cc_45_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87b3e4b81be6f0b86e0b82e09a2607a1d1741d05d9704d13044910441103c83c0c0300841100400 0x834e78d700083c00e0c000b5cd24d33493400031b003c6800319003c60e711639b450e64d400086c00e18003830e651939835ce5c8e3962340024e39513400e0e0008340031739345800315381450e0093002a4000e1600085400291391568e415838f25c00296000a5400a94000c6ce0d1a000c64e35183872540029138735000ad038b568e295837f35c00ad438925c00296000a5400a9438824ce189100382800209000a5c0020d000a44 10 1023 4 15 11 2047 22 4194303
def cc_45_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x880887818701800e8000798d7901788178807801699d6980688268805c985b035b005a815a805a805a014e1827cd2701191c19001587150104a1048004010008 0x257003950002170038580021500285000a0f3aa034df40d00083400317803c5d002d67bc351002564009510021780385ded4138038420020d80083500207800812002d6bba35600ed3800b4d0024e400931002118008450020d803835d580d00081e00204800c54d24d0003b5c00f17803c5dee0d77b7355002d37a5349002d17a4341ebc93402a49ed891402a41006534009490065140094100e16803859ed4158038510021340384a00e12403848ed41180084500e1040381e00e04800c50d24d0003c5e00f17400b5de94d6400b55e90d47b334dec8d17b125d00a967ad25500a9440195d002564019550025440085d00e1640085500e1440384900e1040381e00e0480094800651003848002d7000a40ebcd7bae35aeb4d5bac35200ad3800b4a002d1802b42eac92baa24600e8f803a3d0064f4009390064d4009310020f4038390020d40383100e0a40382100e07803812f4917fd145bf4115fcb453f24d7fc735bf0cd5fc1353f00d3fbf34bef8d1fbd34300e97c00a5b00e95c00a5300e93c00a4b00e91c00a4300e8fc00a3b00e8dc00a3300257c0395b00e56800957eec5580395300253fb914e002534009470025140394300e5080093f00e4ec0093700e4cc0092f00e4b80092b00249c0092300e4880385fed01780385b00e16803857ec01580385300e148008470021180084500e0fc0283e00e0ec0383a00e0dfa903600e0cc028320020bc0082e00e0ac0182a00e09c0182600208c0082200e07c0381e00e07400b58e851779c455002d5800b55e90d3803b4a00ed1ba5342e449678b251e0c8f402a39e9c8d402a31002574009550024f4009390024d400931002174008550020f4008390020d40083100207800812d2515002a38a1c8d0009380064d0038380020d000b50e811779b455002d7800b5de94d3803b4a00ed1ba4342e409678a251e048f402a39e8c8d402a31002574009550024f4009390024d4009310021777405a002158008550020f77403a0020e4008360020d4008340020c40081e00204800b54e851a3a046000317003c5800315003c5000e16000854 16 65535 7 127 11 2047 22 4194303
def cc_45_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9135202a405401a6054c029805202a30346021ce1e4b3410620ca04940028005000a001008200034186800b0415022a0054007860f0012182008008 0xf7cd5002b48f54d1000a4c00a92003a44002900038280020900085cf6095000a34002d43d8340002933dd45ef7116bdb456f6914802b4d00ed2402b4500ed07d925af5c95800a4e002937d623ef548c80094d002524009450025040092d0024940084d002124008450021040082d0020940081e00204bfc45ffed16ffa457fd514c00b5ffc4d7800b5b002d6800b57fb4d5800b53002d4800b4f00ed3800b4dfac97fe925bf9c95fe3253f8893fe124bf8091fde2430028fc00a3d0028ec02a390028dfd42350028cc00a3100257c0095b00255c0095300253c0094b00251c009430024fc0093d0024ec009390024dc009350024cc009310024bc0092b00249c0092300217c0085b00215c0085300212fb904a0021240084700211800843002104008370020d8008350020bc0082b00209c0082300207c0081e00206c0081700204c0081200e56000954ee01b3b3064002170038580021500385000253003940e60113cf4500025b0039600021b00386800219003860edc173b2054f3d593ce348f34d1000a48f30910039480025139e04400e56000954ebc17003858f281500385000a0f003838f200d002830002113c646cf15183c406c00e1a3ad06400e180039380024d00283c00e0e3c203400a0c37604400e4e00093400a133ab0440020f0038380020d002830 15 32767 7 127 11 2047 22 4194303
def cc_45_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe38e72dc80b5086804d001a0034006800b6356c02c82590082610009f023e0048689001004200034186800908110222004400586031004040010000 0x5af002b5a0056ac002d4a039a740634a80a68d010d0a0192f402252802494ffc91801d1f003a3d00327a0024e400c9a80093100725a00e4940041e80383900106a00e0c401c1480382100703c00e04a1aa2fc3345b8628af0b114e159afc2935b84e6af098d4e121a7c2234b83c68f070d0c01d2f800a5b0074ae00294c01d27800a4b00748e00290c01d1f800a3b00746e0028cc004af80095d0072b600e568004abc1a1560012aa00253c01ca58009470072860024fc01c9d8009370072660024bc01c9700092b00124e00248c01c9100085f0010bc00217401c27c1204e00709600e12801c23c0804600708600e10801c1f80283e00707600e0e801c1bbfe03600706600a0c80041780082e0070560060a801c1380182600104600208801c0f80381e00703adb4d51fa2363f046400169800ed2001da2000b400070700020d1fca2837036c7f2ac8fcd1b1f7a32000b4c00769000ed10005a03f82387ee4680024e1fb09a003838001068d25150005aa000c5e0018bafd0d65f99a8b4c34d007692d2cd1401da0bdd24d005492fc89140152080094d001292002514004a080085d0010aa0021340042480084500108200207800409000b5c6928a80020d00062f000c5d6986ba00ed65a59aa803b517e0692fbcd05f712e802a597b64aa00a944004ae8009590012aa0025440042e8008590010aa002144004268008457740740020d80040f0008127ba6b8002d61f61aa000b50005690f64d1000526002a487d4488002901f41b6000b687b66c8002d800151c3d72340010d800e180015a23e625c7ca4a8002930015243e4244001480002d3001da4002b4400168000a921eb122003838001068d64911ad9ae3df240 15 32767 7 127 11 2047 23 8388607
def cc_45_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2cc20ba4b629cd9c09c09c09449219209205bc5815805805045005005004c24c011e100100084061041040040040002 0x421568840ac000257001ca841f05c0070b101415001c2841404c81408800a0f1ff81a00283c0070710740d00141800084900108200317801e2e8009590012a200217801c2ec1b05c00109c00213401c1d40903600103c002049a4a2a000b4483046905c4d0015a241945e82c8a4002d79d29ad34b3560016a400ed3801da6c1524d82848b01c8f40151cc1323500546200e53401ca280193d0012720064d4004988038490070820020f401c1c80083500706200e07801c09000b486928a90408d20789a0038388168a000ad000062f3a545a6968ac00314a089af40e35200769c00ed3606926802a4980a48a00a9060611ec0a23500329a00252400ca280094100727a00e4d401c2d40905600109a00e1240042280384100707200e0c401c0f0038120018a0006530004a000384000746800292200228003a40 12 4095 5 31 11 2047 23 8388607
def cc_45_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a01300a6004c0098013002581450c3d9a6a20d401a0134006408c80190030045c088468c88190030046000b810f101e002430480030c06000018000 0x21c92a000a440058a10e4d021f23643d4608786d800ad821d936000a680014c800a9821d12e4382540070500020900062f800c5e0078ba002d7e331ae800b5b0016b2002d5c005aa800b538c86a3188d3e2f9a5c5c3478ac68600297e2992e800a5b0014b200295c0052a800a530054a314493e27925c4d2478944871188fe2111dc3f23786e46600257c004ae80095b0012b200255c004aa8009530012a200253c004a58009470012860024fc0049d8009370012660024bc0049580092700124600217c0042f00085d00109e002138004258008490010870681080042080083f001076eec0e80041b8008360010660020bc0041580082700104600207c0040f00081b00102e00204c004090039580012a800217001c2c0008540070a1064132088224340448608a10c81b20c02641004482e09903c112182b242f34885c688002922169220039480012890581720702a00084c00709000211001c200039580012a80021700142c0008540070a000a0f20181a42a0348500d800e4e00049a00284c8040880020f001c1c0008340050610541720602a40704c00709109411001c2000284c80208800a0f001c1c42303400506102c15000422400034 15 32767 7 127 11 2047 23 8388607
def cc_45_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42b21a09a009e19e09e09e08e88e08c155c5405215204284012e92e02e02a22a0281261168141140140086080080004 0x16b8d24d31a49a0000d6c007ad000359001eb045e35c8ba6a116cd000043600386000708116d1522d1b64592388b04680024e22b89a0038380010680029700162f003c5a0078ac00b14a209a6c553498a868b120d062812d44e25600148c0029162391f43c23200129a002524004a280094100125a0024940042680084900108a0021040041680082500103c00204a2923645036c0056c000e9b000534000a640054c000e0a000412000b5c001ad800f5a0006b2002d6089c4b800a9422612000086c0070c1130d5225936000834001489124db0005b4000b648906c111c9b00153000383800106800291222a364444608864d80029a000532002a608828d80031a000632440460 12 4095 5 31 11 2047 23 8388607
def cc_45_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x84008400810681007e067e00778d770176817680681d6800670267005b185983598059015900590058814c98264d2581179c170106a106010483048004010008 0x8fead11f95823e82e0038588da0a800e14001c9c00093400507800e0e23d81a0028300078bc003174005a6c793450012920025040042b00085500108c00e1160d82200081e001024002d11a49a047745a8ec8acd30d78005ad000b567486a400ed3801da6c6f23d0054731d48d40151880193d0012720064d40049880384a007092dcc11801c2080083d00707400e0e401c1c37303600106a00e0c401c0f0038120016a0d24d01a622f000c5a0018ace9114a399ad47235600769c00ed3638926802a498da48a00a90400ca680094900328a0025040042680384900108a00e10401c1c80383100703c00e0480049c00193400707000316000528002b5e0016b4002d58015a946f34e8dc6951b4d1a361a146b25a8d44ac00e8f801d1e80193d0012720064d40049880083d0070720020d401c1880382900704200e07801c0948f45f91c8b723515e44229c8735f90c6b7214d5e421a9c8234f9006971f0d1e3d1a1803a5f0014b600e95c00529803a4f00149600e91c00521803a3f00147600e8dc0051980095f8f02bc002574004ab8009550072a600e548004a780394b00729400251db90a300394300127e00e4ec0049b80393300125e00e4b80049580092700124600e4880042b8008560010aa00e13e3a02700384b00709400e11e3802300384300708400e0fc0141f00383b00707400e0de3481b0038330050640020bc0041700382b00305400e09c00c1300082300104400e07c01c0f00381d001698e9117801e2d003c566988a5184d6a2f1ab000b4600168b10493401524c672450054831148e61f11880094d001292002514004a080093d00126a002134004248008450010820020f40041a80081e001024002d023022d45d4566986bc00ed6801dab3a435200169c002d3622124c3d24189047a00a8e63291a802a3100129a0025140049e80093900126a0024c400426bbc04a00108c0021140041ebbc03a0010720020d80041a800834001062002078004090008348c68d800213001c20000b448c28d918118001db6000b680016c800ed8001c1c000834 16 65535 7 127 11 2047 23 8388607
def cc_45_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00138127004e00960d2c02540ca8093051622280c5008a010818e659b032e104a24940128025004a007440e01141018202c08580050c0a000420001 0x16b927cd624f1aa000b500056b1270d500052e002a589364a80029400042e000b5092e4a00031724ca2c4984540018a000a9624b12a00084c00708000b1524a1364932640014b800a9624912a000a500018be00f1780062ecb935f9706b72dcd5e591a9800b4f00169a002d2e571a4800b4795468a002d0c005a0ca925f9504b729c95e52929800a4f00149a00292c01524800a4794048a00290c00520c9d23f9344772548de4891980095f0012b600255c004a980094f00129a00252c004a480094700128a00250c004a080093f0012760024dc0049980092f00125600249c0049180085b8f00b40021640042b8008560010a60021440042380084600108a0020fc0041d8008370010660020bc0041580082700104600207c0040f00081b00102e00204c0040900095c0072a116815001ca40009448ee0b91cc1500042600384800108800e1024622800096c0072c00021b001c340008640070c11d81323902248c564916691228d10005244892440072900025123182244b0540072700024d00142646b04400107800e0e00041a0028300012d800e580004360038680010c800a1800141e46a0348a406800e520004a246f04c00709120c11001c2000283c0070712040d001418000844 15 32767 7 127 11 2047 23 8388607
def cc_45_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xf203e403b82681e829cf421e40bb827700ee01dc03b806a1ad401a01340050309e05341268033345620a80940228003e247c00e821c02380000e0000 0x2d225ea2a002a380012700020d26122f4c145a9808ad2fd14a5f1af4bc35200169c002d3401526801a4900548a0069040151c802a3100129a002524004a28009410012720024c40049680092500109a0021240042280084100107a0020d40040f0008129c28bf37d16e6da2bcd64530056be00ad6c015ab802b5300569e00ad2c015a3802b430014be00296c0052b800a5300149e00292c00523800a4300147e0028f40051d800a3a00146e00a8d80051a80095f9a02bc00256c004ad0009579962ac00254c004a900094f98629c00252c004a500094797628c00250c004a100093f00327c0024f40049780092e00125a00217c0042d8008570010a600213c004258008470010860020fc0041d8008370010660020bc0041700082b00105200209c004118008220010421e40800040f80081d0010360020640040b8008150010260020440062e003c580078a8003142589ac4ad354007090002112191aa43446c96c6a12d91925822c4ac4540016b800ed6001daa000b5096a4712d08d00049c4b31340070700020d1a4a2a000b449628bd2c114801daf3a535a6966ac00ed48005a7000b4d93e47a00a8e65791a802a3100127a0024e40049a80093100109a0021140041e80083900106a0020c40040f0008120016b8d251500041a3a545d0078b2d2d15401e28800b5e0016bb2b4d3a561a14ab25d0054b32609540152880095d0012b2002554004a880085d0010b200215400428c7904a00108c0020f40041a80081e00102400317001e2c002c540018a000a9625112a0038480010890a0952152364a625094c6c800ad62509aa000a5c0054b000e9500052800382800104925c9100051a000b5c0058ba00f1640162a803c519486bb27cd664c1aaca33510014bc002976511274a12429384752588d8004ae8009590012aa002544004968009250010ba0021640042a80085100105a0020940040f000812 15 32767 7 127 11 2047 23 8388607
def cc_45_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00cf0a70524a910c70e3431437a83d01d88ec07603a09638ae1541a9853c863e3101690b405a02d0158894c13c09004040ca003 0x850109bc2a82100826d1a00830109b28a1374db0015b0001a6c0014c13705b0004b44c01640012c0208080408084da15c97a2a82000803f8102872340032681f80426cab2002b489b068800292000d224d416c9982c93245725e0aa4c414c00129135c510004a00038480010881e80826922a000b540012700020d0006284d23400018bc0031766a9accd435198469b34cd26689a2cc43410054b200a94401526801a4900548a006904004ac80095100129a002524004a28009410010ba0021540042680084900108a0021040040f0008120018a800a8e14391a0019340016b92f51500151c0009380010680031780062eccf35d98e6b3300d56671a8ccd34999868200a97400d2c802a550034a200a9240152080095d0012b2002554004a88009490012820024b40049280085d0010b20021540042880084d00108a002078004094c64540016880024e00041a000b5098c6800068e14391a00093800326800e0e00041a4ca45e9928a5320d7a639ad4c53569886a4002d38005a6802a4900548200a8f400d1c802a35003462002524004a080093d0012720024d40049880084d00108a0020f40041c80083500106200207800409000b4497a680006940004a800085c0070a000a8e14391a001934 13 8191 5 31 11 2047 23 8388607
def cc_45_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x8700791c7900778377807701768174847480669c66806680660166006600660062874cac4c804c804c014b814b804b804b01478731ac07550700038703800007 0x162f002c5da066bb3ecd5400d2f000a59a044a400294400528001a4e00349340490800d20d002409fe4740068d800caf0009599fc2a400254400c9700192d0070b200e14400c1700182200303c006048005280009500070a00068c001526002a3e00547a00607800c094fc45a9f68ac00ad38015a6cfa25a0034ac00693800524cf924200148200290000d1f001a399f04640068c67b91800194e0012933d8508004a080192e00325a00e12401c2080182e00304400607800c094f13409e28a80028e27811a0029389de2680020e000c1a4f434f9e66973c8d1e771a1800a4f00149600291c00521800a3f0014760028dc0051980294f00529600a51c014a180293f00527600a4dc0149980092f0012560024a80049380092600124600213c004258008470010860020fc0041d8008370010660020bc0041580082900104e00208c0041080081f00103600205c00409ce93409ce06939cd1274a2a002a389d04680024e000c9a0038389cc0693b0d3e759a5cea3479ca68600a93c01525802a4700548600a8fc0151d802a3700546600653c004a58019470012860064fc0049d8019370012660064bc00c9700092b00324e00248c0149100384f00709600e11c01c2180383f00707600e0dc01c1980082f00105600a09c0141180081f00103c00606c00c0b8008130010254bd17e9622dd2a457a4a8a6006d7c00daf001b5ba3e6b4006d5c00dab001b53a2e6a4006d3c00da7001b4ba1c694006d1c00da3001b43a0868400a97c0152d802a5a0054af3f495801529802a4f00549600a92801523cf52460054860028fc0051f000a3d0032be00256c00cab80095300329e00252c00ca380094300327e0064f800c9e80192f00325c0024ac004948009230052440024840042f80385b0010ae00e14c0042780384b00108e00e10c0041f80183e00107b3b40f000c1d80183900106e0020d400c198018320070633900c00041780282b00705200209c0141180282100103e0060780040d80081700102600604a610ae0009589c42a8002542650a64be14410e0413545b2668b24c714c001291380510004a0086020 16 65535 7 127 11 2047 23 8388607
def cc_45_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x80020007d0df407d01ec27a056a05905640560d484520144150053c13370cc03300c033000bc12f00b422718981068018005041010010000 0xa3a68946895000d22001c50a346a0006d528f22cd1c4510056ba00ad6a809ab002b55a006a800697800d2ed1b24ea1e49546491a83121002a3e00547a0028e80051b51823500146800a8c800cae80195500325a0024a400c9280092100105a00e0a40041280382100303c00604800d22515344a244b00065100152400094800709000211289228001b5c00146945917a8a229002b5a9fe6ac00ad34015a2d1325ea224b544095a87929001a4600348a00a8f80051d000a3600546400653400ca280192d0012520064940049080082d00705200209401c1080181e003025430d128412a001a44001468006d42841a0002a3c0014680024a000c92003828001048006d1286a2f50b45200569a00ad2a7c1a3002b459ee68942897a8492d507256a0c4a400693800d26802a3e00547a0028e80051b50523500146800a8c800ca680194500325a0024a400c9280092100105a00e0a40041280382100303c00604800d20002a5c00549c00a93400c0f001812 14 16383 6 63 11 2047 23 8388607
def cc_45_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xad00ad00a98792ae66d86484628462015e875e805e01588b334b330032812d8a2d802d01280a27022289228020841e841b0712911201120010830e840e01001c 0x29fa2a002a38a7c4694f44e00049a000838003069508d3ea09a5d40347a7868600a93c01525802a4700548600a8fc0151d802a3700546600253c004a58009470012860024fc0049d8009370012660024bc0049580092900124e00248c0049080084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103c00206c0040c80081700102600204800408d7d45faf48b75e115eb9a29802b5f0056b600ad68015abd703560056a600ad3c015a5802b4a00568f5b0d18015a1801a5facc4bc00696c00d2d001a57abc4ac00694c00d29001a4faaa49c00692c00d25001a47a9648c00690c00d21000a3f00147c0028f400caf80095b0032ae00254c00ca780094b00328e00250c0049d80293a0012720064dc00c9b00093300126200649c00c930019250010be00e16c0042b80385300109e00e12c0042380384300107e00a0ec01c1c80083700506600a0c40041780082d0030560060a801c14d4302800104e00609800412d3b0240030460060840040f80181e0010360060640040b8008130030245340444400800295c0012b000a550004a800294c00129000a510004a0001954a6a8a14dcdb0015b000296c0012d000a590004b000193ca6aac800ad229a1a2000a4800348800a530004a400294400128000e1200042253945fa708b74d915e99a29802b5f0056b600ad5c015a9802b4f00569600ad1c015a1800a5f0014b600295c00529800a4f00149600291c00521800a3f00547c0028f40051b800a350014660028c8004af80295e0012b6002568004ab8029560012a6002548004a780294e001296002528004a38029460012860025080049b80193600126a0024bc0049700092d0010be00216c0042b80085300109e00212c0042380084300107e0020ec0041b80083300105e0020b8004158008270010460020880040f80081d0010360020640040b80081500102600204400520001b5ca626b0006d52879a8516348a1a68000a9629812a4f403c9d80600028c2921b451e3600036994b8d2000da25093400054914b49127981e4eb030a528a00028d294228001b6ca226d0006d92959b0002a689f64c93c80f275018512358a526a13c40f274818002a300012400020b001c10523258a3a4a145492286120000a309de0593a0082942b2522368a386c1450d62859a8001b4ca4e690006d12831a0002a48a4c48800252000ca20038480010893b80f272818001a44a4668944896000ca2002a3800127000e0e00041a001c58a488b3489144015ae802b550056953e8d1800d2b001a55a4249d44492a9012350924200547c0028e80051b002a320032ba00655400c9680092900324a0024840041680382900104a00e08400c0f001812 16 65535 7 127 11 2047 23 8388607
def cc_45_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x88721c1860614184061008401f477c0575f5c057005b05507540150052094805104d5c3500d40320cc803200c802b1c06a01000400004000 0x38bc007176b29aed5a359aa46ab590d46b19a6d613450054ba0029640152a800a5100549200a9040151d55f2360032ba00256400caa80095100329a0065140042e8038590010aa00e14400c0f001812003689560d0000da4000a38ab08a80028e14391a00093800326800e0e00041a000a4caba8b557115aad9af55a35aab26ad55cd4800da7001b4d00549400a926ab123002a4100547a00a8e80051c800a38aac46c00a8d40051880194d00328a0064f40049c8019350012620020f401c1c80083500706200607800c09000a480032b953d15000da254d25450e4680024e001c1c0008340036a153cd02a69a055445eaa68b554915aa8a2955035aa9c6ac006d3800da6802a5aa984ac00a93400524802a4500148200a8e40151880194d001292006514004a080193d00326a00213401c2480084500708200607800c095473400032b8002542a3a2a002a38a8c4680024e000c9a003838a8a069528d3ea49a5d48347a8868600a93c01525802a4700548600a8fc0151d802a3700546600653c004a58019470012860064fc0049d8019370012660064bc0049580192700124600e13c01c2580384700708600e0fc01c1d80383700706600a0bc0141580082700104600207c0040f00181b00302e00204c0040953f340 14 16383 6 63 11 2047 23 8388607
def cc_45_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xa904f2e7433a0925c80a020f65781bb85c4cc6e620b0852ae9214522204b6e5812b09504a805210af85000ce0600300088040001 0x2b58afe6a95ac9b2b193255425c0034b15f895000d2854a028a840482780404e808002b48af8689574972a812a55a24c0034915ec91000d20549028a820482700400052c09b010aee8a000ada2b71b257926c0034d154899000d3056a25cac24a9570932a712200196c0012c15200a2a001209a010ab04995d4912a381453f0241320215180a29f01209801012e0215d51514391a0009380070700020d04b0085775640056915d8d12ab926001a48ae8488006900004a4001944007090002112a201453c02412602024804048808002c5e0058bb5c8d76b71aad7125e0034bb59c93800d21001a3aa9846c002564004a880192600324a00e16401c2880182a00304c00607800c0c80181229e022240040478084de25c0012a000e1404700808d010ade8b55b9158015a7002b4d0034b557c95ab6927001a4daac47c0068c8004a480094100324c00649401c2480384100305400609800c0f00181900302453804446008001c54ab0680006d70005ae001c5e0038bb5acd76b51aad5434dad26935a0d16ab9a0802a5a0054b359c95801528802a4d0054940029240052456724600548a00290400cae80195500329a00252400ca280094100109a00e1240042280384100303c00604ab122a001b54ac0488a1c8d00049c003838001068007142b11a0560250 13 8191 5 31 11 2047 23 8388607
def cc_45_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xef01de03b80f700ee01ce1ef555e80bc037012d815a81b5016a02c02d7028a491402280448189011202083c10082010401ec3bd807a02a0a80678001 0x166cd02cda2a002a38b344680024e000c9a003838001069678d3ece9a5d9c347b3268600a93c01525802a4700548600a8fc0151d802a3700346600253c004a58009470012860024fc0049d8009370012660024bc0049580092700124600213c004258008470010860020fc0041d8008370010660020bc0041580082700104600207c0040f00081b00102e00204c00409000a340036a00025400042e003850b226a80028d00052458535cb246a0002942c892000195c0014700064d2cb9af59635ab2a6ad650d4800da7002b4a00568c006d0ac992f002a5ab204ac00a94ac7927002a4a9f248c00a9080051f000a3d00127a0024e40049a80093100125a0024a40049280092100107a0020e40041a80083100105a0020a40041280082100103c00204ac51a058a454b1247000a8d00049c0019340070700020d2c29ae001b50b06480006570004a800085c0070a160cd52c69a7d8c34bb1668f620d0ec3927d8624bb0848f60890c00d1f802a3b9f246f4148cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081e00103600205c00409800812b708bf6dd16edaa2bdb2453b606be00ad6ed61ab802b53b5669e00ad2ed51a3802b430014be00296c0052b800a5300149e00293400525800a4a00148f6a091800522800a3f0014760028dc0051980095fb482bc00256c004ad000957b3e2ac00254c004a900094f00329c0025340049f80293e00127b6604f00049d80093a00126f6384d80049ad811340012660024c80049780092e00125a00217c0042d8008570010a600213c004258008470010860020fc0041d8008370010660020bc0041700082b00104e00208c0041100081f00103a00206c0040c80081700102a00204c0040889f010 15 32767 7 127 11 2047 23 8388607
def cc_45_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x898089808607712a48d148804703420a420040043f023e02368f360133063281318231012c0a2808260426001e8f1e801d031d00101a0f810e030e000e00001c 0x16f91500151c5bd2340012700064d001c1c000834b8269f700d2edf9a3dbc34300549e00a92c01523802a4300547e00a8ec0151b802a3300329e00252c00ca380094300327e0024ec00c9b80093300325e0024ac00c9380092300709e00e12c01c2380384300107e0020ec01c1b80383300505e00a0ac0141380282300103e00207800c0d80181700102600204800e2f801c5e0038b776d16800e2b801c560038a776114aea9afdd335bba06af730d4c005a7800b4e00169a00a97c0152d802a570054a600693c01526801a4b00349200691c00d22801a4300548200a8fc0151d802a3700546600657c004addc915a0032ae006558004a980194f00329c00653400c9f80193e0012760024e400499da81320012620064bc0049580192700124600217c01c2d8008570070a600213c00c2700084db8409800612c00c2480084700108a00610c00c21003841b760800020fc01c1d8008370070660020bc0141580082700504600207c00c0f00081b00102e00204c00c095b9154b3c2796344d000524001a44b4e2d968c59000ca6000948003288002502ce89e58c134b688a16d85b2ce09e58b134b362796284d00149e002934b68ac800ad22d99a2000a480034896985b2d10b200194c001290006510004a059913cb1026800e12000422000a48b2e2b8002562d88aa00095000527964c4d2c289a001944b24268002942d7a365ae4600034d8002982d68b6000968b2a2c80025800149e59013400149000691000ca60009480032880025000149e58f13400568000a5700149e4f913400169c002d34004ad5a015600329c002536d48a600193e00127a0024b40049280084e0030840020f40041ab494540016a80020d00062f000c5db4e6b3698d45a61a6801b4969668a006d06cb926802a49b4a48a00a904004ac80095100129a002524004a28009410010ba0021540042680084900108a0021040040f0008120016b8d251500049c0008340018bc003175a61ae801b596966aa006d46d19a4da2341b424ba00a966ca92a802a510012ba002564004aa8009510012920025040049d5a01360010ba0021640042a80085100109a0021140040f000812 16 65535 7 127 11 2047 23 8388607
def cc_45_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f81819c5b4d4e1a4d024b0439a339803901340a3381310530022f812a0b290227832682218a210120811a8c1a801a801a011a001a00168701aa018001800003 0x148178cd7af11ad5e1356bc06a400ad3800da5001b4600568400a96aef92b002a4abbc48c0028f80051e80093d0012720024d4004988009290012420020f40041c8008350010620020a40041080081e00102580917f00a2de00457bfa8a77ecd7c015addf73570056a77d8d3c015a5df534700568600297c0052d800a5a0014af7cc95800529800a4fbe249c00293400523800a450014860029080051f800a3b00146e0028cc004afdea15e0012b6002568004abde41560012a6002548004a380194600128a0024fc0149f00093b0012740024deee89b0009330012640024bc0049700092d0010be00216c0042b80085300109e00212c0042380084300107e0020ec0041b80083300105e0020b8004158008270010460020880040f80081d0010360020640040b800815001026002046eba2edd24550036ac006d55d21a7000b4a00168ce94d080152c802a5100547a00a8e40151a802a310032ba00655400c9e80093900326a0024c40041e80383900106a00e0c400c0f00181200547800649001524801a4100303c00604aeb22edd14550036bc006d75d29a7000b4a00168ce90d080152c802a5100547a00a8e80151c802a38bb446c00a8d6ec91a002a310032bb72c56800cab00195500327b72c4e80049c80193600326a0064d00049880083d0070720020d401c1880181e003024002d52eba345d64600038b800316000e2a000c500012b0006552e40265c1040003269750d7000c9e000930b8e0b9700140005ae34934c6926800071b000634001c640018c1749162e8a285cf3500032d8002582e30265bf040b8a0996f81000049800083c007061710132de8205cf464b9c6b800a8e2e691a00093800326970c172de0280038380010680064d000526001c5eb968a4002d38005a68019560012aa006538004a6dca13e00126400213800c215c5240b8a6a800293001d22002928b882480020a000c12000b4f001696002d1c005a1dc824fb8e49771891ee1921800a3f0014760028dc0051980294f00529600a51c014a180093f0012760024dc0049980292f00525600a49c0149180084f00109600211c0042180083f0010760020e40041b8008330010620020bc0041580082700104600207c0040d8008170010276f8d0000cae000950 16 65535 7 127 11 2047 23 8388607
def cc_45_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b020c88301ec87a05e807a01c0a6f05989650564c590138b4d053014b052c04b01281259494023088c0230088106700c303000810104001 0x17fd590015a45fe344001490006912ea0a200384800108800296000d2a5ee16cbcc2c978c570004ac5fc1540012a0006512fd2365f9460bf02d80025a2f08b2000960bda2b97945500149e5df13400528800ad0000d2e000a500032b800256000caa0009500052797784d000c9a000c5e0018ba006d66fa1a880195e0012bb7ac538004a100193600126a00217800c29001b5abe46ac002d38005a680194600128a0064d80049ada91340030740020d80062a3493400018a8002d700062f000c5dbe06bb7bcd5400da6ba534900368ae90d06f712eded255bc649a00a926f6122802a410012b4002566f58ab00095100129a002528004a4800948bd628c002514004a08008590010a200213401c250008490070900021180042280084400108200207800409000c506926800031400062f000c5d0036bae94d6400daaba4351bd269b7a0d16f392e802a59bc24aa00a946f3126de52450012ba002564004aa8009510012920025040042e8008590010aa0021440042480084100103c002048004a4003848001088006d700051a000a50 14 16383 6 63 11 2047 23 8388607
def cc_45_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b828984820f820082008083739a730173007183639c6380638063016300630063005f874aaa4a804a804a014a004a004a00468731aa0a4f0608048300090000 0x610048c10089868d730b1aa60f038c0c0698795930ca36615464003698002d20005a2001b400054718748d00049c001934c1a09181411001c1c0008346928a8002d530d11a001c5e0038bb86cd670c9a8b4c34d001692d2cd14005a0802a5d0054aa00a93401524802a4500548200657400caa80194d001292006514004a080084d00709200211401c2080181e003024002d71a4a2a61623400326800717800e2eb4c35d0016b2d2cd54005a8e17349c2a68200a9740152c802a550054a200a9340152280195d0012b2006554004a880194d00328b7c84e800c9b00085d0070b200215401c2880181e003025840d030822a002a38c1e4680024e000c9a000838c1c06984cd3f091a5e11347c1a68600a93c01525802a4700548600a8fc0151d802a3700546600653c004a58019470012860064fc0049d8019370012660064bc0049580192700124600e13c01c2580384700708600e0fc01c1d80083700106600a0bc0141580282700504600207c0040f00181b00302e00204c00409608340c108a981c8f00051a002928c0c2480020a000c1260b34fc14697824d1f029a1800a4f00149600291c00521800a3f0014760028dc0051980294f00529600a51c014a180293f00527600a4dc0149980092f00125600249c0049180084f00109600211c0042180083f0010760020dc0041980082f0010560020a40041380082300104200207c0040d80081700102788517f1022de1f457c388a6006d7f0c1af001b5b0036b4006d5f0a1ab001b530036a4002d3c005a7000b4d0054be00a96c0152b802a5300549e00a92c01523802a4300347e0068f400d1d802a3900346e00a8d400d19801a310032be00256c00cab8009530012977c4528004a480194700328c00250c004a080193700326c0064d400c9780092b00324e00248c0042f80385b0010ae00e14c0042780384b00108e00e10c0041f80083d0030760060e801c1ce0c03800106e0060d80041ae040340030660060c40041780282b00104e00a08c0040f80181e00103600205c004098018120014b0006952f80b65e91640032b800256000caa000950003498002902e70a25ff4500034d800298000cb60009680032c8002582f78ae5e8154 16 65535 7 127 11 2047 23 8388607
def cc_45_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe03fc03f807b87cd559a03300e404c605880b0c0e180c3017c166924d009a0132066404c80920f240248049008b0f1602280b02a119e1c0c1050004 0x18f4d031ea2a002a38c784680024e000c9a003838001069900d3f1f9a5e3e347c7668600a93c01525802a4700348600a8fc0151d802a3700546600253c004a58009470012860024fc0049d8009370012660024bc0049580092700124600213c004258008470010860020fc0041d8008370010660020bc0041580082700104600207c0040f00081b00102e00204c00409000a340038a000250000426003840c646880028d00052400194400147189d16319a28000a40c6446000653000daf002b5a0056ac006d4b1c9a763834ac6e68d8d8d0b1a92f002a5aa044ac00a94b1a127002a4ac6248c00a9080051f000a3d00127a0024e40049a80093100125a0024a40049280092100107a0020e40041a80083100105a0020a40041280082100103c00204b161a062c454c5647000a8d00049c0019340070700020d313a2c001c50c4a460006530004a000084c007081894d13179a7e2e34bc5a68f8a8d0c00d27802a4ba0448f46090f1491fe2823bc4c46f8908cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081e00103600205c00409800812cb68bf96516f2ba2be54453ca66be00ad6f291ab802b53ca069e00ad2f261a3802b430014be0029740052d800a5a0014af9289580052a800a4f00149600291c00521800a3f0014760028dc0051980095f0032bc002574004a7e4614e001296002528004a3e411460012860025080049f80293e00127b8e84f00049d80093a00126f8c04d80049ae231340012660024c80049780092e00125a00217c0042d8008570010a600213c004258008470010860020fc0041d8008370010660020bc0041700082b00104e00208c0041100081f00103a00206c0040c80081700102a00204c00408db6354c2607182c0d30da36617464003698002d20005a2001b400012700064d30902460a044c3c8a16e4db30881c609034 15 32767 7 127 11 2047 23 8388607
def cc_45_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x8607712a48d1438a43804203420040043f023e02368f3288308430012d062c812b822b01260a26001e8f1e801d031d00101a0f810e030e000e00001c00000000 0x19811500151c65f2340012700064d001c1c000834cc669f988d2f309a3e5e34300549e00a92c01523802a4300547e00a8ec0151b802a3300329e00252c00ca380094300327e0024ec00c9b80093300325e0024ac00c9380092300109e00212c01c2380384300707e00e0ec01c1b80383300505e00a0ac0141380282300103e00207800c0d8018170010260020480062f800c5e0018ba006d7f3d1ae801b5b0036b2006d5c00daa801b53cee6a39d4d3f391a5e6f347cd668600697c0152e801a5b0034b200695c00d2a801a530054a200a93c01525802a4700548600a8fc0151d802a3700546600657c00caf00195d00329e006538004a5800949001287928508004a080193f0012777cc4e800c9b8019360012660064bc0049580192700124600217c00c2f00085dcc80b800616c00c2c8008570010aa00614c00c29003851cba0a000213c01c258008470070860020fc01c1d8008370070660020bc0141580082700504600207c00c0f00081b00102e00204c00c09000a580034a8006570004ac0019540012a1924533228a264013cc5e2699685131f89e62e134cac8a19605b31f09e62d134c7a2798b04d00149e002934cacac800ad232a9a2000a48003489920573220aa00194c001290006510004a063b13cc5426800e12000422000a580034a8006570004ac0019540012a000a4f31a89a002b500052d800a4f28109a000a38c72298002523288a20009400052798d04d31389a001944c6626800290327ab464e5600034b8002943268ae000958c6e2a80025400149e6311340018bc00317400caf00095dc962b8006538004a680093ac8426c0024b40049280085e0030a400213400422b494540016880020d324a2f6484520036bce94d69a59ab001b5200169c002d371c91e802a39c8e46a00a8c4004a480094100127a0024e40049a80093100109a0021140041e80083900106a0020c40040f000812001690d251500049c0008340038bce95169a5a2b001c52c8a6bd910d48005a7000b4dc8649a00a9271b922802a410012b5908558004a680094900128a0025040049c80093100109a0021240042280084100107a0020d40040f000812 16 65535 7 127 11 2047 23 8388607
def cc_45_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x890188817a9c544d471a4602440432a332012f852f802f012a0a29022881230b220220831f821a8a1a801a801a011a001a00168701aa01800180000300000000 0x294000520002b5e0036b4006d58015a968234ed02695a00d1b3f9a1002a5acfc4ac00a92b3e923000a3e00147a0024f40049c8009350012620024a40049080083d0010720020d4004188008290010420020780040969e45fd3a8b7a7115f4ca29e9835f0056b7a5cd5c015a9e9534f005697a44d1c015a1800a5fd1e4bc0029740052b800a550014a600294800527800a4b00149400291ee4923000a4300147e0028ec0051b800a330012ae006558004aa80094fd1229c00252c004a5000947d0628c00250c004a100093f00527c0024ec0049d000937cf826c0024cc0049900092f00125c0024b40042f80085b0010ae00214c0042780084b00108e00210c0041f80083b00106e0020cc0041780082e00105600209c0041180082200103e0020740040d80081900102e002054004098008117488bc0031680062b34c452ce86b59c4d5800da3001b4500549a00a92401522802a4100547200a8c400ca680094900328a00250400c9e80193500109a00e1240042280384100303c0060480151e0019240054720068c400c0f001812ce68b59c1159a61af000b5a0016ace90d4800da7001b4d00549200a9040151e802a3a00547200a8e33c91b002a35cf046800a8c400ca6df414a00328c00651400c9edf413a0012720064d800c9a8019340012620020f401c1c80083500706200607800c09001934cec8d8006530004a066a06ccc60c0002d133a2366734600016d8006da000db2000b600012700064d3348366620600016b8d24d31a49a0001d6c001ad0007590006b067135cce06a19b8d0000cb6000960cd00b99841433382666004000128000213001c2066605ccbe0a19b9153369b6002a38cd84680024e000c9a66506ccbc0c000e0e00041a667230cce68800297001d2a002928ccc2480020a000c12000b4f001696002d1c005a1800a4f00149600291c00521e6a23fcd24779a08df3291980094f00129600251c004a180293f00527600a4dc0149980292f00525600a49c0149180084f001096002124004238008430010820020fc0041d8008370010660020bc0041580082700104600207c0040d800817001027980d0000cae000950 16 65535 7 127 11 2047 23 8388607
def cc_45_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d0e1487c25f007c01d087305a896a01888610584061015ca570130b4b052814905240490092524008822200880210415c020c0800104001 0x34b8002943368aa000a48003489a38573440aa00194c001290006510004a069b4500034d800298000cb60009680032c8002583468a6687144d36ac800ad234d1a2000a480034899d851001c240008440052a800ad4000d36000a600032d80025a000cb20009600052799f84d000524001a44d182b9a14553410a6000948d2c28800250000ca2694568d26ac1a48570004ac6801540012a1a2c533420a200293ccfa2680031780062e801b4dd2068a006558004aa80194600128b92c51000c25000846001688d24d00005a268e45ad1a8acd30d7800dad001b567486a4002d38005a6e8c24dd1648ba088f40151ce8a235005462002528004a4dca1460012820024f40049d0009390012717284d80049a8009310010920021040041e80383a00107200e0e00041b0008350010680020c40040f0008120016a0d24d00005a034c45e0038b4007159d222968835ad0e6ac002d38005a6e8624d005493a0091401520e8523dd0846a002534004a48009450012820024e40049880084d00109200211400420800839001062002078004090009380070700020d000e2c000a34 14 16383 6 63 11 2047 23 8388607
def cc_45_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b4b860a8483828481827f84780f780078007683699a690169006783599c598059805901590059005900558740aa4080408040014000400040003c8727aa004f 0x6e845fdca8b7b8d15f6ea29802b5f0056b600ad5c015a9802b4f00569a00ad2c015a5002b47dac68c00ad140152fed025e0054b600a9680152bec52560054a600a94801527ebf24e00549a00a8fc0151f002a3d0052be00a56c014ab80295300529e00a52c014a380294300527e00a4ec0149b80293300525e0064b40149580092900524e006494014918009219220bf1e816e1b82bc1c0537bc09eef412dba823b5704300507e00a0ec0141b80283300505e0020b40141580382900504e0020940141180282100503e00a0780140d80281700502600a04800e2e000c580018a80071435b9ac6b33540012900065135782c6a7054cb06a9ab81635302a65a46cd746a1ab4123528226ac048d48089ad8d23591a26ab048d44089ae91935aa2c6b14540036b8002d60005aa001b50005471ae48d00049c001934d520b1a8415001c1c0008346928a8002d135b11a6b745ed6a8a4002d79d29ad34b3560016a4006d3800da6802a4d00548a00a8f40151c802a3500546200653400ca280193d0012720064d40049880083d0070720020d401c1880181e003024002d71a4a2a6b2234003268e951740062cb4b4550018a2006d7800daeeb334ed6268400a9740152c802a550054a200a8f40151a80195d0012b2006554004a8e9014a00328c0064f400c9a80085d0070b200215401c2880181e003025ab0d035622a002a38d564680024e000c9a000838d54069abcd3f571a5ead347d5268600a93c01525802a4700548600a8fc0151d802a3700546600653c004a58019470012860064fc0049d8019370012660064bc0049580192700124600e13c01c2580084700108600e0fc01c1d80383700706600a0bc0141580282700504600207c0040f00181b00302e00204c004096a4240d486a9a8c93000522002928d442480020a000c12000b4f001696002d1c005a1ea724fd4c497a9491f50921800a3f0014760028dc0051980294f00529600a51c014a180093f0012760024dc0049980292f00525600a49c0149180084f00109600211c0042180083f0010760020e40041b8008330010620020bc0041580082700104600207c0040d80081700102600317c0062f000c5dd7a6bfaf0d6f5d9abeb835300369e006d3400da5eb434900368fac0d1400da1801b410054be00a96c0152b802a5300349e00693400d25802a4900348e00a91400d21801a4100547e00a8ec0151b802a330012b7a3c568004ac8019570032ac00254c004a880194700328c00651400c9f80093b00326e0024cc00c9780092b00324e00248c0042f80385b0010ae00e14c0042780084d00309600612801c24ea804800108e00611800422ea00440030860061040041f80383b00106e00e0cc0041780282b00104e00a08c0040f80181e00103600205c00409801812 16 65535 7 127 11 2047 23 8388607
def cc_45_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x911c1ba0c1041810be91f40f62689b401a00d0064232012388c2450a2050c27c53e01f00f807823a10e787003801c00b94582016 0xdb4489b4c573660aa6e2564db26a800ad23709a26d226cd964c9b04930015246cf244005481b80520014a26df048dbc089b24913640a26c7254d94469b6c4e36d01a00281e005025b70d7b6c9a9002b4e00569a00a96b6312b6d824e00549bb5c9336011f002a3d00527200a4c400c968019257be07addc0d40140f0028126928a8002d536a09c6d30340058bc00b1776a9aced235169869bb44d25a59a2ec13410054b200a94401526802a4900548a00a904014ac80295100329a00252400ca28009419280bb0e81540042680384900108a00e1040140f002812d94488a1c8d0005ae6c9234d90268d2515363922002a38d9a271b300d3648946c8024d944a1b1c9000162f002c5d6986bbb0cd65a59aaecf351d9c693b2cd040152e802a590054aa00a94401524802a41005475b188d800cae8009590032aa002544014a48029410010ba00e1640042a80385192609b0e01140140f00281250e4680024e000c9a003838001068002933621af6c335ad846adb04d48015a7002b4d00549400a92760123002a41d8046c00a8d400c9e80093900326a0024c40041e80383900106a00e0c40140f002812 13 8191 5 31 11 2047 23 8388607
def cc_45_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xb701661268ccb04940528021c6c1057b0ef00ddc0b9057200e009b8132896500ca01881af83109e200038107000d020a201400182030006000018000 0x1bfc8fb7f11e9cf01e14a02400b1780162ef0b35edf46b3c38d4b869a8f0c350e1669dc24d27839a1706341e06681c0897b7d12cf01252e004a3bf49400151f002a3d0032ba00655400c9e80193539c03c2900480162e002b4c00549000a901439266ca23c00569c00ad377d12d6f925600549c00a93400526002a3e00547a0064b400c929cd01e14602400a970005280019540052897784d00052c002a549ec46800657000c9e4f913414404000f1737a02c000854dda089bd057001ca80008545e8088ea80d00042e6ee05000109800e103792b46f15600078b8b00d71bc92e00295cde02a0002133760206ee450007281bb413001cac6ec1540010b9d7517fac22f75545bea88b5d4115f9f22b738453e6a8a5cc0d7f971adf2a357e486a600ad3c015a7002b4de3a4be00a96f8b92d70f257df84ac00a94f7d927ef824ed7e49bbec8ff7c11f002a3b00547200a8cf6b119002a310052bfa4456c014abe4c15300529e0065377b8a580094900528e0065177b0a180094100527f7d44ec0149bdaa13300525f5b04b4014958029279ea24a00a48e4a82fc7c05b87e0af07814f7a82780084dde609600e12777823800845dd608600e105f001fbbe03b6f006ed600cc01417b0b02b57c04e00a08d3680f9cb01e00503600a05ca80098a0012db8689ba49537391e002b48dcc689b549b3671326c324c005491b44910015206e2450dc84d9b6cd136a12e6cd254 15 32767 7 127 11 2047 23 8388607
def cc_45_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc5aab40e42bc7782e0bd0780d11a0321640c05801ca342604a1102200384700c11803006004404208000800 0xb50e3e681c8d1a39123071645ce428b1c5515360a28720358e3c6a9c6895001518708244e144a8a1c8d1439a870a340d944a000a9338e22f71b45200569c00ad378d12b002a55e3249c00a9378c11f002a3200329a00651400c9680192500503c00a04800cae0009500010b800e140005ae000b48e2c8d9b0d1a38aa32714460e268b1c49143889b67103600054b000a8e3851206ca23004803c29c049439ae70a34ce14499c209738292770424d3a003c29804b651ae6e724c 11 2047 5 31 11 2047 23 8388607
def cc_45_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8d5c02e01700b21d90298d4039e0ad89680ac256029090127c13819a08c826011e48f007023411a00c041920c00018000000000 0x3a7a2f73945de9c6bdd34d77a612f74b25de942bc00657400cae0009590032abd18548004a8800950adc25b3ec497a202f00085d0010b800e1640042af3f0520070a200e140e900f0a9012e7a6b9cf05439d82873756ce74ac9ce4d7383132002a38e1a469c7d150005aa732254e146a9ccd1779622af1635ee6e6bae94d38015a5002b46748685c889778d92d707256e244abc0c9536091ef1b23a005473cd88db8a11af0c234005463a4c567270a880193d0012720064d400498c7e0598400a20020f401c1c80083500706274407854009000b54e644a9cc8d40005a0734468e668c1c591700162c7154540058a000a9639892a6dc23050e469cbcd737d11e002a300016b8d24d31a49a0000b58e2c8d800b1a38aa32002c60e5a8b1cb1143949a872b26c0054c000a8c36d9186da130e528c9ca0d736c920002a38e1a469c9c4e00149a726038e4a069c7d150005aa70a254 13 8191 6 63 11 2047 23 8388607
def cc_45_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xd53f285c60b180c20b0809e4a701980a30650793024c012023624c032a0ca80240c9001e0c7801e0078012184800c0c3000c003000c00006 0x77745feec8b7dd115fb7229802b5f0056b600ad68015abf6b3560056a600ad3fb39a7002b4d00568e00ad14015a1802b420054bfd8c9780152d802a5a0054afd8095801529802a5200548fd7c91801522802a3f00547c00a8f4014af80295b0052ae00a54c014a780294b00528e00a50c0149f80293d00527600a4dc0149a80293300525e0064b40149580092900524e006494014918009219340bf20016e2102bc220537c209eefc12dbd023b5a04300507e00a0ec0141b80283300505e0020b40141580382900504e0020940141180282100503e00a0780140d80281700502600a04baba34737460e2a8a9c78d539892a000b5ce3e699cc8d70005a675645ee6e8bbd70d1bad9a2f1c25ae164add6891bac92280194d001292006514004a080084d00709200211401c209d501e158025cf4d538512a287234eaead9d3d593ab1ae709264df447800a8c39a22ef2d455e2a6add3cd55d21a7002b4a00568ce94d0b9192ef13255d8647a00a8e79091a802a31d282b393c54400c9e80093900326a0024c6b7896cfc1258fe0b30841440041e80383900106a00e0c4ea00f0ab012e928b1cf1143a1a2c73b450e2c8d9d3d1639d22871136ce564d800a5b3a98b075206cea20c0002d73a48a87430500016b9d20543a1028000c5ce8e2a1d041400062e74505ce800a1d25173a41ae74725c0032b800217001c28003c5ce8a0b8002143a1a2e74235ce824b9d0057001ca800085c 14 16383 7 127 11 2047 23 8388607
def cc_45_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb07d00fa007381e20b2f2e5c047888c0718020c4c180830106020c041807b10f209e4034906802d001a002d8d5a02b2056009c9f39006c0c68e001a 0x3bf8a600394000108800ed300041e77b030ef807800e523bd8a22fc05c001098ce00d3de22ffbb45bf748afed514fda1affb135ef5c6b7ea8d6bd49abfa5356f3a6a7e3cd48015a7802b4e00569be2897c0152df842570054a600a92fb3925002a49df648fbe091801521802a41df646fbe08dbaf91a80295fd2a2b600a55f280a980294fbec29600a51ed58a180293f00327be0c4ec0049c80293700326be084cc0049880292f00525600a49c01491c9d05f9040b711815e12029be204f780096df011dae021f8003f00107bdf80ec01c1cf7d03700106bde80cc01c1880282f618056b0409c01411a6f01f3ac03c00a06c0140b95201315a02400ad63bc1aa76626cec44c9c589700152c74d2540054a1da8d30015a0728244ee68a1dd4db0015b075b26c0054d1c549900153076525cec24a9dcd590015a4772344e5e489dc4520014a2770048ede089b289114391a002c5e0058bbda8d67b69a8f6c25e0054bbd909380152171a23600546a00657400caa80192d00324a00a078014096e7234ed46b5da4d58015a7002b4dd8048c00a917b411b002a35dae4680064f400c9a80281e005024003151a49a0002b5c0058bc00b177b31aef65355e2c69ae94d27ad9a2ba43410054b400a967b212b002a5100549a00a92801524802a48ec848c00a9140152080295d0052aa006534004a480194500128200213401c2480084500708200a07801409000c5069268000a9400162f002c5de9a6bae94d678a9aaba4351ec469bd84d140152e802a590054aa00a94401524802a410032ba00256400caa80095100529a00a514014968029250010ba00e1640042a80385100503c00a04b8b22f73945ae2a8add59148015a7002b4d0054b5c6895b60127002a4dd8047c00a8e401519002a3100329a00252400ca280094100525a00a4940042680384900108a00e1040140f002812 15 32767 7 127 11 2047 23 8388607
def cc_45_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0ba9b81b61ac5ac0a44a409c49c09c09449409408c45b95815805615604684604034004003c228a204165122047002 0x3ce2367a3464f1c6b9b0cd33d091a7a0138005269e7c0e3cf01a000b540016880028f3cc894797124f2a051e48093cc91a0019340070700020d00051e797124f28051e44093ca91a003938f282680020d001d1e792124001051e44093621af79c35dda269de6cd37cd11b714235e184680064f7cc09d000939001271e584d800c9a8019340012620020f7c981d003839007071e400d80041a80083400706276007858009000b440018a9e39163c6a2a78c36cf166c9c58d73619ac74b354d826a1e19150005a26ca2440018a1e18d03c4a36788460eb26d9b0cda38a9b26c1360f0e6b9e14d500152871a23400549800290000ca20af02000149000a910014ae00194cb1e26800e0e00041a2c235c007698f588d3c089c002934efe09000211001c9c77c034 12 4095 5 31 11 2047 23 8388607
def cc_45_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xc63cf72de80b9087004e001c0038007000c635801b0005e048c61140a2013e0c760cec01c822724461084110011e0408681000102020000080000000 0xe2c8bce95169a5a2b756452f8c6bdf0cd48015a7002b4d0054b5efc95801526802a4900548a00a9040151c802a3100329a00252400ca280094100527200a4c40042680384900108a00e105f281eb8603500503c00a04befa2ffdd45bfb68aff5514c015af802b5d0056b600ad68015abfce3560056aa00ad3c015a5802b4700568600a97fe612f002a5d00549ff1c93801525802a4a00548fef891801521802a4200547e00a8f80151e80295f0052b600a55c014a980294f00529600a51c014a180293f00527600a4dc0149980292f00325a00a4ac0049480292700324a00a48c00490ca505f9080b712815e13029be304f782096e1411dae82180283f00507600a0dc0141980282f00105a00a0ac01c1480282700104a00a08c0141080281f00503c00a06c0140b802813005025b90d53d9a367a7464d8269800ad20015a26c3340005471ebc8d3dca286e936cf72ac9ec91b3d32326c334c00569000ad13609a0002a38f42469ee04e00149a7b7038f6c069ec0da3ce1b06c23546928a8002d5360a2f79c45df666b3ec8d45a61a6802b4969668a00ad07c612ef87255e2c49a00a927ac922802a4100329a00252400ca280094100109a00e124004228038413b803c2d004bd21aa000a38f608d9ea1193c41ae6c134cdf4489ebc8d3c322a000b44f58489eb09300051e6c2356f506abb3cd3bd69a6f6a24adf448deac8db9091a80193d0012720064d40049880083d0070720020d401c189db01e166025b10db3d41ac7a3350df2468002d73c31a6000b5c6928a9e888d3d422f6c345d6986ba00ad65a59aa802b51f4e693e98d07a592e802a59e2a4aa00a947c5926f85245ed2475be48d800cae8009590032aa0025440042e8038590010aa00e144ed00f0b2012f486b9e888d3d11aa000a38 15 32767 7 127 11 2047 23 8388607
def cc_45_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0e82e80e42e40e40de3de0d83bcebc0ba1b81b04b00ac287384159658058058050419c161141121085080080042002 0x3ea1b27de244fb48a1f709b3e99aa7ca24cf8a489f48953e48a67c4144fb4ac9f44d90015a47d9344f904b9f0c95360926002a48eac48800a903ec0a4002944fae091f58113e111a7c1134f80489c288d3e989c7d203400503c00a0480162f002c5dfa8693f44d07e812f002a5df9e4b9f3493801526802a3af7e46c00a524014a080192d00324b2981362602280281e005024002d700162f002c5de2c69bb44d27ad9a2ec13410054b400a967e692b002a51f9a48c00a91400ca680094900328a0025040042680384900108a00e1040140f0028126928a8002d13e509c7c9034f968bdf2114b621af3a535a6966adb04d48015a7002b4d00549200a9040151e802a3900546a00a8c4014a480294100327a0024e400c9a8009317cc09ae201140041e80383900106a00e0c40140f002812001691f08913e08a2349454f804a800a8e3e289c7c4034f84251f04093851a07c0240 12 4095 5 31 11 2047 23 8388607
def cc_45_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xb505660aa84d402a7034c06744ce809c0336066c04d0191131a12340400d7b0ae81dc41b8016b0ad601a4133825e12bc017802d835806133c2008008 0xb447ac2447ac350000a507ff46c7fe460002b6c6c3368715364002b607d4250002a387fd234000b5c34934c349340000c586c356c002d68715564002d607fb35c7fa3507f73407f926c002a60002a407d32407d21407f74547f636c7d1250002a3870e2347f51380029347f40387f3034002d6c002c5c002a58002a50002c5e002c5d002b5e002b5d000b5c002b4e002b4d70b23d7f023500193d0019351df01e0b8012002a6c000a6000196400295467e134000a68002a644fe23400196c00193c5021340b7020003d6c7eb0680008647e40547eb16c00396000086430205446a03400085c7e505000085c003850003d6c2c646c7e936c7e836044e26c00296c7e716000085c7e30507e53500039507e405c0039687e316400086c002c5f002c5e002c5d81035f80f35d80d35b7aa35980935773e35580435380235180034f7fc34b7f83477f23437f125f7ef25e7cc25d7f124f7ef24e002a4b002a49002a437ce242002a4178423f002a3b76b23a70f2376fc236002a3300295f00195d7ee15b0009590029570019557ed15300095100294f69714b00294765214300293f5f713b0029375ac13300292f57012d00292b0029274fd1250029237ec05f00085d7ea05b0038597e60570008557e20530038514a704f48504b44d0474270433e703f3c303b38c03735f03300282f30d02b2c402700282327101f1dd01e00281b0028171540130b501270824c002b587e035471625c002a586c4254002a507cb24c7c6244 15 32767 7 127 11 2047 24 16777215
def cc_45_64 : Nat → List (Nat × Nat) := unpackCursorV4 0x928092808e888e808e80880d7b1a7a817a016a9f6a8069035b1c33cf3086219e21011e851d821d801c8218091800180018001683138613010222018100030000 0x821564002b4882034480124481f14800294481e04881d044002c5e002c5d71c34d81b3457cd256002a5581a246002a457cf24400194d00194500281e002812002c5e002c5d74d35d6c33597153556cf3517cd25e002a5d7cd24e002a49002a42002a41002a3a71a23600195d00095900195500095100292d00292500085d00385900085500385100281e002812000b4434934081745a81645634c35e6c335a6c23563a4352002b4e002b4d002a4a002a49718246002a41002a3d002a3a002a39002a38718236002a35002a3100294d00294500193d00093900193500093100083d00383900083500383100281e002812000b50349340002a5034c45e73945a7154563a445281435a813356002b4e002b4d002a4d002a49002a45002a41002a39002a3100194d00094900194500094100293d00293500292d00292500084d00384900084500384100281e00281282645f82445b82245781c453002b5f81935e002b5d002b57002b55002b53002b52002b4f002b4b002b4a002b47717346002b43002a57818256002a55002a4f81524e002a4b002a4a002a47812246002a43002a42002a3f002a3e002a3d00295f00295b00295700295300294f00294b00294700294300293f00293d00293b00293700293500293300292f00192d00292b0009290029270019250029230009214a805f48605b44f0574290533e904f3c704b38e04736304300283f00283b00283700283300282f00082d00282b00382900282700082500282300282100281f00281e00281b0028170028130028126cf46c80e36874e36470b24c002a407022343a445e002c5a002c5634c4527ff35a7fb35674e34671534571624d002a49759245002a4178923d71123500194d0009490019450009415fa1395af13157212d50312500084d0038490008450038413c60393620311e101e0ba01280834480e46c7ad4607153647853547fd23474835c80735074235c8063506c356c71346c74e35c8053507f926c00296c80c16080b06c80a06080835c8071508060507ad46880546474d36c701244002a3870e2346ca3447fe45a7fa45634c35e002b5a002b563a43526c334e7ad34d78824d76d24a7002467102456fd2446c123d76d23a002a3980323671423570c234002a315f91495ae14100193d0009390019350009313c504936104100083d0038390008350038311e001e0b901228723480146c70b24c002a40 16 65535 7 127 11 2047 24 16777215
def cc_45_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xad315212a00d3028c35180228145008805100220044007f12f611d82ba026d0ed609a01b2836500c8057c28a4b110622002440480001200000000000 0x84045e83f452002b5e3a535a34b356002b526c134e79b34d78e24d7202456c323d002a39721235002a3100193d00093900193500093100083d0038390008350038311e501e0bf0126d146c75c34c8383407f0244000b5c3494548372343a545d002c5934b455002c5175c35e71635d83c34e83b34274b25d002a59715255002a5181b24a7f024678d23d71e23500195d00095900195500095100085d0038590008550038511e401e0be01283935c837234837344000a4879b45883845478c36c71635c836234835138002934834038833034002a5c000a500019540bd020000a58002a5400296c00195c6351340038480008442c846c003c5c4a224482f14800294482d05800085400394882a04482d15c003950000854003c5c00084c82904082a04c00395882915430806c00085c403034002c5f002c5e002c5d84c35f84b35b84a35784535384334f75834d84134b83e34983d34783a34583234378f341002a5b81925a002a597f12577ef256002a53002a517f12477ef24681824578a23f002a3b71d237002a3300295f69815b00295765315300294f00194d83114b00094900294700194583014300094100293f5fb13b0029375b013300292f00292b0029270029234a905f48705b45105742b05382e04f00084d82c04b00384982b0470008458280430038413eb03f3c903b39203736503300282f30e02b2c702700282327301f1e201e00281b0028171560130bb01271c35c002b507f6254002b4882534481725c8142546c324c002a48739244002a4082145082336c002b606c226c002a68715264002a6081624c813244 15 32767 7 127 11 2047 24 16777215
def cc_45_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7014e02803d000a0014002643cc8099013202483c9009201240248046067d1e4b607440e011a0434006800d001a001a3430083060502040c0800002 0x85f454002a3828723400393885e13400383885d03485b45485a238859234000938001934003838000834857454002a3885623400093800193400383885503485345485223885123400393885013400083486a564868348866344003a4886524400394886314435106c41605c00084c86003c85c03485802c85402484f01ca0245f9fd45d9fb45b9ed45aa36457a32456a2e455a03454a0235f9ff35e9fd35d9fb34f9f634e9ed34d84525f81c25b7f22577d52537b524f76e24b7242476dd2439e223f78f23d9dc23b9d223a002a399ce2389cc2379c02369bf2359a5234992233002a316b815f69915b66b15765415361c14f5fd14b5cc1475b214398413f00193d97c13b95713a00093995313894a13792e13600193592713490913300093157312f53312b5251274d61234b205f48805b45605742c0533f504f3cb04b3940473670438f403f00083d8eb03b8c203a0038398be0388b703787703600083586c03484e03300383132b02f30f02b2e702729e02327501f1e601e16c01b1640171580130c00126c145c002c58002c5471645084035883c354002a488442447dc3547de46c84935084946483f45883b45471635c002b58002b546c1350002a38836234848138002934847038846034000b4872246c6c145c84235875c35470b25484424483934484245c79b45075b354349454000b44 15 32767 7 127 11 2047 24 16777215
def cc_45_67 : Nat → List (Nat × Nat) := unpackCursorV4 0x8015fc17e05f807e01f02751d5de57015c05605502540150053054c0520530622a88801c18700181060012183060c001c507001c0001c000 0x880454000a3c03d2301f502887f02086f34486f3441f612e0c312287d34d87c34a87b34687a3458793441f512e0c21228af45d8ae45a8b54568b34558b045487625e8af25d87524e8ae24d8ac23e84f23d003a3c8a712d8a512a8a41298a31288a112689f1258991248961211f403989103188c02d88702a00082900082888102687e02587802400082187334087112486f02487134486f344873454003a3c87212887012400082886e02487634f87534b87434786d343000a4f000a4b000a47000a43000a3f000a3b000a37000a3384614f81d14b7f31477d61437b613f76f13b7251376de13300092f00092b00092700092300084f00084b00084700084300083f00083b00083700083300082f00082b00082900082700082300082100081f00081b00081700081386b05c86203c85f03485b02c85702485301c86903485a02c00282485201c35305c41804c86703c85902c85602485101c35205c41704c00083c00282c85e02485001c86403c86102c85d02400081c855014862454002a38287234003938002934003838861034 14 16383 6 63 11 2047 24 16777215
def cc_45_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcec761b0d15bed1689f4aa512890bbdb4d86c3455a9a4c261226d2d160a2502485c0400 0x8713448713441f801989301189e34d89d34a89c34689b34589a3441f70198920116d315c7c914c89813c87212c00081889701489323403c03489334489545489423889223400093887f13400083803d03488e12486f02488e344890454003a3c88f12888d12486e02488912486f02488934488b454003a3c88a12888812486e02488501888301488534488334488645487d15c87c14c00093c85012c88401888201403c2301f6028 9 511 3 7 11 2047 24 16777215
def cc_45_69 : Nat → List (Nat × Nat) := unpackCursorV4 0x915450e281140880c402182e89740370db80d0368034012208043821c00d826423201900c024c52210c14600282101011c080001 0x8c134f8c034b8bf34784f34384724f81e24b7f42477d72437b723f77023b7262376df23300394f00394b00394700394300393f00393b00393700393300392f00392b00392700392300384f00384b00384700384300383f00383b00383700383300382f00382b00382700382300381f00081e00381b0038170038130008128bb2348b91348ad0388bb4548b94548bd564003b4c8bc2388ba2340009388b813400083c8ac0388630308b625c89c12487b0248b425c89b12487a0248b224e8b124d8ad23e85323d8ab12d8a612a8a21268a012589a1241fa03989503189002d88b02a886026880025879024873454000a5489e12487d024873454000a4489d12487c0248ad4548711248a90248a93448ab4548aa23c8701240008288a80248711248850248a645485223c87012488a0288840241f90298940218890188830148a245489e15c89d14c87213c85112c8880188820148a0454 13 8191 6 63 11 2047 24 16777215
def cc_45_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x9859809429028658608228207a47a07a07247017007006e16456216206205855044c24c04c04c04c03e703e020020001 0x8df4548512348d11388cc1348720348c601e0de0128d01288710248db45485223c8cf1288cb1248700248c501e0dd01285223c0039288d71248aa0248d52388d42348501340008348d02348d03448d24548d12388cf23485013400083486f0248cd454003a3c8cc1288cb12486e02402303c0008308c401c0dc0101e802e0dc0228c74548c62388c52340009388c41340008380230348e345d8e245a8e94568e74558e44548c135e8e335d8c034e8e234d8e023d8de23a8dd2398dc2388da2368d92358d82348d62318d313d8ce13a0039390039388ca1368c91358c813400393186d0368ac0350008348c301e0db012853340 12 4095 5 31 11 2047 24 16777215
def cc_45_71 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e109608c10821005cbb90720c9d1fa2144088110220440880ea9492804c4981212404804506208410002000 0x8ff454003a3c0029288fe12486e0248fa2348fa3448fc4548fb2388f92340009380019340038380008348f7454000a3c001a340029288f61248ed0280008249075643f336c4b035c003b4c9062489042449022389002340009488fd1448f81388f51348ec04800084486d0348ad1448ef2388ee2340039388ed1348640348f35648f23488f1344003a488f02448ec14c8ac1440039400008448ea35c8e835c8e634e8e534d8df23a8db2368d213a8cd1368730368ad0358c701e0df012853454003b54853454003b448512340039388e1134898034 11 2047 4 15 11 2047 24 16777215
def cc_45_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xae141e8050092f206404808e305a08410821041d3b91720e41c0b8062e8bd101a82c85087a8f010e2000b801 0x91e454002a3828723400093800293400383800083491c454002a3828723400093891b13400383800083491723491734491945491823891623400193400383800083491445491323891223400093891113400383800083490d23490d34490f45490e23890c23400093890b134003838000834925564923348921344000a4891f2445a616c64815c00194c91d13c91a13491512c00384800084491001890a01490835c9052449032389012348ff1448fc1388f71348730348672348fb1380029348720348fa12887102490545486923c8f91288f6124870024903454002a382872340009380029348ef038000834901454002a3c2872340009288fe1248ee02800082486f024 11 2047 4 15 11 2047 24 16777215
def cc_45_73 : Nat → List (Nat × Nat) := unpackCursorV4 0x880220088021048305f857c09dc57701d427405d006e19b416d019c64979240490120147051c041185ea170040710003040a081450500005 0x93e23c92912493d02893c02488502493a45491823c9291248cc02888402491712c88301493845400293c91612c8cb01888201493301e9300121f612c93445400093c1f512c1e81240028189330140c3024931454003a3c0029289301240dc0280c202494245d94145a94845694645594345492d25e94225d92c24e94124d93f23e91523d000a3c93b12d93912a00292900292893712693612593512400292193203e92f0328fd02d8ca02a8f00298c80288810268b802587802486502192a34086f02492a454000a3c00292892912485002886e02492d34f92c34b92b347928343001a4f001a4b001a47001a43001a3f001a3b001a37001a3300294f00294b00294700294300293f00293b00293700293300192f00192b0019270019234b304f48904b45704742d0433f603f3cc03b39503736803300182f00182e00182b00182700182300182200281f00281b00281700281392234492615c91e13c91c13491912c91401890f01492413491812c91301890e01491712c90d01492245400293c91612c91201890c01492013c00292c91b12491101890b014 14 16383 6 63 11 2047 24 16777215
def cc_45_74 : Nat → List (Nat × Nat) := unpackCursorV4 0x9906505920a48092024418c15b9e6e01b806d050ea3d18e443900e40321cc413100a871d347401b086c01908640190030d090c1830504005 0x95f34496145496023895e2341f51341ef03495a2340d503495a34495c45495b2389592340dc1340d403497445d97345a97a45697845597545495635e97435d95534e97334d97123d96f23a96e23996d23896b23696923596323496223192813693f13500193400083d8ce03a00383900383888703600083500083400383195d01e95801291934095634f95534b95434791534384824f81f24b7f52477d82437b823f77123b7272376e023300094f00094b00094700094300093f00093b00093700093300092f00092b00092700092300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081e00081b00081700081300081294013895004c94d0408800341fd01c0e201094f02c94c0201fc01c0e1010950454000a3c02323400292894f12400082800182403c03494d454002a3894c23400393800193400083803d034952564000b4c002a3895123400193c93f13891f13094e04c94b0408c903887e0341fb01c0e001094925c87b02494725c87a02494524e94424d94023e91923d93a12a93812693403e9310328ff02d8cd02a8860268b902587902492a454001a5487d02492a454001a4487c0241f601c94045400083c0038301f501c0dc010 14 16383 6 63 11 2047 24 16777215
def cc_45_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa14161ec30825041f93f07e0cb579ac356299528a05400788e11572a0504989212404808109706c00c00000 0x97f23897e23492013400383800083498356498234898034497d24c93f244000a400019440038480008441fe02c0e30201f401c0db01097b35c96623497935c96523497734e97634d97223d97023a96c23696a23596423492a1369401358d203a88b03696101e95c012919454000b54968234919454000b449672349172349724549162340029340038380008349172349704549162340029348d103888a03496001e95b0128d002888902496c45496825c96724c91823c9291248cf02888802496a45491734491734495f01e95a01296834d96734a96634696534596434495e01e9590126d425c7ca24c91823c93e12400382800082495f2341f61341f0034 11 2047 4 15 11 2047 24 16777215
def cc_45_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d837bef0de1a1f40680c2f843085a797f2c223be67c0dddb0af75e0bc143a8050085c978c610814c02800 0x99e454002a3899d23400093800193400383800083499b454002a3899a2340009380019348d7038897034998454002a38997234003938002934003838000834995454002a389942340039380009340008380028349a3564002b489a13446d226c7c825c6c124c99f23c96214800294499c1289991248d604889604499602899302499135c98e23898c23492a13489004498a03898703461a25c6b624c92423c92912498902898602498e454002a3828723497f1380019348d503888f03488e02498c454002a3c28723497e1280019248d402888d02498a454002a38989234003938001934003838000834987454003a38000a3400293898613400083800183499056461936c6b535c000b4c002a4898f24498d23898b23497d1480019449281348d304888c04498803898503498134494024420202c0e70201fa01c0df01020102c0e60201f901c0de01020002c0e50201f801c9814541ff02c0e40201f701c0dd010 11 2047 4 15 11 2047 24 16777215
def cc_45_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xac05602a834c29a34c065832c0960480e4012009004802401086820c1020810408204102080ec676011a88802c61600614300006 0x9bb3409171288710249bb454002a3c9161289291248510288700248373447a23549b70289b60240ea0105233589b33505153489b23409b103c9b00300e90202e53589ab3502d93489aa3409a913c9a81309be34f9bd34b9bc3479ba3439b924f82024b70e2477362439b823f77223b70d2378032336b914f69a14b66c14765514361d13f5fe13b5cd1375b31339b512f9b412b9af1279ae1234b404f48a04b45804742e0433f703f3cd03b3960373690339ad02f9ac02b9a70279a602327701f20301e16d01b16501715b0130e80129a425c9a023c99e12899b1249980289950249a223c99d12899a1249970289940249a0454287234918138002934852038872034 13 8191 6 63 11 2047 24 16777215
def cc_45_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4033c5c627180c507140c407100c402e8ab80ad82987a60098025c16da9a8361258405e0d7805b0d6c05b012d047110c443010812478024 0x9a22349e01380029349df0389de0349e15649dd34c9c1344002b4071424496e1480029448dd0488a40449db35c9d935c9d734e9d634d9bb2369c223597013a93a1368df03a8a603620901e0ef0129a0454002b549a0454002b449d445d9d345a9da4569d84559d54549d135e9d435d9d034e9d334d9ba2369c123570c23400293d96f13a98213996d13893913600293500293492313190603d8de03a8f20398dc0388a50368bc0358a303486803120801e0ee0129a03409d134f9d034b9cf34799f343002a4f002a4b002a47002a43002a3f002a3b002a37002a3300294f00294b00294700294300293f00293b00293700293300292f00292b0029270029234b504f48b04b45904742f0433f803f3ce03b39703736a03300282f00282b00282700282300281f00281e00281b0028170028130028129c223896a1388a00349cd564002b4c79a23c9c12389a12309691389361348d903889f0349cb25c96612889c0249c925c96512889b0249c724e9c624d9c223e9a023d96c12a98112996412893812692212190502d8db02a8a20268bb02589a02420701e0ed0129bb45428725496812889e0249bb45428724496712889d0249c24549c445d9c345a9ca4569c84559c54549be25e9c425d9bd24e9c324d9c123e99f23d002a3c98f12d96b12a98012996312893712695112593512492112190402d8da02a8f10298d80288a10268ba02589902486602120601e0ec01271635e002b5a002b567563526c334e002b4a002b466cf34283625e82025a70e2567d92527a124e77224a70d2466e124279a23e6c123d00193d00093900193500093157612d5341295261254d812100083d00383900083500383132d02d3110292e80252a102120501e0eb012 14 16383 6 63 11 2047 24 16777215
def cc_45_79 : Nat → List (Nat × Nat) := unpackCursorV4 0x8803c41dc2daa6d03605a84d0252b2885440a2047523811828c04509ac0d405a82d0131c9423c71e00b9c5c02070178004000000 0x9fe4569fc4559f245434c3563a4355000b549f934e9ee34d9d423a9c423697413a9421368e303a8af03620b01e0f30129fa35c9ee56c9f45649fc4649f936c9d02389bd23495513892c1348c00388750349fa354000b5c34934c349454000b449f045e9f945d9f84559f745234b3569f83553a434e9f734d6c323d002a39721235002a3100193d00093900193500093100083d00383900083500383102701e0f20129f135c9f334e9ef34d9a023a9bb23691913a92a13685303a87303602501e0f10129f13449ef4549f54569f44559f24549f035e9ee35d3a53463a4345000b449d323a9c323697313a9411368e203a8ae03620a01e0f00129ec35c9bb2349721489ea1389e81348ab0449e60389e40349ea4549e02387992340009380019340038380008348a90349e8454000a38001a340029387971348e10388a80349e64549df23879523400393893d1340038380008349e4454003a38000a349de13879213400083893c0349eb5647b236c83f35c002b4c9dd24879a2449ba23497114893b1449e91389e71348e00488a70449e50389e30349c2344 13 8191 5 31 11 2047 24 16777215
def cc_45_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20e903403a00ca1e503203900c806403201900be2de06e05700b21d902c81601b005802c01600b00531698092f3451808b04016 0xa1f354a1d034a1c048a1b0440f9010a19144a1735ca1625ca15250a1405ca130500f8010a112340f7010a1013ca0f1340f6020a0c044a0a35ca0925ca08250a0715ca06150a2d34fa2c34ea2b34da2a24fa2824ba22247a1e2439eb23f9e123b9d523a9cd2379c52369a3233a1a14fa1814ba12147a0e14399013f98313b97513a95213794313692513357712f53512b5281274d9123a0d04fa0b04ba05047a0404390703f8f303b8e403a8bd0378b003686a03332e02f31202b2ea0272a202327901f20c01e16e01b16601715c0130f50129ee4689fe4649f54549f034c9d12389be23495613892d1348c1038876034349454000b54000b5c34934c3a445ea0145d9f035a9f9359a00356a01351a0034634b34571624d002a49759245002a4100194d00094900194500094100084d00384900084500384102801e0f4012 13 8191 6 63 11 2047 24 16777215
def cc_45_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xd507962b2c06580c8078811e263b026d12d805943b08446368a04f839d041f363218542058a0b00160028085000a0012042400401020c04000800002 0xa0634000085c003850003d6c39c46c45e36ca05340a4126ca40260a3f16ca3e16000085ca3a050a3c250003950a3b05ca04450003968a3a16400086ca6545fa6345e9f645da6735fa6635e9ff35da6734fa6634ea6534ba63349a36343a32342a2e341a03340a6225fa6125da5f25b002a59a5a25773e255a55253002a5184a24f82224b7f82477db2437ba23f77423b72a2376e3233a5215f00195da5015b000959a4b157001955a451530009516bb14f69c14b66f14765714361f13f60013b5d01375b513357812f53612b52a1274db123a4405f00085da4205b003859a3d057000855a390530038514b704f48d04b45c0474310433fa03f3d003b39a03736c03332f02f31302b2ec0272a302327b01f21401e16f01b16701715d0131000129f33449ef3409fe45c9f4458a3736c9cf2389bc23495413892b1348bf0388740343493483494549db2389cb23497b1389491348ea0388b60349ef34a9f334621301e0ff0129f445e9f745da3535ea3435da3335ca0034e9fe34d84924d8212497f72457da2419da23a9ca2366ba14d69b14966e14565614197a13a9481364b604d48c04945b0454300418e903a8b503621201e0fe0123493483494549d92389c92349791389471348e80388b40349ef34a9f334621101e0fd0129fe45ea0145da3135ea3035da2f35c9f834e9f434d7b924d7732497292456e22419d823a9c823661e14d5ff1495cf1455b414197813a9461363f904d3cf04939904536b0418e703a8b303621001e0fc0129d72389c72349771389451348e60388b203434934e9ef34d20f01e0fb0129f33463493459d623a9c623697613a9441368e503a8b103620e01e0fa012a29244a21240a20240a2735ca1f240a2615ca25150a2405ca23050a21140a20040 15 32767 7 127 11 2047 24 16777215
def cc_45_82 : Nat → List (Nat × Nat) := unpackCursorV4 0xb435ceb0d3393524240c71868fd1f0bd16ced457b2e1566a85399da3a0740d19822e241c620b10ac10409801 0xa26230a2534074725ca58250a24230a2334074125ca57250002d6c72d46c7fb36ca2234074c25ca56250a5e16ca5d160a5c06ca5b060a21340a20340a1f340a5925ca58150a57050a1e450002b68a5636474b26ca1c340a1b230000d6ca1a340a51168001964a54058a53054104010a49154a18450a5126c000a600019645e8154687144a16230a1534000195ca4a150a14230a1334000195c003950000d6c5d246c67136ca12340a4f26ca4e26000195ca48150a4d06ca4c060a4a250a4915c003850a10340103010a0f340a0e450000a68a4826400196ca4713ca46134102020003d6ca0d340a43068000864a3b054a0b450a4316c0039600008643b2054472044a09230a0834000085ca3c050a07230 11 2047 4 15 11 2047 24 16777215
def cc_45_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe037216e405c80b20f6206b81d700ae015216a405401a8015002843ce059b03300e541ca8094031e15125a00436146410c40938a23080e701808006 0xa7f23c002b48a7e3446ce26481725c6c324c61736467335c000b4ca79148001944a7c038a7b034a74134a7924c000a40001944000b4c00193ca73130a7704ca76040a7413c000a48a732445a316468e15c00194ca7213ca711343f036446035c003b4ca6e048000844a6b034a6e14c003940000844003b4c00083ca6a030a6b03c003948a6a14434a06447705c00084ca8d45fa8a45ea8745da65457a634559fb4539ed452a65357a86356a633559fb34fa8534e9ed34d84b25f82425b7fc2577dd2537bb24f77624b72e2476e5243a8423f7aa23da8223b002a39a81237a80235a7d233002a316bc15f69d15b67215765915362014f60114b5d31475b7143a7a13f00193da7813b000939a75137001935a7013300093157a12f53812b52c1274df1234b805f48e05b45f0574330533fb04f3d104b39d04736e043a6f03f00083da6d03b003839a6c037000835a6903300383133102f31602b2ee0272a602327d01f21901e17001b16801715f0131080129f956c9fc45ca643589fe350a6445e9f045d34b35e34c35d000b5c9f534e9fe34d9f234c21801e1070129f046ca6445c9f44509f534c9f3344a6445e9f945d34b35e3a535d000b5c9fc34e9f434d9f234c21701e106012002d6ca2a340a6026874c2646c345d002c596c2455002c5171635d002b5975b355002b5174c25671525582324a7f924677523a72b23600195d0009590019550009515371294dd12100085d0038590008550038513150292a502121601e105012a59254a28450a6036c002b60715264761254813244 15 32767 7 127 11 2047 24 16777215
def cc_45_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xe307c6038c06f05de01ba077406e80d60fa217400e683ca079403240e2057996ec0dd40ba016b12d405a40b009492e4c8c84290011d06340c00d0000 0xa9f25c000a50001954000c5c00194ca99140a9d05ca9c050a9a14c000a58a992545f016c00195c645144a9813ca971343a046c003c5c4ad344a94058000854a91044a9415c003950000854003c5c00084ca90040a9104c003958a901543b806c00085c411044a0245fa8545e9fd45da8d35ba8a35aa87359a67357a66356a023539fd351a67347a66346a8634584c25f82625b8002577df253aaa24f75824daa824b002a49aa7247aa6245aa3243002a417bc23f77723b7302376e82336bd15f69e15b67515765b153aa014f00194da9e14b000949a9b147001945a9614300094162113f60213b5d51375b813357d12f53912b52f1274e11234b905f48f05b462057435053a9504f00084da9304b003849a92047000845a8f0430038413fc03f3d203b39f03736f03333302f31802b2f00272a802327f01f21e01e17101b16901716101310f012a644649ee460a373549ef34c9f33449f745e9ee45da00356a64355a8c346a8b345a3334421d01e10e0129f33449ef34ca644569f8455a89356a88355a2f354a0134e9ee34d21c01e10d0129f845e3a545da0035e34c35da0034e9f83499f53429fc3419f234074b25d002a59715255002a5100195d00095900195500095100085d00385900085500385102601e10c012a0145d9f745a9f54569fc4559f245434c35ea0135d3a534e9f734d6c123d99f23a002a39002a389ba23671423570c234002a3100193d91513a00093900093892813600193500193400093100083d84f03a00383900383886d03600083500083400383102201e10b0127a73647fe35c002b4ca832487ab244a7f234a8334c002b40721244002b4c7ab23ca7e230002b5e73935a715356002b526c134e002b4a002b466d134282525a7fd2567af24e6e62427ab23e6c323d00193d00093900193500093157c12d52d12500083d00383900083500383121b01e10a012 15 32767 7 127 11 2047 24 16777215
def cc_45_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcb706b1d033b4700d090520040013801 0x73346c002c5c83c344aa925875a254aa5244aa935c002b50759254002c5c75a24caa42406c145e002c5a002c566c445274d34d002b49715345002b4184425e7e025275a24e71624d77823a73123600194d00094900194500094157f12d53012500084d00384900084500384122001e111012aa524c002b58aa435476626c71625c7c62445d646c000c5c6b3344a9f158001954aa2048aa1044a9a144 11 2047 5 31 11 2047 24 16777215
def cur_45 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_45_85 (Nat.sub p 2720)) (cc_45_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_45_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_45_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_45_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_45_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_45_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_45_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_45_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_45_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_45_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_45_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_45_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_45_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_45_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_45_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_45_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_45_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_45_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_45_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_45_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_45_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_45_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_45_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_45_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_45_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_45_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_45_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_45_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_45_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_45_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_45_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_45_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_45_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_45_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_45_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_45_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_45_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_45_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_45_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_45_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_45_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_45_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_45_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_45_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_45_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_45_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_45_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_45_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_45_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_45_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_45_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_45_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_45_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_45_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_45_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_45_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_45_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_45_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_45_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_45_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_45_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_45_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_45_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_45_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_45_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_45_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_45_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_45_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_45_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_45_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_45_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_45_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_45_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_45_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_45_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_45_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_45_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_45_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_45_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_45_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_45_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_45_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_45_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_45_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_45_0 p) (Nat.blt p 32)
def f_45 : Nat → Nat × Nat := unpackForestF 0x151e93eaa5ae547a4ba8f48f51e916a9526552354a8f487542122a842254794fa9f4b951e52ea702e54e050a8f28f534532a5d2a54b93ca9726951e50ea3c27d4a15ca8f09751e11ea4426548154a8f086002d3e9a62fd45b46a8b68b4d317aa21ab544355a698bb4d2d5a9a5a7534a3fa836994d28ee9a51bd34a35a7f4794fcd129a519d3d838a7b0694d24fe9e52653493ba760994ec1029a49bd3a13ca714894e24f29c49a534933a6907f4dc5329a41dd34837a6b0794d45129a419800b4ba3969f472d3a8e5a5d3245ea3969347297e8e52ed3036ca394b74b65b296cb052d86ca5b0c147295e95d2e52b950a570a14acd928e529d29858a530a947257e9453651c95ba4c4d949898293036526060a392af492942924ae523264a4627948c4d28e4a9d1c85fa432d947216e8f93651f260a3e2d947c5828e42bd1da50a3b0b94745928e429800b47a376d909d15e8cdaf519b5da336b909d15a8bdaf517b5da2f6b909d156811a7d0234ea0469b40893e8a52250224ba236b944657288ca851185ca230a140891e880a0510040a1f6a940890e8741a50d848a1b08940853e864a250214ba136b942697284d2850985ca130a140851e8451a50793ca0f26940850e81027d06044a0409740cd728192e503250a062b940c54281023d0204384e8a909cd7e801a8d0034684e6bd3fd15a139aecfe46484e69f3f4d527de2ecfbb559f769b09cd3a7ba2b4f74559f369d3dd1527c5a24f735e9ef8a93dcd76139a6cf635c9e3ac93d515278c9c4f44549e32693cd15278c1c4f24549e306909c8fe776b24ef1389de0713bc0d2775a642723b9db6b93a715a765ae4e9c559d669d3acd3674e2a4e9b5d9d369b09c8ea73da7ce7b4b9cf68f09c8e2736b24272379cb4b938315a7252e4e0c559c649d38c9367062a4e0a5d9c149b3851527051f42723684e46b34cd3e699a5cd33479bb8a934cd0e69927cd323f9b605136c09269897cd312b9b06a1360d026c01e4d80309a624f34c48e69817cd302b9a86a1350d026a09e4d41309a604f34c08e1391a4d225c993ac93448f264da24d045499347933b1526751a4c992899a8a93348d264c924cbc549974693260a26522a4ca23499304909c8ce645ae4c2d6498548931d1526151c4c64549854693131526251a4c28389868a930c4d26141a42713f97dac92fad226062a4beb4497e4712fc8d25f52642713b97b6b92b115a5e5ae4ac45597669d2ecd365622a4ac35d95869b2e51525611ecb84549584752b08e65611c4b645495846d2d51525611acb234d9646952c8d1a591a2cb23449584692b08c657a2a4af23895f6892bc8d25600f4acc549594712b4d125651a4ac01284e2752a8d3e551a5caa34784e27129759252d1a4a7c5494f2492961325322a4a623494b08109c4de5252e497c569474b925f156511274a224d92f8a925e9764bd26ca045492f47d2788f24f01449e02492f25b2751524bc9549c45492f24d25e4964bc92499c5493302925e0fa4c22a49812492f06509c4da4a1a7c9434b92868f2531524a49249434384e26924c57242ab249213490a691245152429a249013c90a48923d1524289e48dc5491b2692144d245a2a48b23891768922c8d242896488c549114712228d24449a48501890b8a92168e2435a2485a3490b26921405213899c8435c8f5ac91ea9224162a47aa449038a91ea8e24062a47aa348fe8a91fc4923d4a247cc548f94711f4d123e51a47a9388f68a91ec4923d49a42703f8ecac91d8d223b1a24762448ed4711da8d23b49a47614c84e0771d4d7230e2b47435c8c38ab1cad3a395a6c61c548c36bb186d363849a461a3d8df8a91868ea30d1cc61a388db8a91868da30d1ac61a348d72491868c63511c46a2348c327b19f15233d1c4683448cf4691864ea32e2a4659288cb2491864da30c9ac619348c48a91888e23111a4621348c303d09c0ea2fda7c5fb4b8bf68f09c0e22e2b245c2388bb8a91708d22e62a45c13484e06f16c9721e22b45a25c8788ab16293a2c526c3c4548784bb0f09362b62a43c23e8a88a91508f22a5a245402487825b14d1521e09543c1298782511451521e09345045487824b134d36269a544d34689a68b134d121e09244b93c8970290f048624a2a4492388936891248d21e018c46c5488d25111cd122349243c02d8888a91104a2225a2444124878055105152215a24410188836891040521e01343fc5487f0410f00961e5a6c3cb4a87968d0f2d161e5a243c02484e06d0dad3e1b5a5c36b4786e8a90dc4a21c5a243712486f6890dc0921b5a1c2703486b0b909f5921a41a427b4886707909ed1213d2243203c84f2890c31521841a42783c85d8a90ba4d21741a4278348598a90b28e21651a42782c8558a90aa8d21541a4278248508a90a08e21411a42813484f03909c0cc005a1c1435f8286b7050d5e11a3242313884607108c0d20a1a9c2224482869f0851720a1a5c1fc5e83f8a5050d260a1a3c1db4e83b685050d160e5ae419c548376890668d20cc9c419838833069050d0e0a0a5c1414382f29105013e0b4ae41404b82808f0541320a4aa41404300149f02517e095a240945b8236d902515e076b240eb4481d29103a1220742240945381a68b03491a049af4092568168b502d15a04927409b5a8136ad02491800525bf135f7e26bb01d1b1f89adc0516080a0d9014181f89abc0335c8062a100c142016323f135380346cfc4d46006363f134f7fd8d8ffb181ff51a3f134b7f96b8ff2d41fe5363f13477f38a8fe6db1fcc9c3f98387f3068fc4d0df8927bf82357e249cfc456df88a9bf105f7eb2d8fc416df9db63f3b607e72c0fc415df91a83f205c7e32c8fc414c00523bf03547be8befbc911efa2dbee26c7be8aefad591f59a23eb1487d6090fac111efa29be7b497d2270fa40d1f3da0be7a5e7cf4b8f7cd59f35233df25e7c88bcf924e1f241a3e44527be49cf7ed79f109c3e20347bf6a4f824a1f04123e02407bf4acf7c91800521bbd45f77a8b6ef515dedab23db1387b6070f6c0d1dea29bbd35f7b26b2f64d45de9af3d7c6c7af468ef4d6deada6bd624c7ab46cef4d69de9abbd345e7a6692f4cd05de9ab3d235c79e8c8f44d51e791a3cf13879e070f3c0d1de9a9bc835d79069af208d9e651a3c813a797248f204d9e511a3ca134790074f22491e44123c803677a6a4f17161e2e2a3c5b6c78b6c8ef497de16363c2c607856b8f0cd01e15aa3bd25777a276ef44cde049c3bd03f77f298ef40edde81bbbe03c77b288ef40cc0051fbbc35475f8beebf16ddd5b63afc5776fac8eded11dbca43b784876f088ebf14ddb1a8bb625e75f6aced0d69da1ab3b423675f69cec8d75d91aabb224675f4bcec2d35d85a2bafa5675f48c0028edbae2fbacb4675968aeb2919d6522b75c5e756ad8eacd71bae2db75c5a7512c0ea21b1d4430375c5773f8bce7ed79cfdaeb9fa5e73f4bae7e579d1e2e3a3b5c7474b8e7e549d142e39f85e7408b8e80d71d012e3a015c73f0a4dd7159cedae39d95073b0a0e73591ce5ae375c537366bae6c8d9bae29398c687318c0e64d41cc52a375b5f72f6b8dd6d6dcae2c395c5072b4d8dd6d5dc9632392b5c725270e4a0e1c941a375b5371e8d0e3d181c7a2c38f35871f680e3cd51bad2fb8c45e7188a4e30959c612738c23e6eb4b4e211b1c42323884607108b0e21141c41b63883606eb4aedfad49bf5a8b7eb506fd69ce14931bf5a4b8425c6fd684dfad05c112738224d6fd680dfa979bf52937ea516fe47cdfc8f5bf528375a566eb47edf2969be52b375a3e6eb296dd650dbac27b7a15c6eb096de15a1bc2b03781506eb08eddb141bb4263761546eb0860028ddba52a35fc5f6e7478dccd11afe2db7226c6bf8aedbd591b79a236f1486de090dbc111afe29b6bb5e6da270db40d1b5da936ba4e6d7498d7ed19b45acb699386d3068da2d45b45a4b5fa5e6c66a2d8cd25b309c3660346c6682d8e941b20943640246c7480d8c8d9afd2b36035e6c06b4d80d59b01a93602366bf49c0028cda81afb5035b6a06aed73191ae51a3503536b58bcd6c8d1ad6293503496b169cd648d1ac5a13503456a969ed52d2daa5a3b554546aa468d540d1aa5a1b500486a149ed4292da8523b513546a2498d44491a8521b5004400129ecf917d9f22db3e45769aac8d34d119f229b3e35f67c6aed2c5119f1a7b49568692ac0d245719f1a3b4834567c4bcd15169a2a2b34524d68a48ad148d59f0a734235a6846acd08935a111eb4223567c28ccfad399f5a533eb4667d684cfa9599f52333e136001296cbad759e11b33c23465d6a2ced1b1975a7b39c6c6738c0cbad2d9c1ae33835065d68ecd91519b1b633623465d686cca8fd9951db32a37666688ccc49199519b2e85c65e69ecbcd2d979a3b2fc5465f468cbcd0d974280009476238becb451188e2db2c16c6238aecab591955a2311c536236bec46d5d944a2311b4f64dad0c9b581934ae311b4764b2b8c4695991e2f323c5264746ac46539909af32135264249ac8455988ca331db4f63b696c76d1d8f22a31e23463b686c464f18c5a7318b4a63168cc62d098c52f318a4e6328a0c648c18c52331193662469ec48d2d891a3b15c5462b470c48d0d8911fb1223b6278b0c488dd895a231223362326800250d8122fb0245b6048aec3b5918751a3024536196b2c348d1865a8b0235e615692c2c8d1855a0b0235660d69ec1ad2d835a3b0745460e468c1c0d1835a1b0203860569ec0ad2d815a3b03454606478c0c491815a1b0203400127ebbb17d7762daeec575feac8bfcd1177629afe1545dd6bebf11b17e2302fc16c5dd6aebbad3d775a3afa3515dd4acbe4d59775272f5b5d5eb6aabd69757ad2aaf5a455eb28cbba579795a6af2b455e54babca93579522aee9565de6bcbbcd69779ab2ef3525de4acbbc9197749b00093b5bb8b4bb28d97651a2ddc525d68d0bad1816edafaea35c5bb6b6ba3161746282ddb575cd8c8b9ad717351a2ddb535ca8a4b944f96ecad2e1a4f5c3496b8691d711aa2e21245c3486b761316f1a7ade34b5bc68eb7b1516f51a2de3435bb0800024dd6e4aa2c0c5f5818b6b6c5b16062bad9d645b3688b0314d6c4aa2c0b5f5ad8d8b5b1816b4b62c0b5758169eb02d1d6a4a62c0a465a56b2b4ad4569522ac095e5a0692b40d056812ead01365812acb32d3d665a5accb4759a8a8b348d1665a1ac093c58f6bcb1ed6963dab2c7b5258f4bcb22d41645202c7a5658f49cb024d9609a7ac134b58268eb131516251c2c134358249eb0492d615ae2c12475836a8b0490d6049a00093357e6a8afc9514ee2fabdb4457b488a7716d5e53629dc57574ac8ae8d115d62a2ba24453b8a6ae2d755c52f29db5656d8b4adb1595b52729db465676baaced5559da4ab3b4556748ca7697957daeaafb5155f69aac4d0157da2ab025055f46ca7695955a2d2ab4565566bcaacd69559ab2ac4545566a4aac8d94ed272a645e54c8b4a99159532292a635a54f680a98d59535a02a625653b48ca88d3d511a5aa23475458a8a8a8d15141a2a234353b050a78d3d4f1a5a9e34753d8a8a7a8d14f49c29e34353b0480024bd4ce2fa99c5b5376d8a6715d4d2b229a3445338a60024ad4c1ac2982544e48bea5ad214b52227245b52b6c09c915d4a5a8293564526690a4c91139229a90459523688a41145481272902464e46b4a31165475a228c45151849ca34d414612328c2354e46a4a1f179455a2287c5250f4bca2514143d2d287a5650f4a49c8d294162f2863445058a4a0a9794152d2843405054aca0a9494151aa723424fe6ba9fc9493f92127f2404fe4749fc5493912b27b45a4f68ac9ec9693d92127b2324f64609ec5093912327734f4ee6969dcd1d3be2a277a344ef2689dcd0d3901e272b4f4e56969cad1d39a2a2732344e76889cc0d1395a1a7203000124e9c45512ee2fa701444bb8b69bc551371b626e16c4bb8ae9b457135eb226bb444d728897714d345aca68b514d16929a4d01345a2a5d95e4cc6ba998d45331a4a663414bb2ac9891793122926235e4c46b498cd01311ab2623524bb29c9791792f22d25e4564bc8a4978d792f62a25e3524bb28c00248d245afa48b5b4916ae9671912cd1c259a344b3268922d4d2be2f257c524af46a922d252ada7255b424ab4ba922d152452fa48a5b4914ae94cd9124529a50b5d4a16a294293928521248a4549e6b093cd512451fa4db5449b4a89228ed25a2c24b4544974a092c9512451ba4926c4924c89249512451980084f4698be8d316d1a62ba44d64489690912d1122522234c534696be8d2d6d1a5aba34b534830888d2d3d2041a234b4b47dad08fb5811f42e234b4747b0688d2d0d1e5a2a3495e4758b48eb1591d51aa3484e4716b48e2d591c526a3484646a69c8d4d291a9a323534246a4b48d49591a41b00084b46748a86ed751951aa1bb514638d886ed3d182362304604376968bad71175a821bb474578a88aedb115d1c22ba3445726886ed0d151a4a2a3454374ba8a51b10dd27a2836c43749689c9710dd23a25b5444b4d886e90d11db6223b604474d886e8fd10e36221c604434d886e8ed1023622046043746e8711b10e23021c36c4384d88709710e5a021c25443746600211cffa2fa1a0443fe8b68641b0ffa2ba16d6442d69085ad110b5221ff4533fe6be8540d0ff9ada1406c3fe6ae7fcd4d094221ff34f4230687fcd2d07eb420fd6041f0b87fcd1d0741a1ff34341b0b87fc55904e2f20ba3441726882714904d26a09a4541346a7fc139025af207a3440f268812d4902526a04a3d40b8a08128d50242b1ff0463ff69c7fed28ffda31ffb423ff4bc7fe948ffd252004503ff48c7fc0d8004219ea45f3d48b67a915cfdab21fb2383f64687ec4d0f52299f93593f26a27e4914f51af1f73493ee6827dc974f51ab1f63543d44be7d4910f512d9f436c3d44ae7c8970f912a1f22443d44a67a893cf51259ea2473df6a87a890cf562f1eac5a3d58ac7ab148f552d1ec3403d54ac7aa8f8f55191ea23500107e75317cea62d9d4c573ccac8798d20f31a21e62443a98a6794150ea5af9e40343a96b67891b0f12301e206c3a96ae7840d0ea5a99d4b4f3a9696752d1cea5a19de3513a92ac774d58ea4a71dab5d3b56aa76a914ed4231d485e3b169a762d14ec52e9d48563aa6bc754d68ea9ab1d53523aa494754918ea41b00083b3a746a6e5168e8da71d1b423a346a6e5148e82341d04603726be73cd70dc9ad9cdc5839b8a06e4d5ce56321cab5c39547072a8d0e549a1b93533938b06e497ce3eb41c7d6038f4b86e496ce36301b9257386ad070d580e192e1c324c3876a070c910dc9299bfb5e37f6b46fed58dfda91bfa5e37f4a46e4934df5ae1b923f37b6b86e48ecde5261b92373766886ec970dc9199b9c5237307c6e41680041b9b80543368be66d16cdb43619b457368ac86d0d20da1a21b42443368a66cc150cd9af9b20343366b66c11b0d82301b006c3366ae6bc0d0cd9a999b34f35b06866cd2cd642e19b3473366866ac130cd8a31a73593524686a44d0d39a89a725d34e4aa69c914cd82f1a0b5d3416aa682d24d1e2a1a3a34347268682d04d052e9a0a4d3436a0682914d041b19b0563376bc66ed68cddab19bb523374b4674d40cdd2b19ba4e33748466c0d80041999a25431b8be664910c6e2d99826c31b8ae659590cb1a219624431b8a6652d24ca5a298da5e3266ba64cd44c6d2b190b5e3216b4642d58c85a918da4e31c8bc639168c722b18e45231b48c0020bcc642a179c5f3170885e716cc51b618a06c2f38ae621590c41a21880442f38a65e6d7cbcdab979b4f2f368e60ed24c1da2983a5d3074aa5e6178c09ae98135130249a604914bcc2b17db5e2fb6b45f6d58beda917da4d2fb48a5e6138bd22f17a45a2f48ac5e9148bd11e97a2352f308c0020acbc5ac155c5f2ef69055716cbb5b0155c572eb6a05d1590ba1a41742442ab8a65c5164b95a21714512e249c5c4918aadad16e4592dc8a25b8938b75a816e2462ab6a45a7178b65a2169c522d34bc5ad140b4d2d169a562d34a4556d28b2e2f165c522cb4bc596968b35a0165a562cb4a4556d08b21b41643602ab4be58ad60b15a8155a572c26b0584d40aad2795fb482bf68055691cae1a795c34b2b868e573150ae51a15c3432ab278558d3cab1a59563472b18a85628d0ac49a1563432ac49e55891cab11f9562372ab26000209caa42a14145f2a708850516ca91b615206c2828ae53f590a7da215045429f08850514ca69ae94d35529a692534d14a082f14a35d2946a2528d34a55a014a3452820ac519168a322b14635e28c6b4518d58a362a14635228209c507178a0e2d141c56287468507148a0dad1423402836ac504118004119401542228be4fc51088a2d93e16c2228ae4f45709dab213c13c2766884ec51088a2993a1542226be4e45b0889ab93814422269e4dc570889a3933b592676a24ced249a5a0133b4526748a444578981ae9322342606a24c0d24981a093025d2222ac4ad17895a2912b35e2566b44b4d00959ab12c2342566a44ac8d4888a712645e24c8b44991589451a12645224c6bc49d150931a912624d22228c488d3c911a59223472458a848cd109151a12234322227846ad788d5ad11ab562356a446ad388d5a511ab4623568446a9788e52011aa5623549c46c8c08d52311113622369e446d2c88da391745422e47045c8d088da1911a4f22349644691c8a5aa111a4322347e4468ec88d1b9123442234664444d00040f90fa4521f08a2e6d3c86a2f10d45d21a46a4340d45cda590ab4e21569242a9748542e8b9b472136b83cf158845ae0f3c5520d69c41ad34834268f3c541e76ba3ced348262a0f3a3a2078a83ce8d879d1a90202d1e74683ff1507fd1c1003441ff4683ce4e87f22a0fe1241e726c3eb1507d51c0fc3441f54683ecd107d49a0f383a1ef8a83de4a07bc920f83441ef0503ce0d879c1a8f412a1e824c3d44a07a0150f40261e70682e6d0c78da48f1b451e308a2e693c779ae8ef3511de49c3bc1745cd238ebb5e1d76b43aed587641a0ebb521d706a2e68fc7322f0e645a1d30b8399158732290e7b401cf4a03989587311f0e604d17346e38ad64715a88e2b491c768038ad14715228b984f1bd6ba3848d06f5a88deb491bd68237a9746f4270b98471b38bc3671486cdaf0d9b5a1b7680366d586d51a0d9b521b346a2e60fc69a2f0d345a1a68ac35c8d069a290d335e1ab8a834cd48699268d42401a60ac34c0f85cc1b8cd34f19a696344170669a38d004c19b8a833c0f0675a20cda3419b068334d0c5cc168c5b5e18b6b4316d5862da90c5b4e18b694316d1862da10c5a5e18f48031695862d270c623018b48c2e609c5d1a78ba34b17468e30715060d1c0c1a341830682e8d0c604220ba24f1744962fc1705d1238be3541744862f40d05d11f8ba23b1770982e88dc5d5a20ba23317304a0020785ae2f8b5c5b16b8ae2db5905b5a20b5c5316b03800206c5922f8b245b1648ae2cb590595a20b245300102e2c415044e2f8b00441138b62bc1b044e2b8acd641596882b515056422089c531570a8226d7c55436089b57153088226d3c5442e089b4714e6ac29cd1844d1f0a335d1466aa28cd24519a28a325d1464aa28c91444c2f09e35d143468278d444f1a68a034013c68a2789744f12689e2451130ac2611684c22b09835e1306b4260d584d22a09a2341306a42609344c12289823511309c24717848e2d09625c1238ac2548d048e29091b5a127680246d5848d26891a3d12346a226118451af08a35a11e6b823cd40451ab08a35211469c228d284622c08c45011468c228d084512b08a24611306c00204c4412288804500269e2131784262e884b5610969c2128d44241a80134b10169c202d244052e88095e1032582025484042e8013470ff6b81831583f5ae060c550f669c1ecd343d8a707c1240f72581ec5083062a060b5e0c16ba182d383c62a060b4d0ef8a81828e83b62a060a360c146a1d24b83a491060a340e48a81c88e0395a20722340c12741c3150384920609360dc8a81b88e03711a06e1340c10741a9150365a206a1280d76881a8490355a206a0280c106c1a51503041a86134d0c2694184d18309a286503e0cb0381940c8309a206403c0c568818c8d03140e06102a0c36881840983041a0013430bc692178d142f0a505e04500249e16cd742d9a885b24e0b62a416c1740092385735e0ae6b415cd582c41a0573520ae27415c0d40091f850c5e0a18b41541702862b050c520a56a014ad0029528050a560a147c1425082842680123709f488112d3c2751a044b4b09b2b8112d1c2522a04a2340976881284d0255a204a034089686122934244a7044a4608d69411ad182349f044a3608a48c1148d82240a80112e07a69e0f4d2c214a2041a5c0832b80f4d1c204a603dc5407b4680f64d01f41e03e34407b0680f4d0c00891037b5d06f6aa0ded241bda2837a5d06f4aa0de9141c12a03824406f25c00413c17dae83623405f6a20bed341a5a002fb4505f4ba0be93417d22830a5c0614880c44d01840a02f92e05f09c00411c1422d0284560506bc0a0d68141ab02bc540574680a0d481412682824505046a0a29101451a02812e00207e0731780e62d02625c0398ac0948d00e62901cb5a047680072d580e52681ca3d03946a07e9300fd1a02012403f0280724b80eda801e23003b4880721580e41f00103702a6bc054d680d1ae01a35002a6ac054d480a9a701534a02e8b005d1400a9a301534202a4ac0549180081381134f022696044d1c08e2a011a34023068044d0c0080f001b4f00369603c57000da380e14c0168a80344b00591a00b13401768802c0d000da180a14400349e02457000d2380813400347e01c53000d1b80223f0044760088dc015a200423400524800c8d0014120022330032580040740040900001f 12 11
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 2731 bds_45 (dagTraceF m_45 s_45 8 f_45) (cur_45 0) s_45 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_0 : treeBlockF 0 32 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_1 : treeBlockF 32 64 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_2 : treeBlockF 64 96 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_3 : treeBlockF 96 128 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_4 : treeBlockF 128 160 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_5 : treeBlockF 160 192 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_6 : treeBlockF 192 224 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_7 : treeBlockF 224 256 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_8 : treeBlockF 256 288 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_9 : treeBlockF 288 320 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_10 : treeBlockF 320 352 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_11 : treeBlockF 352 384 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_12 : treeBlockF 384 416 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_13 : treeBlockF 416 448 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_14 : treeBlockF 448 480 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_15 : treeBlockF 480 512 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_16 : treeBlockF 512 544 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_17 : treeBlockF 544 576 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_18 : treeBlockF 576 608 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_19 : treeBlockF 608 640 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_20 : treeBlockF 640 672 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_21 : treeBlockF 672 704 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_22 : treeBlockF 704 736 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_23 : treeBlockF 736 768 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_24 : treeBlockF 768 800 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_25 : treeBlockF 800 832 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_26 : treeBlockF 832 864 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_27 : treeBlockF 864 896 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_28 : treeBlockF 896 928 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_29 : treeBlockF 928 960 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_30 : treeBlockF 960 992 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_85 : treeBlockF 2720 2731 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) = true := by decide +kernel
theorem nj_45_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_45_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_45_1 h1 h2)
theorem nj_45_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_1 (fun _ h1 h2 => treeBlockF_at nb_45_2 h1 h2)
theorem nj_45_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_2 (fun _ h1 h2 => treeBlockF_at nb_45_3 h1 h2)
theorem nj_45_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_3 (fun _ h1 h2 => treeBlockF_at nb_45_4 h1 h2)
theorem nj_45_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_4 (fun _ h1 h2 => treeBlockF_at nb_45_5 h1 h2)
theorem nj_45_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_5 (fun _ h1 h2 => treeBlockF_at nb_45_6 h1 h2)
theorem nj_45_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_6 (fun _ h1 h2 => treeBlockF_at nb_45_7 h1 h2)
theorem nj_45_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_7 (fun _ h1 h2 => treeBlockF_at nb_45_8 h1 h2)
theorem nj_45_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_8 (fun _ h1 h2 => treeBlockF_at nb_45_9 h1 h2)
theorem nj_45_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_9 (fun _ h1 h2 => treeBlockF_at nb_45_10 h1 h2)
theorem nj_45_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_10 (fun _ h1 h2 => treeBlockF_at nb_45_11 h1 h2)
theorem nj_45_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_11 (fun _ h1 h2 => treeBlockF_at nb_45_12 h1 h2)
theorem nj_45_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_12 (fun _ h1 h2 => treeBlockF_at nb_45_13 h1 h2)
theorem nj_45_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_13 (fun _ h1 h2 => treeBlockF_at nb_45_14 h1 h2)
theorem nj_45_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_14 (fun _ h1 h2 => treeBlockF_at nb_45_15 h1 h2)
theorem nj_45_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_15 (fun _ h1 h2 => treeBlockF_at nb_45_16 h1 h2)
theorem nj_45_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_16 (fun _ h1 h2 => treeBlockF_at nb_45_17 h1 h2)
theorem nj_45_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_17 (fun _ h1 h2 => treeBlockF_at nb_45_18 h1 h2)
theorem nj_45_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_18 (fun _ h1 h2 => treeBlockF_at nb_45_19 h1 h2)
theorem nj_45_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_19 (fun _ h1 h2 => treeBlockF_at nb_45_20 h1 h2)
theorem nj_45_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_20 (fun _ h1 h2 => treeBlockF_at nb_45_21 h1 h2)
theorem nj_45_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_21 (fun _ h1 h2 => treeBlockF_at nb_45_22 h1 h2)
theorem nj_45_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_22 (fun _ h1 h2 => treeBlockF_at nb_45_23 h1 h2)
theorem nj_45_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_23 (fun _ h1 h2 => treeBlockF_at nb_45_24 h1 h2)
theorem nj_45_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_24 (fun _ h1 h2 => treeBlockF_at nb_45_25 h1 h2)
theorem nj_45_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_25 (fun _ h1 h2 => treeBlockF_at nb_45_26 h1 h2)
theorem nj_45_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_26 (fun _ h1 h2 => treeBlockF_at nb_45_27 h1 h2)
theorem nj_45_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_27 (fun _ h1 h2 => treeBlockF_at nb_45_28 h1 h2)
theorem nj_45_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_28 (fun _ h1 h2 => treeBlockF_at nb_45_29 h1 h2)
theorem nj_45_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_29 (fun _ h1 h2 => treeBlockF_at nb_45_30 h1 h2)
theorem nj_45_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_30 (fun _ h1 h2 => treeBlockF_at nb_45_31 h1 h2)
theorem nj_45_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_31 (fun _ h1 h2 => treeBlockF_at nb_45_32 h1 h2)
theorem nj_45_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_32 (fun _ h1 h2 => treeBlockF_at nb_45_33 h1 h2)
theorem nj_45_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_33 (fun _ h1 h2 => treeBlockF_at nb_45_34 h1 h2)
theorem nj_45_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_34 (fun _ h1 h2 => treeBlockF_at nb_45_35 h1 h2)
theorem nj_45_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_35 (fun _ h1 h2 => treeBlockF_at nb_45_36 h1 h2)
theorem nj_45_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_36 (fun _ h1 h2 => treeBlockF_at nb_45_37 h1 h2)
theorem nj_45_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_37 (fun _ h1 h2 => treeBlockF_at nb_45_38 h1 h2)
theorem nj_45_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_38 (fun _ h1 h2 => treeBlockF_at nb_45_39 h1 h2)
theorem nj_45_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_39 (fun _ h1 h2 => treeBlockF_at nb_45_40 h1 h2)
theorem nj_45_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_40 (fun _ h1 h2 => treeBlockF_at nb_45_41 h1 h2)
theorem nj_45_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_41 (fun _ h1 h2 => treeBlockF_at nb_45_42 h1 h2)
theorem nj_45_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_42 (fun _ h1 h2 => treeBlockF_at nb_45_43 h1 h2)
theorem nj_45_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_43 (fun _ h1 h2 => treeBlockF_at nb_45_44 h1 h2)
theorem nj_45_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_44 (fun _ h1 h2 => treeBlockF_at nb_45_45 h1 h2)
theorem nj_45_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_45 (fun _ h1 h2 => treeBlockF_at nb_45_46 h1 h2)
theorem nj_45_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_46 (fun _ h1 h2 => treeBlockF_at nb_45_47 h1 h2)
theorem nj_45_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_47 (fun _ h1 h2 => treeBlockF_at nb_45_48 h1 h2)
theorem nj_45_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_48 (fun _ h1 h2 => treeBlockF_at nb_45_49 h1 h2)
theorem nj_45_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_49 (fun _ h1 h2 => treeBlockF_at nb_45_50 h1 h2)
theorem nj_45_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_50 (fun _ h1 h2 => treeBlockF_at nb_45_51 h1 h2)
theorem nj_45_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_51 (fun _ h1 h2 => treeBlockF_at nb_45_52 h1 h2)
theorem nj_45_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_52 (fun _ h1 h2 => treeBlockF_at nb_45_53 h1 h2)
theorem nj_45_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_53 (fun _ h1 h2 => treeBlockF_at nb_45_54 h1 h2)
theorem nj_45_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_54 (fun _ h1 h2 => treeBlockF_at nb_45_55 h1 h2)
theorem nj_45_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_55 (fun _ h1 h2 => treeBlockF_at nb_45_56 h1 h2)
theorem nj_45_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_56 (fun _ h1 h2 => treeBlockF_at nb_45_57 h1 h2)
theorem nj_45_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_57 (fun _ h1 h2 => treeBlockF_at nb_45_58 h1 h2)
theorem nj_45_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_58 (fun _ h1 h2 => treeBlockF_at nb_45_59 h1 h2)
theorem nj_45_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_59 (fun _ h1 h2 => treeBlockF_at nb_45_60 h1 h2)
theorem nj_45_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_60 (fun _ h1 h2 => treeBlockF_at nb_45_61 h1 h2)
theorem nj_45_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_61 (fun _ h1 h2 => treeBlockF_at nb_45_62 h1 h2)
theorem nj_45_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_62 (fun _ h1 h2 => treeBlockF_at nb_45_63 h1 h2)
theorem nj_45_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_63 (fun _ h1 h2 => treeBlockF_at nb_45_64 h1 h2)
theorem nj_45_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_64 (fun _ h1 h2 => treeBlockF_at nb_45_65 h1 h2)
theorem nj_45_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_65 (fun _ h1 h2 => treeBlockF_at nb_45_66 h1 h2)
theorem nj_45_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_66 (fun _ h1 h2 => treeBlockF_at nb_45_67 h1 h2)
theorem nj_45_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_67 (fun _ h1 h2 => treeBlockF_at nb_45_68 h1 h2)
theorem nj_45_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_68 (fun _ h1 h2 => treeBlockF_at nb_45_69 h1 h2)
theorem nj_45_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_69 (fun _ h1 h2 => treeBlockF_at nb_45_70 h1 h2)
theorem nj_45_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_70 (fun _ h1 h2 => treeBlockF_at nb_45_71 h1 h2)
theorem nj_45_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_71 (fun _ h1 h2 => treeBlockF_at nb_45_72 h1 h2)
theorem nj_45_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_72 (fun _ h1 h2 => treeBlockF_at nb_45_73 h1 h2)
theorem nj_45_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_73 (fun _ h1 h2 => treeBlockF_at nb_45_74 h1 h2)
theorem nj_45_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_74 (fun _ h1 h2 => treeBlockF_at nb_45_75 h1 h2)
theorem nj_45_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_75 (fun _ h1 h2 => treeBlockF_at nb_45_76 h1 h2)
theorem nj_45_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_76 (fun _ h1 h2 => treeBlockF_at nb_45_77 h1 h2)
theorem nj_45_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_77 (fun _ h1 h2 => treeBlockF_at nb_45_78 h1 h2)
theorem nj_45_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_78 (fun _ h1 h2 => treeBlockF_at nb_45_79 h1 h2)
theorem nj_45_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_79 (fun _ h1 h2 => treeBlockF_at nb_45_80 h1 h2)
theorem nj_45_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_80 (fun _ h1 h2 => treeBlockF_at nb_45_81 h1 h2)
theorem nj_45_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_81 (fun _ h1 h2 => treeBlockF_at nb_45_82 h1 h2)
theorem nj_45_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_82 (fun _ h1 h2 => treeBlockF_at nb_45_83 h1 h2)
theorem nj_45_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_83 (fun _ h1 h2 => treeBlockF_at nb_45_84 h1 h2)
theorem nj_45_85 : ∀ i, 0 ≤ i → i < 2731 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := block_join nj_45_84 (fun _ h1 h2 => treeBlockF_at nb_45_85 h1 h2)
theorem nc_45 : ∀ i, 0 ≤ i → i < 2731 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 2731 (dagTraceF m_45 s_45 8 f_45) cur_45) i = true := nj_45_85
theorem lb_45 : LowerBin m_45 s_45 g_45 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def g_46 : Nat := 0x117111f01177f7f
def ep_46 : Nat := 0x6e600000100800007e680016000e001600000106000e0106080801121110011220200114111001144040
theorem epk_46 : ep_46 = edgePack fullMask g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := [(m_42, s_42, 9, g_42), (m_38, s_38, 8, g_38), (m_37, s_37, 7, g_37), (m_34, s_34, 7, g_34), (m_41, s_41, 7, g_41), (m_36, s_36, 7, g_36), (m_43, s_43, 8, g_43), (m_32, s_32, 7, g_32), (m_45, s_45, 9, g_45), (m_39, s_39, 7, g_39), (m_40, s_40, 7, g_40), (m_33, s_33, 6, g_33), (m_35, s_35, 6, g_35), (m_30, s_30, 7, g_30), (m_18, s_18, 5, g_18), (m_16, s_16, 5, g_16), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1), (m_31, s_31, 7, g_31), (m_0, s_0, 4, g_0), (m_14, s_14, 5, g_14), (m_44, s_44, 7, g_44), (m_11, s_11, 4, g_11), (m_9, s_9, 4, g_9), (m_27, s_27, 5, g_27), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_46 : KnownBin bds_46 := by
  intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_42
  · exact lb_38
  · exact lb_37
  · exact lb_34
  · exact lb_41
  · exact lb_36
  · exact lb_43
  · exact lb_32
  · exact lb_45
  · exact lb_39
  · exact lb_40
  · exact lb_33
  · exact lb_35
  · exact lb_30
  · exact lb_18
  · exact lb_16
  · exact lb_13
  · exact lb_1
  · exact lb_31
  · exact lb_0
  · exact lb_14
  · exact lb_44
  · exact lb_11
  · exact lb_9
  · exact lb_27
  · exact lb_5
  · exact lb_7
theorem sub_46 : ∀ b ∈ bds_46, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_46, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_46_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc24cb81b9a4b686b386b203b181b180b180b082ae05ad02ac02ac00ac00a808a800a800a408a302a202a200a2009e089e009e009a0876483e701fbd00be0001 0x16b700b5b4178da1f46501e2e833164078aa0bc51015b480ad84036ba01b59015aa806d44034d201a6100d2e806964034aa01a51024b6812594092ba04959024aa812544090da048650242e812164090aa04851024168060940103c0081d05e280335a83aacc0bc6e03e3501f198178c402c5e0162e80ad64056a201b4d00da480ad140368201a5900d288069340349201a4500d20812574092aa0494d024a4812514092820485d0242a8121340909204845024208120b40304a0081e0040e80ad600b6a809a5800d2a012160150a802b4802da2026920034880484805422061140034d809a600b0a2059150010601856400d260269002e2901514400d2e016940132780193408a360411800b6d801b6000d36016980150d800860070ae034550052980494404c9e0064d0090300281400d26016900132780193404ab40215800b6b801b5000d2e016940150b800850030b6014590052980494404c9e0064d009030028140da2f86916c328ae14453015af80ad6c056ae02b53015a780ad2c0568e02b4300d2f806978034b601a5700d298269480349e01a4e00d2580691c0348609a4200d1f8068ec0547401a3700d1b0028cc262be1215b078ab83054c1629e0a14b038a381050c0327e0293b00c9b8064cc0325e0592d00c9580649c0324a019230242f81216c090ae048530242781212c0908e048430141f80a0ec0506e0283300c178120b4030560182700c1280608c0503e0081b0040c80205c0102600811162b78a95ac50ace205630163780b1ac058ce02c630162f80b16c058ae02c5300db7806db8036d601b6700db1826d88036be01b5e00dad806d5c036a609b5200da7806d340369602b4a00da3806d180368a02a6f0f13700a9ac054d402a6703d3300a98c054c402a5f0e12f00a96c054b402a5701d2b00a94c054a401a4f00d270069340347e01a3e0151e8125bc092d604967024b181257c092b604957024a980a53c0529602947014a18064fc0927a0193b00c9b8064d4032660292f0149680a4ac09252029270249280a48c052420486f0243581219c090c60485f0242d81215c090a60284f0142580a11c050860183f0241e8060ec0306e0183500c1980a0bc0505a0282b014150120a409050028270141301209406048028230141080207c0103c0081d3ca2f9d916cea8ae50453271af930d6c926ae47353229a790cd2c8068e3e34300d2f8f096c034ae3a25300d278e092c0348e3624300d1f8b88ec0346e02233024af81256c092ae04953024a781252c0928e049430249f8124ec0926e04933024978064ac0324e049230242f81216c090ae048530242781212c0908e048430241f8120ec0906e04833024178120b403056018270241281208c0103e0081e0040ec5d17e2a8b71445783229c10d7e046b6ff3577e9a9becd3df2696f63477a1a180697de04b601a577492980693dca49601a476f1218068fdac47601a3762919b0457c1b2b6bb15706ca9adc53c1b296b114706ca1a904fc1b2768e13706c999e84bc03256019270449180217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204c020240003f 16 65535 7 127 11 2047 21 2097151
def cc_46_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1f55d27a83cd2fa47cf63aa796fcca5a437f61aa28cb146207304197e08bc06588b11f508e00391c1c800ac7056001e1a0c850600824181004080003c08180c01160001 0x3d6f335ac3d673358c2c6f0b1ac2c670b18c2c5f0b1742c5b0b1682c570f1582c550adbff36e0adac2b6a0ad9c7b660ad8c2b620ad7c5b5e0ad742b4f0ad382b4d069bcfa6b0699cfa630697c3a5b0695cca530693c2a4b0691c2a43068fc1a3d0a8ec9a39068dc1a350a8cc2a31125bc496b1259c49631257c395b0e55c49530a53c294b0a51c29430a4fc293d0a4ec293a124e449380a4dc2936124d4a9340a4cc2931124bc192b0649c4923121bc486b1219c48631217c385b0e15c48530a13c284b0a11c28430a0fc283d0a0ec48390a0dc48350a0cc2831120bc482d060ac18271209448230207c081e020747d6a1f5983c6e071a81c66071887c5e1f1745b4d0ad245b450ad041a59069441a4d069241a4506904494d12524494512504484d12124484512104482d06094081e020747d6f1f5ac7d671f58c7c6f1f1ac7c671f18d1c5f3f16d1c573f14c1b6f06db81b6d06d9c1b6506d8c7b6206d7c1b5b06d5c1b5306d3c1b4b06d1c1b430699c1a66069947a5ff49787a5b0e9687a570e9587a531e9487a4f0a9387a4b169287a47169187a430a9081a3f068f87a3d125bc496b1259c49631257c495b1255c49531253c494b1251c4943064fc193b064dc1933124bc492d124ac49291249c49251248c4921121bc486b1219c48631217c485b1215c48531213c484b1211c4843060fc483d060ec1837060d41833120bc482d120ac48291209c48251208c48210207c081e02074bd6e2f5881c6e071a83c66071889c5e27174cb5d46d545b4d0ad245b450ad041a59069441a4d069241a45069041a3e268c8494d12524494512504485d12154484d12124484512104482d06094081e02074bd6f1f5ac7d672f58cbc6f1f1ac7c672f18d1c5f3f16d1c573f14c1b6f06db41b6b1eda81b6706d981b6506d7c1b5b06d5c1b5306d3c1b4e06d2c1b4706d0c9b42069bc1a6e069b49a5fec9789a5b0e9689a570e9589a53269489a4f0a9389a4b169289a47169189a430a9081a3f068f87a3d125bc496b1259c49631257c495b1255c49531253c494b1251c4943064fc193b064dc1933124bc492d124ac492a124a449281249c992612494a9241248c4921121bc486b1219c48631217c485b1215c48531213c484b1211c4843060fc483d060ec1837060d41833120bc482d120ac48291209c48251208c48210207c081e020743d6e0f5b43c6d0f1941c5d0f1641c55071445b5d0ad645b550ad441a69069841a5d069641a5506944495d12564495512544485d12164485512144482d06094081e020743d6f0f5ac3d670f58d1c6f3f1ad1c673f18c3c5f0f16c3c570f14c1b6f06dac1b6706d8c1b5f06d781b5d06d5c1b5506d4c3b5206d3c1b4b06d1c1b430e9bf926e0e9ac3a6a0e99c7a660e98c3a620695c1a56069543a4f0a9383a4b0e9283a47169183a430a9081a3f068f83a3d125bc496b1259c49630e57c395b0e55c39531253c494b1251c4943064fc193b064dc19330e4bc392d0e4ac49290e49c49250e48c3921121bc486b1219c48630e17c385b0e15c38531213c484b1211c4843060fc483d060ec1837060d418330e0bc382d0e0ac48290e09c48250e08c38210207c081e020749d6e275b4cc692f1841c5d071643c5507144bb6d46d945b5d0ad645b550ad441a69069841a5d069641a55069441a3e268c8495d12564495512544486d12194485d12164485512144482d06094081e020743d6f335ac3d673358d1c6f3f1ad1c673f18ccc5f0f16c3c573314c1b6f06dac1b6706d8c1b5f06d741b5b0ed681b5706d581b5506d3c1b4e06d2c1b4706d0c9b42269bf726e269ac7a6a2699c7a662698c9a620697c1a5e069749a4f0a9389a4b169289a47169189a430a9081a3f068f83a3d125bc496b1259c49631257c395b0e55c49531253c494b1251c4943064fc193b064dc1933124bc492d124ac492a124a449281249c992612494a9241248c4921121bc486b1219c48631217c385b0e15c48531213c484b1211c4843060fc483d060ec1837060d41833120bc482d120ac48291209c48251208c48210207c081e020742c68171903a6c169a13a640e98049682a59049282a4902c58171507a5c169613a541694049582a55049282a49325604e9f03a780e9d05a70124a0a924124a0a924c415048182a053156412060a814c99d09b5806d50ba5c169613a541694049282a4904858c0153556fd15af3567bd58c5c6f0b1ac5c670b18c5c5f0b16c5c570b14c1b6f06dac1b6706d8c1b5f06d6c1b5706d4c1b4f06d381b4d06d1c1b4506d0c2b42169bd3a6e169ac5a6a1699c7a661698c5a621697d3a5e1696c3a5a1695c3a561694c5a520691c1a46069141a3f068f82a3d125bc496b1259c49631257c495b1255c49530a53c494b1251c2943064fc193b064dc1933124bc492d124ac492a124a449281249c592612494a9241248c4921121bc486b1219c48631217c485b1215c48530a13c484b1211c2843060fc483d060ec1837060d41833120bc482d120ac48291209c48251208c48210207c081e020742c68171909b6806d90ba7c1e9d03a6c0a9a2d2640a98049682a59048286c0902c58171509b5806d50ca6c0e9907a5c0a962b2540a94049582a550482868092756006df09b70a49f02a780e9d02a707c9b07a64749703a54120a190242e9726254901504828600916044995905a402a53049401212150448c53161448d15245648853151449d9d01b5c26d40ba5c0a96252540a940485884150482850090bc50 17 131071 7 127 11 2047 18 262143
def cc_46_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9c1aa700a9a06a209a88029f06a7c029e81a68269a00a66069882a5c0e75c3901ae2e247e9a1e8246d1a1a322612f54bf24ea8905ea3ce90bfe82b69079e81a2884a3d045c80022 0x78b0571400ca65d1401509802102ea2a5e5640f8d00f1801e2c07c500329970500542600840b44b80e952c09401924090502a092c22a59564174d812990652e03a54ae2500649024140a824aaac812060540a53564090302a0501e2f83c5d0f8b61f1681e2b87c56078ab8d150062983b5f096b612d5c25a987b4f076960ed1c25a18ba5f0f4b61e95c5d298ca4f074960e91c6521e123fbe4776c8deb1198195f0f2b60655c5ca98194f072960651c64a18193fa8276064de90998192f602560649d08918485f090b61215c24298484f070960e11c24218483f01076020e4041b8083301062120bc241584827090461207c0c0d81817090260f5bc1eb687d6b0fad40f59c3eb303d65e8ac80f1bc1e3703c6d0f8be1f1783e2e8bb6f0f6d61ed9c5db18cb5f076b60ed5c65a98bb4f0b69bc8d2c15a4ec3470b68a2ed0c15a081a6f0f4d60699c5d3181a5f074b60695c652981a4f0349a4292c4d2481a470348a2e90c4d2081a3f5e476068dd01198496f092d61259c24b18495f072b60e55c24a98494f0929a1252c24a4849470928a1250c24a08493f09276124dc24998492f032560649c24918486f090d61219c24318485f070b60e15c24298484f0909a1212c242504849090901211f202304845a20881210c24208483f09076120dc24198482f0905a060ac0c1384825090460207c040f0081d17adc2f588163703c6a078cc0b1882e2f05c5d0b6ba16d542da682b490b68a0ad040d2689a490348a2690424a68494a092921252064a3049451528812504242e848550909a121242422848410905a12094040f0081d05ade0b5b816b68bc6f0f8d61f19c5e3185c5f078ba1716e7a2c85c57078aa1714c2e2882b6b0f6d40ada42db385b66056c60ad842dab85b560b6aa16d3c15a585b4705686069bc3d3581a67174c60697c0d2e85a5b134b20695c0d2a85a530b4a20693c8d2581a4723486068fc2d1d81a3705466125bc24b584967092c61257c24ae8495b092b21255c24aa84953092a21253c24a584947092860a4fc249d8493705266124bc0c958192709246121bc24368486b090ce1219424318485f090ba1216c242c84857090aa1214c24288484f090961211c24218283f09076120dc14198482f0905a060ac0c1384825090460207c040f0081d0fad41f5981e3705c6a0b8cc0f188162f02c5d056b20ad4415a682b490568a0ad047d2c8ca510349a269240d2289a41092ba1255424a6849490928a12504242e848550909a121242422848410905a12094040f0081d0fade1f5ac3eb387d63058de1f1b8163682c67058ca0b18c163102c5f058b60b15c162982b670b6cc0ad9415afcd35e056b60ad6815ab83b56056a60ad4815a782b4e0569a069bc3d3581a670f4c60697c7d2d81a571f4a60693c152581a4705486068fc0d1e82a3b13472068dc0d1a82a3305462125bc24b584967092c61257c24ad84957092a60a53c14a582947052860a4fc149e8293b092720a4dc249a8293305262124bc0c958192709246121bc243584867090c61217c242d84857090a60a13c14268284b0508e1211414218283f0507a0a0ec241c828370906a0a0cc14188482f0905a060ac0c1384825090460207c040f0081d0fad41f5981e3702c6a058cc0f1882e2f05c5d0b6ba16d542da682b490b68a0ad040d2689a490348a2690424ac849510929a1252424a284941090b2121442426848490908a121042416848250103c020743e2f87c5b0f8ae1f14c2daf82b5b016ae0ad4c2da782b4b0b68e0ad0c0d2f82a5b0f4ae1e94c4d2789a4b1348e2690c0d1f85a3b0b46e0a8cc24af8495b092ae1254c24a78494b0928e1250c149f8493b0926e0a4cc24978492b0924e1248c242f8485b090ae1214c24278484b0908e1210c141f8483b0906e0a0cc24178482d090561209c2412848230103e02078040e82d6f05adc0b5b42e3783c6d0b8d6171a42e3383c650b8c72d1843e2f87c5b0f8ae1f14c2db785b6e0b6da16d7c2daf02b5b056b20ad4c3da902b510b69e0ad2c2da382b43034de169b80d3681a6c0b4d6169a40d3381a650b4c6169884d30ca260034be1e96c0d2b87a530349e4692c0d2391a430347e168ec0d1b82a33092de165b824b68a96c092d6125a424b384965092c61258824b084960092be1256c24ab849530929e1252c24a3849430527e124ec249b829330925e064ac0c9384923090de121b4243584869090ce12194243184861090be12174242d84857090aa1214c24278484b0908e1210c141f8483d09076120dc241a828330905e120b40c15818270904a1208c040f8081e0103a2f5b85eb105c6e078d40f1982e3102c5e058ba0ad6415a882b4d056920ad1415a081a5d034aa069344d2481a45134821253424a4849450928212174242a8484d090921211424208482d0904a02078040e8bd6f0fad61f59c5eb182c6f058da0b1ac163502c670f8cc0b194162f82c5b058ae0b14c15b785b6e056da0ad7e41af02b5b056b40ad5c1dab02b53056a40ad3c15a702b4d034de1e9ac0d338ba63034be3e96c0d2b8fa530349e0a92c0d2382a430347e068f4151d89a390346e068d4151982a31092de125ac24b384963092be1256c24ab849530529e0a52c14a3829430527e0a4f4149d8293a09272124e0149b829360926a2a4d01499829310925e064ac0c9384923090de121ac243384863090be1216c242b848530509e0a12c1423828430507e0a0f4141d848390506e120d41419828310905e120b40c15818270904a1208c040f8081e0103a175b82eb68cc69178c20f174162c83c55058a216db42db283b5d056b20ed5415a881a5d134b2069544d288495d092b41256424ac0b956092aa2a55024a88486d090ca12174242c84855090a2120b424128081e0103a0f5bc66b583d6719ac6171be323705c6b0b8d41719c3e3305c630b8c40b17c162f02c5d0b6de0adac2db382b63056b60ed6815ac83b57076ac0ad4c15a883b470768c0ed140d3791a6b034ce4698c0d2f83a5b034ae3294c0d2781a4d0b496269240d2381a450b486169040d1f85a3b0346e0a8cc24b78496b092ce1258c24af8395b072ae1254c24a78494d092961252424a3849450928612504149f8493b0926e0a4cc24978192b0324e1248c24378486b090ce1218c242f8485d070b60e15c242a848530909e121342425848490908e121142421848410507e120ec241b828330905e120b40c15818270904a1208c040f8081e0103a0b5b816b683c6d078ca0f1741e2c83c55078a20ada415b082b5d056b20ad5415a88fa69174c2069744d2c81a55134a2125b424b28495d092b21255424a88486d090ca12174242c84855090a2120b424128081e0103a0f5bc1eb583d6707ac60b1bc163582c67058c60b17c1e2f02c5d058ae0b154162982c52056df10db815b582b6a056ce1ed9815b182b62056ae0ed5815aa82b4f0569c0ad340d378fa6b034ce3e98c0d2f83a5b034ae0e94c0d2782a4b0348e0a90c0d1f81a3d05476268e40d1b81a35054660a8c424b78496b092ce1258c1caf8395b072ae0e54c14a78294b0528e0a50c149f8293d05276124e4149b84935052660a4c424978192b0324e1248c24378486b090ce1218c1c2f8385b070ae0e14c14278284d050960a11c2422828430507e0a0f4141d848390506e120d41419828310905e120b40c15818270904a1208c040f8081e0103a0f5b41eb283c6e078da0f178162d02c56078a416db42db285b4d0569216d1415a081a4d13492069144d2084969092c21253424a48494509282121a424308484d090921211424208482d0904a02078040e83c5f078b60f15c1e2985b5f056b616d5c15a983b4f0569602d1c15a189a5f134b62695c4d2981a4f054960e91c1d2181a3f0b476168dc15198495f092b61255c24a98394f072960e51c1ca18293f09276124dc14998492f092561249c24918485f090b61215c24298384f070960e11c1c218283f09076120dc14198482f0905a120ac241384825090460207c040f0081d07ade0f5b81eb587d6a07ace0f5981eb1c2562078de0f1ac1e3383c63058be0b178162e85b6f056d616d9c15b183b5f076bc16d741da783b4e056960ad2415a183b4205682069bc8d3581a67234c60697c1d2f01a5d034b80e96c1d2c81a57034aa0e94c1d2909a51824a00693c1d2581a4707486068fc2d1d81a3705466125bc24b584967092c60e57c1caf0495d152b80e56c1cac83957072aa0e54c1ca904951092a00e53c1ca583947072860a4fc249d8493705266124bc0c958192709246121bc243584867090c60e17c242e8385b070b20e15c1c2a83853090a20e13c24268384b0708e0e1141c218283f0907a120ec241b8483505066120bc24168182b0304e1209424118081f0103c0207416b702d6d198d22f1841e2e85c59078aa1714415b482b61056ba0ad6415aa82b51034da069940d2e89a59034aa2694424ae84959092aa12544243684865090ba12164242a848510905a12094040f0081d 18 262143 7 127 11 2047 19 524287
def cc_46_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4436220309114d6f8af7b7fb1b80ecba14af6181ac7f823f011e030e614710438801c008d81062142812140009e044c06260012c088c142a38012800800020401000001 0x5c6c0cc687f46405c6009a6801a6403d7c0cd707d47c05c7805c740cc7001a7c09a7003d6f0cd6b03d670cd630cc6f0bc6e0cc6b07c6a0cc6707c660cc630bc6209c5f09c5e09c5d7e36f0fb6b7c3670fb630cb5f03b5b03b570cb530cb4f05b4d0cb4b02b490cb4705b450cb4302b4101a6f01a6b01a6701a6301a5f01a5b01a5901a5701a5301a5101a4f01a4d01a4b01a4901a4701a4501a4301a4101a3f01a3e01a3b01a3701a3309a320a96f0496b0a967049630a95f0a95d0395b039570a955019530194f0194d0394b03949019470194501943019410a93f0493b0a937049330092f0192b01927019230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813048128d56f8c56b8b567895638846f0fc6b874670fc638645f0fc5b854570fc5301b6f01b6b01b6701b6301b5f01b5b01b5701b5301b4f01b4e01b4b01b4701b4309b4209a6f8026e09a6b07a6a09a6707a6609a6309a6209a5f7b25e09a5b03a5a09a5703a5609a5309a5209a4f02a4e09a4b05a4a09a4705a4609a4302a4201a3f01a3e04a3d0a96f0496b0a967049630a95f0495b0a957049530a94f0494b0a947049430193b0193a01939019370193601933049310192701926019250086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0083700835008330082f0082d0082b0982a00829068280082700826008250082400823008210081f0081e0081b00817008130481203d6f7756e03d6d03c6b07c6a03c6903c6703c6603c6303c6103c5703c5603c550bb6f07b6b07b670bb6303b5f03b5d03b5b02b5903b5705b5503b5302b5103b4f03b4b03b4703b4301a6f07a6b01a670ba6301a5f01a5d03a5b09a5901a5701a5503a5303a5101a4f03a4b01a4703a4301a3f3523b01a372c2330496f0496b04967049630395f0395d0395b0395a04959049580395703956049550a95403953039510394f0394b03947039430493f0493b04937049330492f0192b01927049230486f0486d0486b0486704865048630385f0385d0385b04859038570485503853038510384f0384b03847038430483f0483b04837048330482f0482d0182b0182704825048230081f0081e0081d03c5d00c5a03c5603c5503c54008390083103d6d00d6a03d6603d6503d6403c6e03c6d00c5e00c5d05b4d02b4905b4502b4101a4d09a4901a4509a410494d0494904945049410484d0484a04849048480b8460484578044048410482d048250081e0081d03d6f07d6e03d6d03d6703d6507d6307d6203c6703c6603c6507c5f7745e07c5d07b6f07b6b07b6707b630cb5f03b5b03b570cb5307b4f05b4d07b4b02b4907b4705b4507b4302b4101a6f07a6b01a6707a6301a5f03a5b01a570ca5301a4f01a4d07a4b09a4901a4701a4507a4307a4101a3f3423b01a372a2330496f0496b04967049630495f0395b03957049530494f0494d0494b0494a04949049480494707946049450a94404943049410493f0493b04937049330492f0192b01927049230486f0486b04867048630485f0485d0385b0385704855048530484f0484d0484b04849048470484504843048410483f0483b04837048330482f0482d0182b0182704825048230081f0081e0081d03d6f03d6e07d6d03c6f03c6e03c6d03c5f03c5e03c5b03c5903c5307c5203c517445003b6f05b6d03b6b02b6903b6703b6503b6302b6107b5f07b5b07b5707b5303b4f03b4b03b4703b4301a6f01a6d03a6b03a6901a6701a6503a6309a6101a5f07a5b01a5707a5301a4f03a4b01a4703a4301a3f3323b01a37282330396f0496d0396b03969039670396503963049610495f0495b04957049530394f0394b03947039430493f0493b04937049330492f0192b01927049230386f0486d0386b03869038670386503863048610485f0485d0485b0485704855048530384f0484d0384b0384703845038430483f0483b04837048330482f0482d0182b0182704825048230081f0081e0081d03c5f03c5e15c5d03b5f03b5b03b5703b530bb4f7334b713470bb4301a5f03a5b01a5703a5301a4f10a4b01a470ba4301a3f3223b01a37272330395f0395b03957039530494f0494b04947049430493f0493b04937049330492f0192b01927049230385f0385b03857038530484f0484d0484b0484a048476b0460484563044048430483f0483b04837048330482f0482d0182b0182704825048230081f0081e0081d6a054736740bc5c02c5005b54048586905401a5c702500a95c0495068044670446f0246f4547056404848660446e0247167402c5c05b4c0bb4001a5c6d2500a95c04950048486504403b5e0bb5d04b4e04b4d0ba3d6a239682350ba310193d10939019350b93100849008410483d0483900835048316a5640194c671400a84c67454685640194c661400a84c0484003d6d07d6a07d6603d656b56403b6e03b6d03b6c07b5e07b5d07b5c04b4e04b4d04b4c0ba3d69239652350ba310193d10939019350b93100849008410483d04839008350483103b4f03b4b03b4703b4303a4f03a4b03a4703a436223f6023b5e237592330194f0394b01947039430193f5513b01937531330192f3112b01927241230384f0384b03847038430483f0083b00837008330482f0482b04827048230481f0181b01817048136256460564 17 131071 7 127 11 2047 20 1048575
def cc_46_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb091ab0a3a3d0e880e9ccaa71049b02a5d1e974025c8195e2a2c5789439ecf179639ad715dfad54c64c7190e473e8a0d2cf2b72888ca18f283eca0fa003b860ee003788001bc0000 0x7e7e03e7d03e7507e7203d7603d75a056e07d6d05c7e07c7a05c7907c7805c7607c7205c719247005c6e03c6a03c660cc6205c5e05c5d05c5c07c5a05c599f45805c5605c5505c5407c5205c5107c5005b5d02b5905b5502b5104b4e04b4d01a5d09a5901a5507a5101a4d05a4901a4509a410795d049590a955049510294e0294d0293e0493902932049310085d0085900855008510084e0084d0084c00849008450584200841068400081e0481203d6e03d6907d6203d619b56005b6e07b6a05b6605b6203b5e03b5a03b5603b5202b4e04b4a03b4602b4201a3d09a3901a3509a310294e0494902942049410293d0393902935039310083d0083900835008310081e0481203e7e07e7d03d7e03d7d03d6e03d6907d6203d619a56003c7e05c7d05c7c03c7a03c7903c7803c7603c7503c7403c7205c719d47005c6e07c6a05c6607c6203c5e03c5a03c5603c5205b7d02b7903b7502b7104b4e04b4d01a7d03a7901a7509a7101a4d05a4901a4509a410a97d0397903975049710294e0294d0293e0493902932049310087d0087900875008710084e0084d0084c00849008450584200841068400081e048129645a05c5615b5a05b560d95a0a9560294e0494902942049411285a008560081e0481203d6e15d6d03c6e03c6a03c6903c6803c6603c6205c619b46005c5e9945a05c560bc529535a05b5604b4e04b4d01a4d05a4901a4509a410d95a0a9560294e0294d0293e0493902932049311285a008560084e0084d0084c00849008450584200841068400081e0481203b6815b600083c068309967405b7803b7003b6807b6005b5412858008540083c0683003b6e05b6a05b6603b6205b5e03b5a03b5607b5202b4e04b4a04b4602b4201a3d09a3901a3509a310293d0493902935049310083e0083d0083c00839008351283200831068300081e0481296460956740bc700cc6005c5c0bc5005b540d9580a954128580085403e7d07e7a07e7603e759a67403d7e03d7d07d6e07d6d05c7e07c7a05c7907c7805c760bc7205c710bc7005c6e03c6a05c6903c6803c660cc6205c610cc6005c5e05c5d05c5c9845a05c599745805c5605c5505c540bc5205c510bc5005b5d9435a02b5902b5805b5605b5505b5402b5104b4e04b4d01a5d09a5901a5509a5101a4d05a4901a4509a410a95d0d95a04959049580a9560a9550a954049510294e0294d0293e0493902932049310085d1285a0085906858008560085500854008510084e0084d0084c00849008450584200841068400081e048120bd6e07d6d05c5d05c5503b6a03b6607b560bb5509a5907a510795d0a9550081e048120bd6f07d6b9256907d670bd630bd6105c6f05c6d02c6b05c6705c6502c6305c5f02c5b05c5702c5305b6f05b6e05b6d0bb5f0cb5e0bb5b03b5a0bb5703b560bb530bb5202b4f02b4e04b4b04b4a05b4704b4602b4302b4201a6f07a6b0ea6901a670ba630ba6101a5f0ea5b01a570ea5301a4f05a4b01a4702a4301a3f01a3d0ba3b09a3901a3701a350ba3309a310a96f0a96d0496b079670a965049630a95f0495b0a957049530294f0494b00947029430293f0293d0493b049390a9370293504933049310a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b0081700813048120cd6e03d6d03c5d05c5507b6a07b6603b560cb5509a5903a510395d0a9550081e0481203d6f9056e0cd6b03d670cd630cd6205c6f02c6b05c6702c6305c5f05c5d02c5b03c5705c5502c530cb6f0bb6e0cb6b07b6a0cb6707b660cb630bb6205b5f05b5e05b5d02b4f02b4e04b4b04b4a05b4704b4602b4302b4201a6f0ea6b01a670ea6301a5f03a5b0ea5901a570ca530ca5101a4f05a4b01a4702a4301a3f01a3d0ca3b09a3901a3701a350ca3309a310a96f0496b0a967049630a95f0a95d0395b039570a955049530294f0494b00947029430293f0293d0393b039390a9370293504933039310a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b008170081304812a256f9e56b9c5679356305c6f05c6e05c6b07c6a05c6705c6605c639146205c5f05c5e05c5b03c5a05c5703c5605c538f45205b6f02b6b05b6702b6305b5f02b5b05b5702b5304b4f04b4e04b4d01a6f0ea6b01a670ea6301a5f0ea5b01a570ea5301a4f01a4d05a4b05a4901a4701a4505a4309a4101a3f05a3b01a3702a330a96f0496b0a967049630a95f0495b0a957049530294f0294e0294d0293f0293e0493b049390293302932049310a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084e0084d0084c0084b008490084700845008430584200841068400083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481210e7e03e7d07d7a03d7903d7603d7103d6603d6503c6d02c6905c6502c6101b6d01b6901b6501b6101b4e09b420ba7e07a7a07a7609a7203a6e03a6d03a6c03a6a09a6909a6803a6609a6516a6403a6203a6103a6003a5e03a5a03a5603a5202a4e05a4a05a4602a4201a3e04a3d0396d049690a965039610193a01939019360493101926019250086d0086900865008610083d008350082d0982a0082906828008260082500824008210081e0481207e7e03e7d03e7507e7203d7603d7510d6e07d6d05c5d02c5905c5502c5101b5d01b5901b5501b5101b4e09b4207a7e07a7a07a7607a720ca6e03a6a03a6609a6207a5e07a5d07a5c07a5a09a5909a5807a5609a5516a5407a5207a5107a5002a4e05a4a05a4602a4201a3e04a3d0795d049590a955049510193a01939019360493101926019250085d0085900855008510083d008350082d0982a0082906828008260082500824008210081e0481203e7e07e7d03d7e03d7d03d6e03d6907d6203d618a56005c7d02c7903c7502c7101b7d01b7901b7501b7101b4e09b4203a7e09a7d16a7c03a7a03a7903a7803a7603a7503a7403a7209a7109a7007a6e07a6a07a6607a6203a5e03a5a03a5603a5202a4e05a4a05a4602a4201a3e04a3d0a97d0397903975049710193a01939019360493101926019250087d0087900875008710083d008350082d0982a0082906828008260082500824008210081e0481203d6e10d6d09b5a01b5601b4e09b4203a6e03a6a03a6603a620ba5e09a5a10a5609a5202a4e05a4a05a4602a4201a3e04a3d0193a01939019360493101926019251085a008560083d008350082d0982a0082906828008260082500824008210081e0481203e7d07e7a07e7603e758a67403d7e03d7d07d6e07d6d05c5d02c5905c5502c5101b5d09b5a01b5909b5801b5601b5501b5401b5101b4e09b420ba7e07a7a07a7609a720ca6e03a6a03a6609a620ba5e09a5d0ba5c09a5a09a5909a5810a5609a5516a5409a5209a5109a5002a4e05a4a05a4602a4201a3e04a3d0a95d049590a955049510193a01939019360493101926019250085d1085a0085906858008560085500854008510083d008350082d0982a0082906828008260082500824008210081e0481202e7e02e7d03d6d14d6903d6505d6107c7a02c7905c7602c7105c6605c6501b6d05b6a01b6909b6801b6601b6501b6401b6101b4e02b420ba7e07a7a07a7609a7205a6e05a6d05a6c05a6a09a6909a6805a6609a6516a6405a6205a6105a607e25e03a5a03a5609a5202a4e05a4a05a4602a4201a3e04a3d0596d049690a965049610193a01939019360493101926019250086d0086900865008610083d008350082d0982a0082906828008260082500824008210081e0481202e7e02e7d03d7d05d7903d7514d7105c7e05c7d05c6e02c6907c6202c6101b7e01b7d01b7c01b7901b7505b7201b7109b7001b4e02b4205a7e09a7d16a7c05a7a05a7905a7805a7605a7505a7405a7209a7109a7007a6e07a6a07a6607a627c25e03a5a03a5609a5202a4e05a4a05a4602a4201a3e04a3d0a97d0497905975049710193a01939019360493101926019250087d0087900875008710083d008350082d0982a0082906828008260082500824008210081e0481210d7e05d7a07d7605d7202d6e02d6d03c6a02c6903c6602c6103c5603c5501b5d05b5a01b5909b5801b5601b5501b5401b5101b4e02b428327e07a7a07a7609a720ca6e03a6a03a6609a6205a5e05a5d05a5c05a5a09a5909a5805a5609a5516a5405a5205a5105a5002a4e05a4a05a4602a4201a3e04a3d0595d049590a955049510193a01939019360493101926019250085d0085900855008510083d008350082d0982a0082906828008260082500824008210081e0481203e7e07e7a03e7610e7202d6e02d6d03c6e05c6d03c5e02c5903c5202c5101b6e01b6d01b6c01b6901b6503b6201b6109b6001b4e02b428127e07a7a07a7609a7203a6e09a6d16a6c03a6a03a6903a6803a6603a6503a6403a6209a6109a6003a5e03a5a03a5603a5202a4e05a4a05a4602a4201a3e04a3d0a96d0396903965049610193a01939019360493101926019250086d0086900865008610083d008350082d0982a0082906828008260082500824008210081e048120bc6c05c688446405c6009a4801a4407d780bd7003d6c8256803d640bd6001a5c09a5009d6f09d6e09d6d0bc6f07c6b07c670bc630bc5f03c5d0bc5b0cc590bc5703c550bc530bc510bb6f07b6b07b670bb630bb5f05b5d0bb5b02b590bb5705b550bb5302b518334f0fb4b813470fb4301a6f01a6b01a6901a6701a6301a6101a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f01a4b01a4701a4301a3f01a3e01a3b01a3701a3309a320a96f0a96d0496b079670a965019630195f0195d0495b04959019570195501953019510a94f0494b0a947049430a93f0493b0a937049330092f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b008170081304812 18 262143 7 127 11 2047 20 1048575
def cc_46_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe111b7322d411b1aebb91b6c342a792a68eb8c1c6221c7fd19ee2272d1995eb5d3096f0b539092ac745e99178045219138244218eb4b2d3b47e6d123ac3a9c05f18168203844001c 0x4e7e04e7d03d7d07d7903d750cd7107c7e05c7dbf47c05c7a05c7905c7807c7605c7507c7405c7205c7105c7007c6e05c6a07c6605c6202c5e02c5d05b7e05b7d05b7c02b7905b7507b7202b7102b7003b5a02b5903b5602b5103b4603b4501a7d07a7901a7509a7101a4d09a4901a4505a410797e0a97d0796e0496907962049610594d049490a945049410087e0087d0087c00879008750787200871068700084d0084900845008410081e0481203c6e04c6a03c6603c6203c5e02c5a02c5603c5203b5e02b5903b5202b5105b4d02b4905b4502b4101a4d09a4901a4509a410796e0496907962049610a94d0394903945039410084d0084900845008410081e0481204e7e04e7d03d7e03d7d03d7c07d7a03d7907d7803d7603d7503d7407d7203d71bd57003d6e07d6a03d6607d6203c7d03c7903c7503c7102c5e02c5d05b7d02b7905b7502b7103b5e05b5d03b4e02b4903b4202b4101a7d07a7901a7509a7103a5e01a5d01a5c03a5901a5503a5209a510ea500797e0a97d0796e0496907962049610a95d0395903955049510087e0087d0087c00879008750787200871068700085d0085900855008510081e0481204d6f04d6e04d6d07c6f03c6d07c6b07c6907c6703c6507c63c046107c5f07c5b07c5707c5307b6f05b6d07b6b02b6907b6705b6507b6302b6107b5f07b5b07b5707b53be34f11b4bbc34711b4301a6f01a6d07a6b07a6901a6701a6507a6309a6101a5f07a5b01a5707a5301a4f0ea4b01a470ea4301a3f0ea3b01a370ea330796f0796e0a96d0795f0795e0495b049590495307952049510a94f0494b0a947049430a93f0493b0a937049330a92f0192b01927049230086f0086e0086d0086c0086b008690086700865008630786200861068600085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813048120ad6f0ad6e0ad6d03c6f07c6b0cc6903c670bc630bc6103c5f03c5d0bc5b04c5903c5703c5504c5304c510bb6f07b6b07b670bb630bb5f05b5d0bb5b02b590bb5705b550bb5302b510cb4f03b4b03b470cb4301a6f07a6b01a670ba6301a5f01a5d0ba5b09a5901a5701a550ba5309a5101a4f03a4b01a470ca4301a3f0ea3b01a370ea330a96f0a96d0496b079670a965049630395f0395d0495b049590a9570395504953049510094f0394b03947049430a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481202e7e02e7d03d6d0cd6903d6505d610bc7e07c7a07c760ac7205c6e05c6d05c6c05c6a0ac690ac6805c660ac651ac6405c6205c6105c6004c5e04c5d07b7a02b7905b7602b7105b6605b6505b4d02b4905b4502b4101a6d09a6901a6505a6101a4d09a4901a4509a410596d049690a965049610395a04959039560495103946039450086d0086900865008610084d0a84a0084906848008460084500844008410081e0481202e7e02e7d03d7d05d7903d750cd7105c7e0ac7d1ac7c05c7a05c7905c7805c7605c7505c7405c720ac710ac7007c6e07c6a07c6607c6204c5e04c5d05b7e05b7d05b6e02b6907b6202b6105b4d02b4905b4502b4105a7e01a7d01a7c05a7901a7505a7209a710ea7001a4d09a4901a4509a410597e0a97d0a97c04979059750597204971049700395a04959039560495103946039450087d0087900875008710084d0a84a0084906848008460084500844008410081e0481203d6f0cd6b03d670cd630ac6fba46e0ac6b07c6a0ac6707c660ac630ac6204c5f04c5e04c5db936f11b6bb836711b630cb5f03b5b03b570cb530ab4f05b4d0ab4b02b490ab4705b450ab4302b4101a6f0ea6b01a670ea6301a5f03a5b01a570ca5301a4f01a4d0aa4b09a4901a4701a450aa4309a4101a3f0ea3b01a370ea330a96f0496b0a967049630395b0395a04959039570395604953049510394703946039450a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084d0084b0a84a00849068480084700846008450084400843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481203d6f03d6d03d6b03d6703d6503d6303c6f03c6e03c6d03c5f03c5e03c5b03c5a03c5703c5603c5303c520bb6f07b6b11b6907b670bb630bb6103b5f03b5b03b5703b530bb4f05b4d0bb4b02b490bb4705b450bb4302b4101a6f07a6b0ea6901a670ba630ba6101a5f03a5b01a5703a5301a4f01a4d0ba4b09a4901a4701a450ba4309a4101a3f0ea3b01a370ea330a96f0a96d0496b079670a965049630395f0395b00957039530a94f0a94d0494b049490a9470a94504943049410a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481202c6e03c6a03c6602c6203c5e03c5a03c5603c5202b6902b6105b4d02b4903b4502b4101a4d09a4901a4509a410a94d0494905945049410084d0084900845008410081e0481202e7e02e7d03d7e07d7a03d760bd7203d6e03d6d03d6c05d6a03d69b556803d6603d6503d6405d6203d6105d6003c6d03c6903c6503c6103c5e03c5d07b7a02b7905b7602b7105b6605b6503b5e05b5d05b5c02b5903b5503b5202b5102b5001a6d09a6901a6505a6101a5d03a5901a5509a510596d049690a965049610395e0a95d0394e0394903942049410086d0086900865008610085e0085d0085c00859008550385200851068500081e0481203c6e02c6a02c6603c6203c5e03c5a03c5603c5205b6e02b6907b6202b6105b4d02b4903b4502b4101a4d09a4901a4509a410395e0395903952049510a94d0494905945049410084d0084900845008410081e0481202e7e02e7d03d7e03d7d03d7c05d7a03d7905d7803d7603d7503d7405d7203d71b357003d6e07d6a03d6607d6203c7d03c7903c7503c7103c5e03c5d05b7e05b7d05b6e02b6907b6202b6105b5d02b5903b5502b5105a7e01a7d01a7c05a7901a7505a7209a710ea7001a5d03a5901a5509a510a97d0497905975049710395e0a95d0394e0394903942049410087d0087900875008710085e0085d0085c00859008550385200851068500081e0481203d6f03d6e03d6b07d6a03d6703d6603d63b656203c6f03c6b03c6703c6303c5f03c5e03c5db436f11b6bb236711b6303b5f05b5d03b5b02b5903b5703b5503b5302b5103b4f03b4b03b4703b4301a6f0ea6b01a670ea6301a5f01a5d03a5b03a5901a5701a5503a5309a5101a4f03a4b01a4703a4301a3f0ea3b01a370ea330a96f0496b0a967049630395f0395e0a95d0394f0394e0394b039490394303942049410a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085e0085d0085c0085b008590085700855008530385200851068500084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b008170081304812af67e03e7d07d7a03d7903d7603d7103d6603d6502c6d02c6902c6502c610bb7e02b7a07b7602b7203b6e02b6d03b6c02b6a02b6902b6803b6602b6517b6402b6202b6102b6003b5e02b5a03b5602b5202b4e02b4d01a6d09a6901a6503a6101a3d09a3901a3502a310396d049690a965039610294a04949029460294102936059350086d0086900865008610083d0283a0083906838008360083500834008310081e0481203e7402c5805c540bb5c02b5817b5402b500685800854068380083407e7e03e7d03e7507e7203d7603d75af56e07d6d02c5d02c5902c5502c5107b7e02b7a07b7602b720cb6e02b6a03b6602b6207b5e02b5d07b5c02b5a02b5902b5807b5602b5517b5402b5202b5102b5002b4e02b4d01a5d09a5901a5507a5101a3d09a3901a3502a310795d049590a955049510294a04949029460294102936059350085d0085900855008510083d0283a0083906838008360083500834008310081e0481203e7e07e7d03d7e03d7d03d6e03d6907d6203d61ac56002c7d02c7902c7502c7103b7e02b7d17b7c02b7a02b7902b7803b7602b7503b7402b7202b7102b7007b6e02b6a07b6602b6203b5e02b5a03b5602b5202b4e02b4d01a7d03a7901a7509a7101a3d09a3901a3502a310397e0a97d0a97c03979039750397204971049700294a04949029460294102936059350087d0087900875008710083d0283a0083906838008360083500834008310081e0481203d6e15d6d02c5aab45603b6e02b6a03b6602b620bb5e02b5aa935602b5202b4e02b4d01a3d09a3901a3502a310396e039620294a04949029460294102936059351285a008560083d0283a0083906838008360083500834008310081e04812ab67402c5c0bb4c02b4012848008440685800854a967402c5c0685800854128480084403e7d07e7a07e7603e75ac67403d7e03d7d07d6e07d6d02c5d02c5a02c5902c58aa45602c5505c5402c510bb7e02b7a07b7602b720cb6e02b6a03b6602b620bb5e02b5d0bb5c02b5a02b5902b58a835602b5517b5402b5202b5102b5002b4e02b4d01a5d09a5901a5509a5101a3d09a3901a3502a310a95d049590a955049510294a04949029460294102936059350085d1285a0085906858008560085500854008510083d0283a0083906838008360083500834008310081e0481202d6f02d6e02d6d0bc6f07c6b07c670bc630bc5f03c5d0bc5b0cc590bc5703c550bc530bc5102b6f02b6b02b6902b6702b6302b6102b5f02b5d02b5b02b5902b5702b5502b5302b5102b4f02b4b02b4702b4301a6f07a6b01a670ba6301a5f01a5d0ba5b09a5901a5701a550ba5309a5101a4f0ea4b01a470ea4301a3f02a3b01a3702a330a96f0a96d0496b079670a965049630595f0595d0495b049590a9570595504953049510a94f0494b0a947049430093f0293b02937029330a92f0192b01927049230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481203d6f0cd6b03d670cd630cc6f0bc6e0cc6b07c6a0cc6707c660cc630bc6202c5f02c5e02c5d02b6f02b6b02b6702b6302b5f02b5b02b5902b5702b5302b5102b4f02b4d02b4b02b4902b4702b4502b4302b4101a6f0ea6b01a670ea6301a5f03a5b01a570ca5301a4f01a4d0ca4b09a4901a4701a450ca4309a4101a3f02a3b01a3702a330a96f0496b0a967049630a95f0a95d0395b039570a955049530594f0594d0394b039490a9470594504943039410093f0293b02937029330a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b008170081304812b056fae56bad567a756302c6f02c6b02c6702c6302c5f02c5b02c5702c5302b6fa636e02b6b02b6a02b6707b6602b6302b6202b5fa535e02b5b02b5a02b5703b5602b5302b5202b4f02b4e02b4d01a6f0ea6b01a670ea6301a5f0ea5b01a570ea5301a4f02a4b01a4702a4301a3f01a3d02a3b09a3901a3701a3502a3302a310a96f0496b0a967049630a95f0495b0a957049530294b0294a04949029470294602943029410293702936059350a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0283a00839068380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008130481203d6903d6105b6e05b6a05b660bb6203b5e03b5a03b5603b5202b4e04b4a03b4602b4201a3d09a3901a3509a310293d0393902935039310083d0083900835008310081e04812a067e03e7d07d7a03d7903d7603d7103d6603d6505c7e07c7a05c760bc7203c6e03c6d03c6c03c6a05c69a346803c6605c6505c6403c6203c6103c6003c5e03c5a03c5903c5803c5603c5205c519045003b6d02b6905b6502b6104b4e04b4d01a6d09a6901a6503a6101a4d05a4901a4509a410396d049690a965039610294e0294d0293e0493902932049310086d0086900865008610084e0084d0084c00849008450584200841068400081e048120083c0683003e7407c780bc7003c680cc6005c5ca145805c540bc5002b5805b54049580a95406858008540084c0684007d6e07d6205b6e03b6a03b6605b6205b5e03b5a03b560bb5202b4e04b4a04b4602b4201a3d09a3901a3509a310293d0493902935049310083d0083900835008310081e04812 18 262143 7 127 11 2047 20 1048575
def cc_46_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd1a7d342ec90b92bfe0a835f47c9fbef06faf39ead9ea0f52749e92b523d9a84d55fd2c7d441f5007ce0ddbb06cd45aa915c9c569914c5c4f8f1309b4a1421f12846eb039c4001c 0x3d6f0cd6b03d670cd63e346f0fc6be14670fc630cc5f03c5b03c570cc5301b6f01b6b01b6701b6301b5f01b5d01b5b03b5a01b5701b5601b5501b4f01b4e01b4b01b4701b4309b4209a6fdf26e09a6b07a6a09a6707a6609a6309a6201a5f01a5e01a5d09a4f02a4e09a4b05a4a09a4705a4609a4302a4201a3f01a3e03a3d0e96f0d96b0e9670d9630c95f0395b039570c9530e94f0d94b0e9470d9430193f0193b01937019330992f0992d0992b04929099270a92508923049210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081e0081b00817008133601210e7e03e7d07d7a03d7903d7603d7103d6603d6503c6d03c6a02c6902c6803c6605c6505c6402c6101b6d01b6901b6501b6101b4e01b4d01b4502b420ba7e05a7a07a7605a7203a6e03a6d03a6c03a6a05a6905a6803a6605a6513a6403a6203a6103a6003a5e03a5a03a5603a5201a4601a4501a3e02a3d0396d049690a965039610592d049290a925049210086d0086900865008610082d0082900825008210081e3501207e7e03e7d03e7507e7203d7603d7510d6e07d6d05c5d07c5a02c5902c5805c5605c5505c5402c5101b5d01b5901b5501b5101b4e01b4d01b4502b4207a7e05a7a07a7605a720ca6e03a6a03a6605a6207a5e05a5d07a5c05a5a05a5905a5807a5605a5513a5405a5205a5105a5001a4601a4501a3e02a3d0795d049590a955049510592d049290a925049210085d0085900855008510082d0082900825008210081e3401203e7e07e7d03d7e03d7d03d6e03d6907d6203d61da56005c7d02c7903c7502c7101b7d01b7901b7501b7101b4e01b4d01b4502b4203a7e05a7d13a7c03a7a03a7903a7803a7603a7503a7403a7205a7105a7007a6e05a6a07a6605a6203a5e03a5a03a5603a5201a4601a4501a3e02a3d0a97d0397903975049710592d049290a925049210087d0087900875008710082d0082900825008210081e3301203d6e10d6d09b5a01b5601b4e01b4d01b4502b4203a6e03a6a03a6603a620ba5e05a5a10a5605a5201a4601a4501a3e02a3d0592d049290a925049211085a008560082d0082900825008210081e3201203e7d07e7a07e7603e75da67403d7e03d7d07d6e07d6d05c5d02c5905c5502c5101b5d09b5a01b5909b5801b5601b5501b5401b5101b4e01b4d01b4502b420ba7e05a7a07a7605a720ca6e03a6a03a6605a620ba5e05a5d0ba5c05a5a05a5905a5810a5605a5513a5405a5205a5105a5001a4601a4501a3e02a3d0a95d049590a955049510592d049290a925049210085d1085a0085906858008560085500854008510082d0082900825008210081e2f01205d6f05d6e05d6d0bc6f07c6b07c670bc630bc5f03c5d0bc5b0cc590bc5703c550bc530bc5105b6f05b6d02b6b05b6705b6501b6301b5f01b5d02b5b02b5901b5701b5501b5301b5105b4f02b4b05b4702b4301a6f01a6b01a6901a6701a6301a6101a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f01a4b01a4701a4301a3f01a3e00a3b01a3701a3302a320b96f0796b079670b9630b95f0a95d0b95b049590b9570a9550b953049510e94f0d94b0e9470d9430293f0593b05937029330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131381203d6f0cd6b03d670cd630cc6f0bc6e0cc6b07c6a0cc6707c660cc630bc6205c5f05c5e05c5d05b6f02b6b05b6702b6305b5f05b5d02b5b03b5705b5501b5301b4f01b4d02b4b02b4901b4701b4501b4301b4101a6f01a6b01a6701a6301a5f01a5b01a5901a5701a5301a5101a4f01a4d01a4b01a4901a4701a4501a4301a4101a3f01a3e00a3b01a3701a3302a320e96f0d96b0e9670d9630c95f0395b039570c9530c94f0a94d0c94b049490c9470a9450c943049410293f0593b05937029330192f0192b01927019230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b008170081313812dd56fdc56bdb567d956305c6f02c6b05c6702c6305c5f02c5b05c5702c5301b6f01b6b01b6701b6301b5f01b5b01b5701b5301b4f01b4e01b4d01b4701b4501b4302b4205a6fd826e05a6b05a6a05a6707a6605a6305a6205a5fd725e05a5b03a5a05a5703a5605a5305a5201a4701a4601a4501a3f01a3e02a3d0e96f0d96b0e9670d9630e95f0d95b0e9570d9530294f0594b05947029430193f0193b01937019330592f0592d0592b04929059270a92505923049210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081e0081b00817008132e0120bd6e02d6a02d6602d6207c6a03c6602c5d02c5903c5502c5102b5d01b5901b5501b5101a6e09a6201a5d01a5901a5501a510a95d049590a955049510085d0085900855008510081e2d01210e7e03e7d07d7a03d7903d7603d7103d6603d6502c6d02c6a02c6902c6803c6602c6505c6402c6101b7e09b7201b6d03b6a01b6909b6801b6601b6501b6401b6101b5e03b5201b4d02b4a01b4601b450ba7e02a7d0ba7c02a7a07a7602a7507a7402a7203a6e02a6d03a6c02a6a02a6902a6803a6602a65d526402a6202a6102a6003a5e02a5a03a5602a5201a4e01a4d01a3e02a3d0396d049690a965039610993d019350292d049290a925029210086d0086900865008610082d0282a0082906828008260082500824008210081e2c01203d6d03d6502c6e02c6a03c6602c620bc5e02c5a02c5602c5202b4d01b4901b4501b4101a5e09a5201a4d01a4901a4501a410a94d049490a945049410084d0084900845008410081e2b01207e7e03e7d03e7507e7203d7603d7510d6e07d6d02c5d02c5a02c5902c5807c5602c5505c5402c5101b7e07b7201b6e09b6201b5d07b5a01b5909b5801b5601b5501b5401b5101b4d02b4a01b4601b4507a7e02a7a07a7602a720ca6e02a6d0ca6c02a6a03a6602a6503a6402a6207a5e02a5d07a5c02a5a02a5902a5807a5602a55d325402a5202a5102a5001a4e01a4d01a3e02a3d0795d049590a955049510993d019350292d049290a925029210085d0085900855008510082d0282a0082906828008260082500824008210081e2a01207d6d02d6902d6502d6103c6d02c6902c6502c6101b6d01b6902b6501b6101a6d01a6901a6501a610a96d049690a965049610086d0086900865008610081e2901203e7e07e7d03d7e03d7d03d6e03d6907d6203d61cf56002c7d02c7902c7502c7101b7e01b7d01b7c01b7901b7503b7201b7109b7001b6e07b6201b5e03b5201b4d02b4a01b4601b4503a7e02a7dd127c02a7a02a7902a7803a7602a7503a7402a7202a7102a7007a6e02a6dc926c02a6a07a6602a6507a6402a6203a5e02a5dc725c02a5a03a5602a5503a5402a5201a4e01a4d01a3e02a3d0a97d0397903975049710993d019350292d049290a925029210087d0087900875008710082d0282a0082906828008260082500824008210081e2801203d6e10d6d01b6e03b6201b5e09b5201b4d02b4a01b4601b4503a6e02a6a03a6602a620ba5e02a5d0ba5c02a5a10a5602a55ce25402a5201a4e01a4d01a3e02a3d0993d019350292d049290a925029211085a008560082d0282a0082906828008260082500824008210081e2701203c5e02c5201a5e03a5201a4e09a4201a3d02a3a01a3601a350992d01925cd04a008460081e26012cd56409a400084403d6d07d6a07d6603d65ce56403c6e02c6a02c6602c6207c5e02c5a02c5602c5202b4d01b4901b4501b4101a6e09a6201a5e09a5201a4e01a4d01a4901a4509a4201a4105a4001a3d02a3a01a3601a350a94d049490a945049410992d019250084dcc04a0084906848008460084500844008410081e2501203e7d07e7a07e7603e75cf67403d7e03d7d07d6e07d6d02c5d02c5902c5502c5101b7e09b7201b6e09b6201b5e01b5d01b5c01b5901b5509b5201b5109b5001b4d02b4a01b4601b450ba7e02a7a07a7602a720ca6e02a6a03a6602a620ba5e02a5d0ba5c02a5a02a5902a5810a5602a55cb25402a5202a5102a5001a4e01a4d01a3e02a3d0a95d049590a955049510993d019350292d049290a925029210085d1085a0085906858008560085500854008510082d0282a0082906828008260082500824008210081e2001203d6e0bd6d03c6e03c6d03c5e03c590bc5203c510bc5002b6902b6101a6901a610a96d039650081e1f01202d6f02d6e02d6d0bc6f0bc6d07c6b07c67c94650bc630bc5f03c5d0bc5b0cc590bc5703c550bc530bc5101b6f02b6b02b6902b6702b6302b6101b5f01b5d01b5b01b5902b5702b5501b5301b5102b4f02b4b02b4702b4301a6f01a6b01a6901a6701a6301a6101a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f01a4b01a4701a4301a3f01a3b01a3700a330b96f0b96d0796b079670e9650b9630b95f0a95d0b95b049590b9570a9550b953049510e94f0d94b0e9470d9430293f0293b02937029330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131e01203d6e07d6d03c6e0cc6d07c5e07c5907c520cc510bc5002b6902b6101a6901a610a96d039650081e1d01203d6f0cd6b0cd6a03d67c75660cd630cc6f0bc6e0cc6b07c6a0cc6707c660cc630bc6202c5f02c5e02c5d02b6f02b6b02b6702b6301b5f02b5b02b5902b5702b5302b5101b4f01b4d01b4b01b4902b4702b4501b4301b4101a6f01a6b01a6701a6301a5f01a5b01a5901a5701a5301a5101a4f01a4d01a4b01a4901a4701a4501a4301a4101a3f01a3b01a3700a330e96f0d96b0e9670d9630c95f0c95d0395b039570e9550c9530c94f0a94d0c94b049490c9470a9450c943049410293f0293b02937029330192f0192b01927019230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131c012d456fd256bd0567ca56302c6f02c6b02c6702c6302c5f02c5b02c5702c5301b6f01b6e01b6b01b6701b6309b6201b5f01b5e01b5b01b5701b5309b5201b4f01b4d01b4b02b4a01b4701b4601b4502a6fc826e02a6b02a6a02a6707a6602a6302a6202a5fc625e02a5b02a5a02a5703a5602a5302a5201a4f01a4e01a4d01a3f01a3e02a3d0e96f0d96b0e9670d9630e95f0d95b0e9570d9530294f0294b02947029430193f0993d0193b0193701935019330292f0292d0292b04929029270a92502923029210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0282a00829068280082700826008250082400823008210081f0081e0081b00817008130201203d6f0bd6e07d6b03d670bd630bd620bc6f04c6e07c6b03c6a03c6703c6604c6304c620ac5f0ac5e0ac5d0bb6f07b6b07b670bb630cb5f03b5b03b570cb530cb4f05b4d0cb4b02b490cb4705b450cb4302b4101a6f07a6b01a670ba6301a5f03a5b01a570ca5301a4f01a4d0ca4b09a4901a4701a450ca4309a4101a3f0ea3b01a370ea330096f0496b07967049630a95f0a95d0395b039570a955049530794f0794d0394b039490a9470794504943039410a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481204e7e04e7d03d6d0cd6903d650ad610bc7e05c7a07c7605c720ac6e05c6d0ac6c05c6a05c6905c680ac6605c6519c6405c6205c6105c6002c5e02c5d05b6d02b6905b6502b6103b5a02b5903b5602b5103b4603b4501a6d09a6901a6509a6101a4d09a4901a4505a410797a04979079760497107966079650594d049490a945049410086d0a86a0086906868008660086500864008610084d0084900845008410081e0481204e7e04e7d03d7e07d7a03d760bd7203d6e03d6d03d6c0ad6a03d6919d6803d6603d6503d640ad6203d610ad6003c6d03c6903c6503c6102c5e02c5d05b6d02b6905b6502b6103b5e05b5d03b4e02b4903b4202b4101a6d09a6901a6509a6103a5e01a5d01a5c03a5901a5503a5209a510ea500797a04979079760497107966079650395e0a95d0a95c03959039550395204951049500086d0a86a0086906868008660086500864008610085d0085900855008510081e0481204d6f04d6e04d6d0bc6f07c6b07c670bc630ac5f03c5d0ac5bc44590ac5703c550ac530ac510bb6f07b6b07b670bb630ab5f05b5d0ab5b02b590ab5705b550ab5302b51c334f11b4bc234711b4301a6f07a6b01a670ba6301a5f01a5d0aa5b09a5901a5701a550aa5309a5101a4f0ea4b01a470ea4301a3f0ea3b01a370ea330496b0796a04969079670796604963049610795707956079550a94f0494b0a947049430a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085d0085b0a85a00859068580085700856008550085400853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481203d6f07d6b07d6a03d6707d6607d6303c6f03c6e04c6b04c6a07c6704c6607c6303c6207c5f07c5e07c5d07b6f07b6b07b6707b630cb5f03b5b11b5903b570cb530cb510cb4f05b4d0cb4b02b490cb4705b450cb4302b4101a6f07a6b01a6707a6301a5f03a5b0ea5901a570ca530ca5101a4f01a4d0ca4b09a4901a4701a450ca4309a4101a3f0ea3b01a370ea330796f0496b00967049630a95f0a95d0395b039570a955049530a94f0a94d0394b039490a9470a94504943039410a93f0493b0a937049330a92f0192b01927049230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130481205d6e04d6a04d6605d6203c5d02c5903c5502c5103b5d02b5903b5502b5102b4902b4101a5d09a5901a5509a510a95d0495905955049510085d0085900855008510081e04812 18 262143 7 127 11 2047 20 1048575
def cc_46_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9bedf2af9e3ab6c41e7812e2f579dceb8b7e3e691d6c45bd6ef3abebe53b8499db519f3a259c403907c484e5a61c193312e2553a49adf114c21bcda2ab9c4e4e078c80d042109301c4980071 0x3d6f0bd6e07d6b03d670bd630bd620bc6f05c6e07c6b03c6a03c6703c6605c6305c6202c5f02c5e02c5d02b6f02b6b02b6700b6302b5f02b5b02b5902b5702b5302b5102b4f02b4d02b4b02b4902b4702b4502b4302b4101a6f07a6b01a670ba6301a5f01a5d03a5b01a5701a550ca5301a4f01a4d0ca4b09a4901a4701a450ca4309a4101a3f02a3b01a3702a330b96f0796b079670b9630c95f0395b039570c9530c94f0a94d0c94b049490c9470a9450c943049410293f0293b02937029330f92f0192b01927089230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813480120bd6f07d6b07d670bd6302c6f02c6d02c6b02c6a02c6707c6602c6502c5f02c5b02c5702c5302b6f05b6e02b6d02b5ffe35e02b5b02b5a02b5703b5602b5302b5202b4f02b4e02b4d01a6f07a6b01a670ba6301a5f0fa5b01a570fa5301a4f02a4b01a4702a4301a3f01a3d02a3b09a3901a3701a3502a3302a310b96f0796b079670b9631195f0d95b119570d9530294f0294b02947029430293f0293d0293b04939029370a93502933029310f92f0192b01927089230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008134701205d6f05d6e05d6d03c6f07c6b0cc6903c670bc630bc6103c5f03c5d0bc5b02c5903c5703c5502c5302c5105b6f05b6d02b6b05b6705b6502b6303b5f03b5d02b5b02b5905b5703b5502b5302b5100b4f02b4b03b4702b4301a6f07a6b01a670ba6301a5f01a5d0ba5b09a5901a5701a550ba5309a5101a4f03a4b01a470ca4301a3f05a3b01a3702a330b96f0796b079670b9630b95f0a95d0b95b049590b9570a9550b953049510c94f0394b039470c9430293f0593b05937029331092f0192b01927089230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134601203d6f0cd6b03d670cd6305c6ffc46e05c6b05c6a05c6707c6605c6305c6202c5f02c5e02c5d05b6f02b6b05b6702b6302b5b03b5a02b5903b5703b5602b5302b5103b4703b4603b4501a6ff326b01a67ee26301a5f03a5b01a570ca5301a4f01a4d05a4b09a4901a4701a4505a4305a4101a3f05a3b01a3702a33c316f0d96bbe1670d9630c95f0395b039570c9530594f0594d0594b04949059470a94505943049410293f0593b05937029338612f0192b01927089230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134501202d6f02d6e02d6d03c6f03c6d03c6b03c6703c6503c6303c5f03c5d03c5b03c5903c5703c5503c5303c5102b6f02b6b02b6902b6702b6302b6102b5f02b5d02b5b02b5902b5702b5502b5302b5102b4f00b4b02b4702b4301a6f07a6b0fa6901a670ba630ba6101a5f01a5d0ba5b09a5901a5701a550ba5309a5101a4f03a4b01a4703a4301a3f02a3b01a3702a330b96f0b96d0796b07967119650b9630b95f0a95d0b95b049590b9570a9550b953049510394f0394b03947039430293f0293b02937029330f92f0192b01927089230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134401203d6f03d6b03d6703d6302c6f02c6b02c6702c6302c5f03c5e02c5d02c5702c5502c5302c5202b6ffa36e02b6b02b6a02b6707b6602b6302b6202b5703b5602b5502b4f02b4e02b4d01a6f0fa6b01a670fa6301a5f03a5b01a5703a5301a4f02a4b01a4702a4301a3f01a3d02a3b09a3901a3701a3502a3302a311196f0d96b119670d9630395f0395b03957039530294f0294b02947029430293f0293d0293b04939029370a93502933029310f92f0192b01927089230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008134301203d6f03d6d03d6b03d6703d6503d6303c6f03c6e03c6d03c5f03c5e02c5b02c5a03c5702c5603c5303c5205b6f05b6d02b6b05b6705b6502b6303b5f02b5b00b5702b5305b4f05b4d02b4b02b4905b4705b4502b4302b4101a6f07a6b01a670ba6301a5f03a5b01a5703a5301a4f01a4d0ba4b09a4901a4701a450ba4309a4101a3f05a3b01a3702a330b96f0796b0d969079670b9630b9610395f0395b03957039530b94f0a94d0b94b049490b9470a9450b943049410293f0593b05937029331092f0192b01927089230086f0086b008690086700863008610085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134201203c5f03c5b03c5703c5305b5f02b5b05b5702b5303b4f02b4b00b4702b4309a5f09a5b09a5709a5301a4f02a4b03a4703a4301a3f05a3b05a3702a330e95f0d95b0e9570d9530394f0394b03947039430293f0593b05937029330992f0992b09927089230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134101203d6f03d6e03d6b07d6a03d6703d6603d63f856203c6f03c6b03c6703c6302c5f02c5e02c5d05b6f02b6b05b6702b6303b5f03b5e05b5d03b4f03b4e02b4b02b4902b4303b4202b4101a6ff226b01a67ec26301a5f03a5e01a5d01a5c03a5b03a5901a5701a5503a5303a5209a51f725001a4f03a4b01a4703a4301a3f05a3b01a3702a33c216f0d96bbc1670d9630395f0a95d0395b03959039570395503953049510394f0394b03947039430293f0593b05937029338512f0192b01927089230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008134001202d6f02d6e02d6d03c6f07c6b0cc6903c670bc630bc6103c5f03c5d0bc5b05c5903c5703c5505c5305c5102b6f02b6b02b6902b6702b6302b6102b5f02b5d02b5b02b5902b5702b5502b5302b5102b4f02b4b02b4700b4301a6f01a6d07a6b01a6701a650ba6301a5f01a5d0ba5b09a5901a5701a550ba5309a5101a4f03a4b01a470ca4301a3f02a3b01a3702a330b96f0796b079670b9630b95f0a95d0b95b049590b9570a9550b953049510c94f0394b039470c9430293f0293b02937029330f92f0192b01927089230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008133f01203d6f0cd6b03d670cd6302c6f02c6b02c6702c6302c5f02c5d02c5b02c5a02c5703c5602c5502b6ff536e02b6b02b6a02b6707b6602b6302b6202b5f05b5e02b5d02b4f02b4e02b4d01a6f0fa6b01a670fa6301a5f03a5b01a570ca5301a4f02a4b01a4702a4301a3f01a3d02a3b09a3901a3701a3502a3302a311196f0d96b119670d9630c95f0395b039570c9530294f0294b02947029430293f0293d0293b04939029370a93502933029310f92f0192b01927089230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008133e01207d7e05d7a07d7605d7202d6e02d6d03c6a02c6903c6602c6103c5603c5501b7e01b7d01b7507b7201b5d01b5901b5501b5101a7601a750ca6e03a6a03a6607a6205a5e05a5d05a5c05a5a07a5907a5805a5607a5510a5405a5205a5105a5002a4e05a4a05a4602a4201a3e07a3d0595d049590a955049510792d049290a925049210085d0085900855008510082d0082900825008210081e1181203e7e07e7a03e7607e7202d6e02d6d03c6e05c6d03c5e02c5903c5202c5101b7e01b7d01b7507b7201b6e01b6d01b6c01b6901b6503b6201b6109b6001a7601a7503a6e07a6d10a6c03a6a03a6903a6803a6603a6503a6403a6207a6107a6003a5e03a5a03a5603a5202a4e05a4a05a4602a4201a3e07a3d0a96d0396903965049610792d049290a925049210086d0086900865008610082d0082900825008210081e1181203d6f07d6b07d6a03d6707d6601d6303c6f03c6e01c6b01c6a01c6701c6601c6301c6207c5f07c5e07c5d07b6f07b6b07b6707b630cb5f03b5b03b570cb530cb4f05b4d0cb4b02b490cb4705b450cb4302b4101a6f00a6b01a6701a6301a5f01a5b01a5901a5701a5301a5101a4f01a4d01a4b01a4901a4701a4501a4301a4101a3f01a3b01a3701a330796f0796b07967079630c95f0395b039570c9530c94f0a94d0c94b049490c9470a9450c943049410e93f0d93b0e9370d9330192f0192b01927019230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008133d01207d6f07d6b07d6707d6307c6f07c6b07c6707c63f345f0fc5bf24570fc5301b6f01b6e01b6d01b6701b6501b6307b6201b5f01b5b01b5701b5301b4f01b4b01b4701b4301a6701a6601a6507a5ff125e07a5b03a5a07a5703a5607a5307a5207a4f02a4e07a4b05a4a07a4705a4607a4302a4201a3f01a3e07a3d0796f0796b07967079630e95f0d95b0e9570d9530e94f0d94b0e9470d9430193f0193b01937019330792f0792d0792b04929079270a92507923049210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081e0081b00817008133c01201c6e05c6a01c6601c6202c5e03c5a03c5602c5203b5a03b5603b4d02b4903b4502b4101a4d01a4901a4501a410a94d049490a945049410084d0084900845008410081e118120bd7e05d7a07d7605d7202d6e02d6d03c6a02c6903c6602c6103c5603c5501b7d07b7a01b7601b7501b5d05b5a01b5909b5801b5601b5501b5401b5101b4e02b4201a7e01a7d0ca6e09a6d0ca6c03a6a03a6609a6503a6409a6205a5e05a5d05a5c05a5a09a5909a5805a5609a55ef25405a5205a5105a5002a4e05a4a05a4602a4201a3e07a3d0595d049590a955049510992d049290a925049210085d0085900855008510082d0082900825008210081e1181201d6e01d6a03d6601d6202c5d03c5902c5503c5105b5d02b5905b5502b5107a6a01a6601a5e01a5d01a5c01a5901a5507a5201a5101a3e02a320a95d049590a955049510085d0085900855008510081e1181203e7e07e7a03e760be7202d6e02d6d03c6e05c6d03c5e02c5903c5202c5101b7d07b7a01b7601b7501b6e01b6d01b6c01b6901b6503b6201b6109b6001b4e02b4201a7e01a7d03a6e09a6ded26c03a6a03a6903a6803a6603a6503a6403a6209a6109a6003a5e09a5deb25c03a5a03a5603a5503a5403a5202a4e09a4d02a4c05a4a05a4605a4505a4402a4201a3e07a3d0a96d0396903965049610992d049290a925049210086d0086900865008610082d0082900825008210081e1181203d6e0bd6203c5e0cc5d03b5e05b5d05b4e02b490cb4202b4101a5e01a5903a5201a5109a5001a3e02a320081e1181203d6f0bd6e01d6b03d670bd630bd6201c6f01c6e01c6b01c6a03c6703c6601c6301c6209c5f09c5e09c5d0bb6f07b6b07b670bb630cb5f0cb5d03b5b03b57eb3550cb530cb4f05b4d0cb4b02b490cb4705b450cb4302b4101a6f01a6b01a6700a6301a5f01a5b01a5901a5701a5301a5101a4f01a4d01a4b01a4901a4701a4501a4301a4101a3f01a3e01a3b01a3701a3309a320b96f0796b079670b9630c95f0395b039570c9530c94f0a94d0c94b049490c9470a9450c943049410e93f0d93b0e9370d9330192f0192b01927019230086f0086b00867008630085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081e0081b00817008133b0120bd6f07d6b07d670bd630bc6f07c6b07c670bc63ee45f0fc5bec4570fc5301b6f01b6d01b6b07b6a01b6701b6601b6501b5f01b5b01b5701b5301b4f01b4e01b4b01b4701b4309b4201a6f01a6e01a6d09a5fea25e09a5b03a5a09a5703a5609a5309a5209a4f02a4e09a4b05a4a09a4705a4609a4302a4201a3f01a3e07a3d0b96f0796b079670b9630e95f0d95b0e9570d9530e94f0d94b0e9470d9430193f0193b01937019330992f0992d0992b04929099270a92508923049210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081e0081b00817008133a01202e7e02e7d03d6d03d6903d6503d6107c7a02c7905c7602c7105c6605c6501b6d01b6901b6501b6101b5e01b5d01b5503b520ba7e03a7a07a7603a7205a6e03a6d05a6c03a6a03a6903a6805a6603a6514a6403a6203a6103a6001a5601a5502a4e03a4a05a4602a4201a3e03a3d0596d049690a965049610392d049290a925039210086d0086900865008610082d0082900825008210081e1181202e7e02e7d03d7d03d7903d7503d7105c7e05c7d05c6e02c6907c6202c6101b7e01b7d01b7c01b7901b7505b7201b7109b7001b5e01b5d01b5503b5205a7e03a7d14a7c03a7a03a7903a7805a7603a7505a7403a7203a7103a7007a6e03a6a07a6603a6201a5601a5502a4e03a4a05a4602a4201a3e03a3d0a97d0497905975049710392d049290a925039210087d0087900875008710082d0082900825008210081e1181203d6f03d6e03d6d03c6f03c6d03c6b03c6703c6501c6301c5f01c5d03c5b03c5901c5701c5501c5301c510bb6f07b6b07b670bb630bb5f05b5d0bb5b02b590bb5705b550bb5302b5103b4f03b4b03b4703b4301a6f01a6b01a6901a6701a6301a6101a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f00a4b01a4701a4301a3f01a3b01a3701a330b96f0796b079670b9630b95f0a95d0b95b049590b9570a9550b953049510394f0394b03947039430e93f0d93b0e9370d9330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008133901203d6f03d6b03d6703d63e846f0fc6be74670fc6303c5f03c5b03c5703c5301b6f01b6b01b6701b6301b5f01b5e01b5d01b5701b5501b5303b5201b4f01b4b01b4701b4303a6fe626e03a6b03a6a03a6707a6603a6303a6201a5701a5601a5503a4f02a4e03a4b03a4a03a4705a4603a4302a4201a3f01a3e03a3d0e96f0d96b0e9670d9630395f0395b03957039530e94f0d94b0e9470d9430193f0193b01937019330392f0392d0392b04929039270a92503923039210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081e0081b00817008133801202d6e07d6a07d6602d6203c5d01c5901c5501c5107b6a05b6605b5d02b5905b5502b5101a5d01a5901a5501a510a95d049590a955049510085d0085900855008510081e1181202e7e02e7d03d6d0cd6903d6505d6107c7a02c7905c7602c7105c6605c6501b6d05b6a01b6909b6801b6601b6501b6401b6101b5d03b5a01b5601b5501b4e02b420ba7e09a7d0ba7c07a7a07a7609a7507a7409a7205a6e05a6d05a6c05a6a09a6909a6805a6609a65e426405a6205a6105a6001a5e01a5d02a4e05a4a05a4602a4201a3e03a3d0596d049690a965049610992d049290a925049210086d0086900865008610082d0082900825008210081e1181202d6d07d6902d6507d6101c6d01c6903c6501c6105b6d02b6905b6502b6101a6e01a6d01a6c01a6901a6503a6201a6103a4a01a4601a3e02a320a96d049690a965049610086d0086900865008610081e1181202e7e02e7d03d7d05d7903d750cd7105c7e05c7d05c6e02c6907c6202c6101b7e01b7d01b7c01b7901b7505b7201b7109b7001b5d03b5a01b5601b5501b4e02b4205a7e09a7de227c05a7a05a7905a7805a7605a7505a7405a7209a7109a7007a6e09a6de026c07a6a07a6607a6507a6407a6201a5e01a5d02a4e09a4d02a4c05a4a05a4605a4505a4402a4201a3e03a3d0a97d0497905975049710992d049290a925049210087d0087900875008710082d0082900825008210081e1181205d6e0bd6d05c690cc6105b6e05b6d05b5e02b590bb5202b5101a6e01a6905a6201a6109a6001a3e02a320081e1181209d6f09d6e09d6d01c6f07c6b0cc6903c670bc630bc6101c5f01c5d01c5b01c5903c5703c5501c5301c510bb6f0bb6d07b6b07b67e03650bb630bb5f05b5d0bb5b02b590bb5705b550bb5302b510cb4f03b4b03b470cb4301a6f01a6b01a6901a6701a6301a6101a5f01a5d01a5b01a5901a5701a5501a5301a5101a4f01a4b01a4700a4301a3f01a3e01a3b01a3701a3309a320b96f0796b079670b9630b95f0a95d0b95b049590b9570a9550b953049510c94f0394b039470c9430e93f0d93b0e9370d9330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b008170081337012 19 524287 7 127 11 2047 20 1048575
def cc_46_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x37a67d11b310e7b73a2bd3faac9289c39d2aa6e8c9748e39c7890ae1d8d7e91ddc3c72c89996458db12ced3e59cc0f12359c54f10d6f8006b 0xf5be2cadc03d6d01e3581f1a8078d203c6701e3300f18c078c203c5701e2b00f154176de07b6b03db382ed8c076be03b5d01dad80ad64076ae05b5501da980ad440769e03b4b01da380ed0c034de07a6b00d3382e98c034be01a5d01d2d826964034ae01a5501d2980e9440349e03a4b00d2380e90c0347edd23b00d1bb508cc172de0796b03cb382e58c072be0395d01cad812564072ae0a95501ca980e5440729e0394b01ca380e50d6027e0d93b5109b8364cd1a25e0192b00c9382248c010de0086b0043380218c010be0085d0042d802164010ae00855004298021440109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081e0040d80205c010267901201eb780f5b401ad600d6a01eb380f59807aca03d6401e3780f1b8078da00c5f0062f0031740f6de07b6b03db381ed8c076be03b5b01dab80ed4c1769e05b4d05da580ad241768e05b4505da180ad04034de07a6b00d3381e98c034be03a5b00d2b80e94c0349e01a4d05d258269240348e01a4505d218269040347e10a3b00d1b8428cc0f2de0796b03cb381e58c072be0395b01cab80e54c1729e0a94d05ca58125241728e0a94505ca18125055e27e0d93b5009b8364cc2125e0192b00c9382248c010de0086b0043380218c010be0085b0042b80214c0109e0084d0042582e1280109206848004238021180108a00844004218021040107e0083b0041b8020cc0105e0082b0041380208c0103e0081e0040d80205c010267701201eb781f5b807ada03d6701eb281f58c0fac403c6701e3300f1940f8bf1645e03e2e81edbc0f6d607b6703db1832d7c076b603b57065a981ed3c0b69a07b4b015a481ed1c0b68a07b43015a08069bc0f4d601a6703d3180697c074b601a570652980693c0349a07a4b04d2480691c0348a07a4303d208068fdb847601a376911981e5bc0f2d60796703cb183257c072b603957064a981e53c0f29a0794b024a481e51c1528a07943024a0ab84fc1b2769e13706c99a304bc0325601927044918021bc010d6008670043180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204cec02403d6f01eb701f5b4078de03c6e01e3680f17c078bc03c5b01e2c80f14c0f8a403c5189a2800edbc0b6da03b6b015b480ed9c076ca03b63015b081ed7c0f6b607b5703da980ed3c0769603b4701da18069bc034da03a6b01d3480699c034ca03a6304d3080697c0f4b601a5703d2980693c0749601a4701d218068fdb647601a376811980e5bc152da0396b01cb480e59c072ca03963024b081e57c0f2b60795703ca980e53c072960394701ca1ab44fc1b2769c13706c99a2c4bc0325601927044918021bc010da0086b0043480219c010ca008630043080217c010b6008570042980213c0109600847004218020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204cea02403c5f01e2f057174076be03b5b01dab80ed4c1769f1234b881a382ed0c034be03a5b00d2b80e94c0349e10a4b00d2382e90c0347eda23b00d1bb3c8cc072be0395b01cab80e54c1729e0d94b860a382e50d5827e0d93b4d09b8364cd1425e0192b00c9382248c010be0085b0042b80214c0109e0084b8482500211c0108c008430041f8020ec0106e00833004178020ac0104e008230040f8020780103600817004099d004807adc0bd6d01e3700b188178bc02c5d0162a80b148076dc02b6a01db300ad880b6ac02b55015a700ad340349a01a4500d1e8268e40346a02a31014a6a545140527a049390549a80a4c4170b4008560041e8020e40106a008310040f1cc04807cfa07e7a03f3b00f9d624ce803d7e01ebe81f5b80fada0bc7e016390331b8058c40bc5e0162e82f170058aa02c520162880b140076fc02b7a02dbb00adc80f6dc02b6a01db300ad880b6ac02b5502daa00ad380569a01a5d07d2c806954174a201a4d00d228068f41347201a350151882e5741b2b21195505ca880a5352828a0293d0249c82a4d4052620085d05c2d002166100b0008560042a802150010a20083d0041c8020d4010620081e3900900f5b805ad403d6601eb100f1b8178da02c5e0162e80edb8076c405b5e02dae816d38056920bb42015a0816978034ba01a5c02d2c8069540b4a409a51879280069340348a01a3d00d1a82a574092b205955024a8aac4f40b26a0085d0042c802154010a20b84a00423002078e202403c5e05e2e8069341348a01a3d02d1a82e1280108c0982a00413002078e002403d6d03eb501f59807acb0f56401e3700f1b40f8bc07c5d02da680ad240168a02b4100d2680a9241348a09a4100d1e8168d41729a0d949074a282e5040109a0b84a004248621200108c008450042200210413054008260040f1b404807cfa07e7a03f3b00f9d620ce803d7e016bd0175d807ae405d6e016b500f5980fac403c7e01e3e81f1b80f8da02c5e0162e80b1700b6fc0bb7202db7032d880b6bc05b5d02da7016d340b69802b4905da100ad041768005a5e00d2e8069700b4b201a5502d290269461c4a001a4d085248069141748201a3d00d1a82a574092b205955024a882e5341b2930b14505ca0aa84f40b26a0085d0042c802154010a20084d05c25002124310900084600422802110010820081e3600900f5b807ad403d6601eb100f1b8178da04c5e0262e816d74056b205b55015a8806974134b201a5504d2880e5b8072c40a95e054ae82a538092920b942024a08364e81526c0192a00c93002178010ba0085c0042c802154150a400851034280021341709400846004228021100103c048120162e0131600b8a80dc5002da600ad00034b80ea50054ae0125400b2680084c0342000f9f40fcf407e7601f3ac319d007afc04d7a03ebb00f5c80fadc03d6a01eb301f588078fc03c7d03e3701f1b4098bc04c5d0262e016d74056b205b55015a882ed34236930b34505da0806974134b201a5504d288069341d49201a4505d2082a5f8172e40a96e064b102a578152ba0a94e054a682a530092920b942024a082e5001b2740a93600c95006498010bc0085d0042e002164010aa0a8520042881a1400109a0b84a0042484a1200108c00845004220021040103c0481201e2f80f178178ba03b5f01dad80ed5c076a60bb4f05da582ed1c1768601a5f01d2d80695c074a601a4f05d2580691c1748601a3f0851d8068dc214660395f01cad80e55c072a60b94f05ca582e51c172861293f06c9d84a4dc1b2661092f00c9580649c112460085f0042d80215c070a600847004230021140d07e0683b0341b81a0cc0d05e0182b00c1381a08c0d03e0481e0340d81a05c0d0260481205e3700b188198bc02c5201db700ada80b6cc02b6203daf00ad68076ac02b52015a700ad340349a01a4500d1e8268e40346a02a31014a684a5140527a049390549a80a4c40509a068450041e8160e40106a008310240f01204807ade03d6d03eb581f5a807ace07d6601eb2c25590078de03c6e01e3681f17c0f8bc07c5d05db781edac0f6ce0bb63065af80ed6c076ae0cb5305da782ed34176970834905da3862d14176860bb4100d3781e9ac034ce0ba6300d2f80e96c034ae0ca5300d278069341749610a4900d23806914174860ba4100d1f8428ec0346e10a3305cb781e5ac0f2ce0b963064af80e56c072ae0c95305ca782e534172960d94905ca384a514172860b9410949f8364ec2526e0d933084978064ac0324e08923004378021ac010ce038630042f80216c010ae06853004238021180108a008440341f81a0ec0d06e06833034178060ac0304e068230340f8120780d036068170340981204807ade03d6d03eb581f5a807ace07d6601eb2c4d590078de03c6e01e3681f17c0f8bc07c5d05db781edac0f6ce0bb63065af80ed6c076ae0cb5305da7816d362269602b49869a3816d141768602b4100d3781e9ac034ce0ba6300d2f80e96c034ae0ca5300d278069342149609a4900d238069141748609a4100d1fb648ec0346eca23305cb781e5ac0f2ce0b963064af80e56c072ae0c95305ca782a5341b29604949850a382a51417286049415389f8364ed2626e0d933448978064ac0324e08923004378021ac010ce008630042f80216c010ae0085300427802134010970704a0042481a1200108e008460042280211001086008410041f8020ec0106e00833004178020ac0104e008230040f80207801036008170040994004807ade0bd6e03eb580f59c17ac60bd6205e3780b1b80f8d603c6a01e3380f198058c602c6202e2f8171780b8ba00b6f015b5816d9c056c605b5f02dae80ad6c076ae05b55015a9816d3c0b69a02b4b015a4816d1c0b68a02b43015a08069bc0f4d601a6705d3180697c074b601a570652980693c0349a0ca4b04d2480691c0348a0ca4304d208068fc0b47601a370151982e5bc0f2d60796705cb183257c072b603957064a983253c1529a0c94b024a483251c1528a0c943024a080a4fc0b27605937014998524bc0325601927044918021bc010d6008670043180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204c9e02402d6f016b700b5b4178de07c6b03e3382f18c0b8be03c5d02e2dc151640b8ae03c5502e29817144056d607b6a015b4816d9c0b6cc02b63015b0816d5c0b6ac05b5502da780ad2c0b68e02b4300d3781e9ac034ce0ba6300d2f8069740b4b609a5900d2b8069540b4a605a5100d27ba092c0348ee324300d1f8168ec0346e02a3305cb781e5ac0f2ce0b96302caf8165740b2b60495902cab82a5540b2a6049515c8a783652d6828e0d9430149f8164ec0b26e02933440978064ac0324e08923004378021ac010ce008630042f802174010b6008590042b802154010a6008510042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80207801036008170040993804807ade07d6b03eb500f59c0facc07d6301e3780f1b80b8d605c6a03e338171980f8c603c620162f80b178058ba02b6f005b580ad9c056c602b5f015ad80ad64056ae02b53015a880ad3c0569a02b4b015a480ad1c0568a02b43015a08069bc0f4d601a6703d3180697c074b60fa5900d2b83294c194a201a4f00d2683292c1349201a4700d2283290c1348201a3f0151d8068dc054660796f03cb581e59c0f2c60c95f064ae80e56c072ae11955064a983253c1529a0c94b024a483251c1528a0c943024a080a4fc05276029370149983e4bc0325601927044918021bc010d6008670043180217c010b6008570042980213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204c9a02407d6f03eb581f59c0fac602c6f03e3700b1b4058ce02c650163180b188058be02c5b0162b80b14c056ce05b66015b280ad7e066bc02b5b015ad00ad5c076ac02b53015a900ad3c0569c02b4d00d3781e9ac034ce07a6300d2f83e96c034ae0fa5300d2780a92c0348e02a4300d1f8068f40547609a3900d1b8068d40546602a3103cb781e5ac0f2ce0796308caf83656c232ae0d953014a780a52c0528e029430149f80a4f405276049390149b82a4d4052660293107c978064ac0324e08923004378021ac010ce008630042f80216c010ae008530042780212c0108e008430041f8020f401076008390041b8020d40106600831004178020ac0104e008230040f80207801036008170040993004807ade07d6b03eb500f59c0facc07d6301e3780f1b8058d602c6a03e3380b1980f8c603c6202e2f8171780b8ba05b6f015b5802d9c056c605b5f02dae80ad6c076ae05b55015a9816d3c0b69a02b4b015a4816d1c0b68a02b43015a08069bc0f4d601a6703d3180697c074b601a570652980693c0349a0ca4b04d2480691c0348a0ca4304d208068fc0b47601a370151981e5bc0f2d60796703cb183257c072b60d95901cab83254c192a20c94f054a683252c092920c947054a283250c092820293f02c9d8164dc052661492f00c9580649c112460086f0043580219c010c60085f0042d802164010ae008530042880213c0109a0084b0042480211c0108a00843004208020fc0107600837004198020bc01056008270041180207c0103c0081b0040b80204c9602407c5f03e2d81f15c0f8a605b5f015ad802d5c056a605b4f015a5816d1c0568601a5f0152d81e95c0f4a609a4f04d2582691c1348601a3f02d1d8168dc054660795f03cad81e55c0f2a60e94f06ca583a51c1b2860293f02c9d8164dc052660992f04c9582649c112460085f0042d80215c010a60084f0042580211c010860083f0041d8020dc010660082f0041580209c010460081f0040f00206c0102e008132500900b5bc05adc02d6d02e3780f1b40b8d605c6902e3380f1940b8c70146103e2f81f16c0f8ae07c5302db7816db80b6da05b5f02daf00ad6c056b202b5303da900ad440b69e02b4b02da380ad0c034de05a6e00d368069b00b4d605a6900d338069940b4c605a6204d30c00980034be07a5b00d2b81e94c0349ee724b00d23b8490c0347e05a3b00d1b80a8cc0b2de0a96d02cb58125a40b2ce0596502cb18125840f2be0795b03cab81e54d7029e0d94b590a383650c0527e0593b02c9b80a4cd0e25e0192b00c9382248c010de0086d004358021a4010ce0086500431802184010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081e0040d80205c0102649012 18 262143 7 127 11 2047 21 2097151
def cur_46 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_46_8 (Nat.sub p 256)) (cc_46_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_46_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_46_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_46_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_46_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_46_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_46_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_46_0 p) (Nat.blt p 32)
def f_46 : Nat → Nat × Nat := unpackForestF 0xc5f8b45e00c5b00c5783d648967483b4b8767487d648725083b4785e7485b458394784564843498384a00c5382c5900b5f81b5e00b5b804618026000b577f35e00b537e46e00b4f7d36e00b4b7bd627ba5000b477ab6e00b4378c5f78c5778a5e00a5b77a547545f76a6c7545775b557525e00a537346f734677326e00a4b722646fc6f7127c6fc67703656fa6e00a436bd6f6bd6b6bd676d6746bd636ba6e6ba5e00a3b6aa646356f69a546356b68a7c6356765e746656466d646604a65a546356364c656326e63d666325e00a33614596134f613470095f5e4615fc7c5e34f5ed705e347009575c46e5c36f5c3670094f595625ad685936f59d70593670094752d6f57d6e52d6b52d675467455e745445654e745435652d6352b6e52b5e0093f51c6847d6f50c584fd6e4fc5847d6b4ec7047d674dc604a6744ce744a45a4a4584b4604ae744a35a47d634956947c624856e47c52009373dd6f3dd6b3dd67456743dd633dc6f3dc673dc5f3dc574246440b4f4156840b473da6e3fc643e36f3ec7c3e3673da5e0092f0145f3c0443bc5e0145b0145728d6439e7428b4b36e743756437c543702436a5028b4732d643556432a393356433c543314032a352884629454315642923f305642923b2e5642ec542e140292372d25c2bd642c4542b928292332ad642913b29d6429133288440145327c590135f26b5e0135b2546125260013572435e013532346e0134f2236e0134b20d6220a50013471fb6e013431ea5e0125b1da5e012531ca6e0124b1ba6e0124317d6f17d6b17d671867418d641805417d630123b16a6401d6f15a5401d6b14a7c01d6710e741356410a541156411c541114c1085401d630fc6501a6e0ed6601a5e0245f0245b024570ad640a9480b4540a944024530215f0215b0846c08460021570695c06954021530214f0214b0456804560021470296c02964021430182401233008120003f 9 11
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 fullMask g_46 ep_46 280 bds_46 (dagTraceF fullMask rootStock 10 f_46) (cur_46 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_8 : treeBlockF 256 280 (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) = true := by decide +kernel
theorem nj_46_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_46_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_46_1 h1 h2)
theorem nj_46_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_1 (fun _ h1 h2 => treeBlockF_at nb_46_2 h1 h2)
theorem nj_46_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_2 (fun _ h1 h2 => treeBlockF_at nb_46_3 h1 h2)
theorem nj_46_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_3 (fun _ h1 h2 => treeBlockF_at nb_46_4 h1 h2)
theorem nj_46_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_4 (fun _ h1 h2 => treeBlockF_at nb_46_5 h1 h2)
theorem nj_46_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_5 (fun _ h1 h2 => treeBlockF_at nb_46_6 h1 h2)
theorem nj_46_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_6 (fun _ h1 h2 => treeBlockF_at nb_46_7 h1 h2)
theorem nj_46_8 : ∀ i, 0 ≤ i → i < 280 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := block_join nj_46_7 (fun _ h1 h2 => treeBlockF_at nb_46_8 h1 h2)
theorem nc_46 : ∀ i, 0 ≤ i → i < 280 → (dagCheckNodeV4 fullMask g_46 ep_46 bds_46 280 (dagTraceF fullMask rootStock 10 f_46) cur_46) i = true := nj_46_8
theorem lb_46 : LowerBin fullMask rootStock g_46 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def wg : List Gate := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4276678368 * 2 ^ 32 + 4276650112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276678368 * 2 ^ 32 + 4276650112)) (12 - 1) := by
  rw [show canon fullMask (4276678368 * 2 ^ 32 + 4276650112) = g_46 by decide]
  exact lb_46

end PEqualNP.Outside.L_meta_92888

theorem PEqualNP.Outside.L_meta_92888 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276678368 * 2 ^ 32 + 4276650112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276678368 * 2 ^ 32 + 4276650112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92888.table2_from_lowerBin (4276678368 * 2 ^ 32 + 4276650112) 12 PEqualNP.Outside.L_meta_92888.root_lb PEqualNP.Outside.L_meta_92888.wg 17 rfl PEqualNP.Outside.L_meta_92888.wfits PEqualNP.Outside.L_meta_92888.weval
