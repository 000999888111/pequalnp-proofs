import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128234__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3f333f003f333f003f333f003f333f003f333f003f333f003f333f003f333f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x8f8f8f8f3f3f3f3f8f8f8f8f3f3f3f3f8f8f8f8f3f3f3f3f8f8f8f8f3f3f3f3f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x30f030f333f333f030f030f333f333f030f030f333f333f030f030f333f333f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x8b8f8b8f333f333f8b8f8b8f333f333f8b8f8b8f333f333f8b8f8b8f333f333f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x85858f8f3f3f3f3f85858f8f3f3f3f3f85858f8f3f3f3f3f85858f8f3f3f3f3f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x8855bbff00ff33ff8855bbff00ff33ff8855bbff00ff33ff8855bbff00ff33ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x50f0f00ffffff00050f0f00ffffff00050f0f00ffffff00050f0f00ffffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf030f003f333f000f030f003f333f000f030f003f333f000f030f003f333f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x88858b8f003f333f88858b8f003f333f88858b8f003f333f88858b8f003f333f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(6, 2), (10, 2), (6, 4), (10, 8), (24, 8), (14, 12), (28, 12), (24, 16), (22, 18), (26, 18), (22, 20), (28, 20)]
def r1sG : List Nat := [6, 10, 6, 10, 24, 14, 28, 24, 22, 26, 22, 28]
def r2sG : List Nat := [2, 2, 4, 8, 8, 12, 12, 16, 18, 18, 20, 20]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527343618]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd0afad6572f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80078c64303
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (6, 4), (36, 4), (7, 5), (37, 5), (7, 39), (36, 32), (37, 33), (38, 34), (37, 39), (38, 39)]
def r1sG : List Nat := [6, 7, 6, 36, 7, 37, 7, 36, 37, 38, 37, 38]
def r2sG : List Nat := [2, 3, 4, 4, 5, 5, 39, 32, 33, 34, 39, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763737602]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6db469c3
  | 4, 0 => 0xb6f5a4a5b2f4a1b59b5b931976e5fe7b3e9727f529f1a578059a1708
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc000000cc8800000088ff00000000f0000000f0f000000000c0000000c0aa000000aa
  | 0, 1 => 0xf0000000fa0000000a05500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x460a4436944368443604360744365443104
  | 5, 0, 0 => 0x43604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x57a57052fa8ffffa8a57572
  | 0, 1 => 0x572a8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fe43c42fc0c7cc40c40d72
  | 0, 1 => 0x383c7028d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(6, 2), (10, 2), (7, 3), (11, 3), (6, 4), (36, 4), (7, 5), (37, 5), (7, 39), (10, 8), (11, 9), (11, 43), (14, 12), (44, 12), (15, 13), (45, 13), (15, 47), (36, 32), (37, 33), (38, 34), (42, 34), (37, 39), (38, 39), (42, 40), (44, 40), (45, 41), (42, 43), (45, 47), (46, 47)]
def r1sG : List Nat := [6, 10, 7, 11, 6, 36, 7, 37, 7, 10, 11, 11, 14, 44, 15, 45, 15, 36, 37, 38, 42, 37, 38, 42, 44, 45, 42, 45, 46]
def r2sG : List Nat := [2, 2, 3, 3, 4, 4, 5, 5, 39, 8, 9, 43, 12, 12, 13, 13, 47, 32, 33, 34, 34, 39, 39, 40, 40, 41, 43, 47, 47]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [16557350715906]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 16
  | 5 => 44
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7d906e2d508a95ef
  | 4, 0 => 0xfe43e478e7ec86bbd4252393d229ad97c775e1e8c0419e8eb3e8b79086dc9d8062a931e9426c26de4250f9c63c6e9e5e3073de3b0f68c6200307b1bb00c8cdc7
  | 5, 0 => 0xfa0b22b5f76f7d66f4051e9bf2898410ef520e6ce7d665d6e7bb38bedd229a27dd076d0fcb6b1e10c6197f3cc20ac5b3c1e5e1ecbd2214a9b855a192b55e8a67a6cab6eca50bafd7a3ae237098fa57c19504ed759107ddc88d6f8c528a3f56048a2428ec86541219859250037b86ccb6744376e46ce020e06b6a5fa75d0c34a757be753e546b45054617139e45bacdb1340b6e8c3370cdf61c85056e19fcdcbd137fdc2e0f49110e014a570f012f29f7
  | 6, 0 => 0xf2e99ebdec19ac9cd975ad84d37ae575cec1e1d5cb56f506983672418151f4be7f3856a27bde9db26bca2ef049b826cb499cf9b33f42ac8c3c6da0a32c66de410bf0396e058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0bbbb00000000333300003333fcfc00000000aaaa0000aaaaf0f000000000ccc00000ccc0aaaa00000000
  | 0, 1 => 0xf0f00000c0c0888800008888ffff00000000aaa00000aaa0fff00000fff0cccc0000ccccfff000000000ff000000ff00
  | 0, 2 => 0xff330000ff33ffff0000f0f055550000555588800000888000000000ffff0f0f00000f0f333f0000333ffcfc0000fcfc
  | 0, 3 => 0xf0000000fbbbb0000bbbbc0c00000c0c0444400004444ffff0000cccccccc00000000fafa00000000aaaa0000ffff
  | 0, 4 => 0xfafa0000fafaeeee0000eeeeffff0000aaaafff00000ff00555500000000ffc00000ffc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1010cc20403
  | 4, 0, 0 => 0x3470554342043434705441c10d343410d2420728643470d14350043420f2804347040434704e42c4283434704c42c2280424704342071854
  | 5, 0, 0 => 0x3481ca714828349356c81da0d4d5c70c552191ca0d4d20729853481d5154d2d0283500d1c10d0d2c70c553571ca0d481c3153558808a0d4d203152534b1ca014d2c728e5
  | 5, 0, 1 => 0x2c91ca0d4d2c729553601ca0d4d2c7043534b08a0d5b20728052072954d4d20a552520708a014b1ca0d353472837d4d20700553481ce154d2ca0d253481ca794d2107435
  | 5, 0, 2 => 0x3483ca0d4d1ca04353621ca0d481ca613534b1ca31481ca013520728e4d4d20a012534828e494d2072a153481de15481072835
  | 6, 0, 0 => 0x3481ca683600d20a0d25348407283634894728363481e428363481ca0d3600d2070c558cd207283600d207280500d20728e53481ca0c566cd20728363481c228363481ca0d2600d207295558d2072836
  | 6, 0, 1 => 0xd2c728353481ca74360081ca0d35
  | 7, 0, 0 => 0xd2072835
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdb7f8faac9a828164d4141ffea0a0512e6e66dba82829b2bebea248080
  | 0, 1 => 0xdb7f8fa80053533ffd4140a25cdccfffffffd3657d7fffd4141f91fe0a
  | 0, 2 => 0xfdbff557fffc7d6bb464660014d4c000afaf9240382964d4141fffffff
  | 0, 3 => 0x2c9fb7b2092a2ab4d81213fffffffd36000036dd4140a25dfdf
  | 0, 4 => 0x36dffbfbefddfdfffff6f67ffffaaabb44041fd9ff5f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc30f8f87f9c240070dede1c790900f32e6e6618404038c21201e650900
  | 0, 1 => 0xc30808071842433ffe1201e61cdc0ff0fff871e4243ffc21201f81fe00
  | 0, 2 => 0xfc3ff787fffe7c03346467c6109000007b7f9e78383c73dedffc79f9ff
  | 0, 3 => 0xf0007ff9ffff30c202000180003fff8487f1e42403cca1201e65ffff
  | 0, 4 => 0x3ccbfbf9e7dcdcffffe6e67f87fc003340001fe1ff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 29
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd380044e340b6e8c110b18a4
  | 5, 0 => 0xfbccc997f4a9f5c1ec5e1b31ec42ee19d4683e24ce512dc7cc33711ec4efad0fa835d8cba23286429c2ab6e09c0f89c88f55c2028f3bf5cc8de871797c1ba1ea7b282dd77167d63b5ba028a85802747a3b576e7931b9e72c2f9f757d2be83d9922c0355e22616193213471ea1e84921818d17288
  | 6, 0 => 0xe9475e4de2354b11ddfd62dfdb303c9fd0d157b6bcaa8a54a7be4e76a2db35a48dc9fe8e67219c70578aea253c08d0233b576e7914f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc010040100021000e1000a10006100000018410000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x110
  | 5, 0 => 0x22872320608702251426022540432
  | 6, 0 => 0x2200000000220
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (6, 4), (36, 4), (7, 5), (37, 5), (7, 39), (49, 17), (22, 18), (23, 19), (51, 19), (22, 20), (52, 20), (23, 21), (53, 21), (23, 55), (36, 32), (37, 33), (49, 33), (38, 34), (51, 35), (37, 39), (38, 39), (49, 48), (52, 48), (51, 50), (54, 50), (51, 55), (53, 55), (54, 55)]
def r1sG : List Nat := [6, 7, 6, 36, 7, 37, 7, 49, 22, 23, 51, 22, 52, 23, 53, 23, 36, 37, 49, 38, 51, 37, 38, 49, 52, 51, 54, 51, 53, 54]
def r2sG : List Nat := [2, 3, 4, 4, 5, 5, 39, 17, 18, 19, 19, 20, 20, 21, 21, 55, 32, 33, 33, 34, 35, 39, 39, 48, 48, 50, 50, 55, 55, 55]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 21
  | 4 => 321
  | 5 => 959
  | 6 => 479
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf30fd520ea5988cbd693bb14d6874b2bb6d85db5a63907e99f01a6749eccf174996af660973e27f49577d4c09213bd97915f01348296cbf47760dc5a436e1e8e42eb63e72500efca23e4f02c2175821f19a5e3b0
  | 4, 0 => 0x3fe749773f220d953c8410f23bb21de23b0e72143ab4eef43a4cb97938df1cc636f15fa0360fe8f43591c8b6312c96e12ed12c382eb41f052d00d8e22b93b5bc2aa3fb7a28f833cd2872085f2783491b266c492c26375fd0259904a423c4174d22583d992223543d221da37e21db3a6c21ce2d6c1e1b2b531dc029e31bd85fa21a5ccd571a39ce8f19578771193ec8a31857faaa161f34ef12d41dd51196c1561048f3300ff264cc0f6b5d320f2197cd0e9e39b00e07ba870cada8290ca8aa7e0b8805a60b853f2b0b5d2c430a56720809da95ce09bce4140884288808589a8608364f4f073a68b80595ab3a057cec6c05217bb603a855c60202e08a009126f1
  | 4, 1 => 0x729373cf71734a056f9e9b026f5cc1b26ea8502a6dfe6a8c6dcfb60d69e7ca0e697ec84b6856e69067dbf8e56795f43a675acca1671e622b6616b44165bda46e6440446463fcd6ae63d3f64f63c7ed52639f414f632c47f361f6586261a998db616740a960aed5496067a7175fb2cc905f246c055e8178e95e7d9e6d5e3aaf6a5d8b1d775d741f095cd9c8d55c1cd0a45bb8340e5ba7397d5aa591995a808c5459373a25590c6cc4565e366a55e8882c55e0864d549636ca5305560b52abf21d526b14ca4fba681f4e52413e4dddd40b4d4c2aaf4d0997844a421f8a49feb1d449c9c878495e422747691bcf43ef70a64365fd2f41184eed40e6d204405526bf
  | 4, 2 => 0x9ee678af9dcbc4709beb0ee09b902fdc9b7d34d19b660aef985139cd96e5767195b988d695370c8d9500288394a938d8937a8b359379af49932af61592c7526c91f7eef090fe304490742a92905e62659046ab178f8b19d08e82c32c8e40ec328e07d10f8ddd47d98dd2e7b38d96422f8cb4ff918c8e88be8c329f848b2ecd548af9e3f889b0242888f15e3d86c5545885655436848130db82abc046822ae94a817f4853817f0ff78103f6587e83b14b7e79d7847e0b5a397dbe38257db398b57cb5ff9a7c96e64e7baaad907ae07d8f7a65cbf17a2f01117a21a9dc797442f778d6dd6378b99c6778a1f40776de4a427637edb0761af57e735ef57572f0e576
  | 4, 3 => 0xd762e04cd6fe83a2d69923bad5f9a79ed2bd242ed283fb47d0f58b1ed0e80579d0af09a0cfbbcf90cf7780c8cf69a1a3cdc965a8cd9eebb7cd592c51cd2f8950cce0d53fcc9e7d0dcbba233cca98c0d4ca802896c93ab0edc933b74cc7540d08c5ba14ecc5882f32c2af2b77c0f69152c0d6807cbebc09d7bea1d60ebd0c5298bcf75e45bcc274e9baeec8a3ba078971b8b0cf84b5795beeb4da3179b3ae30f5b2a05833b0573b86af9a2c0caf5f00deadfebbedac3e6395ab757f15ab2bbddfaab54157a925c25fa7843f0ca74cc8d5a4a17022a46b1487a408f257a3c1a460a38929fda1f29bdba1bf7c6aa17e7d7ba15c5b91a004e9df9fe282299fad98cd
  | 4, 4 => 0xfca4bc81fafd6694fac8b194f8b95dacf8a82107f890b0eef8759449f848971df7f01081f7e232faf6be9664f6b3d794f62c3897f55fb79ef5092f3ff4e7608cf477bc68f433f5f6f42b6423f4264efbf403391af286b3e3f273b2f1f25a564ef20ecfa6f209bd10efc0fe5eef703036ef6c7c31eec89c4bedca04fbed951b9fec62042ce9c6387ee9941d9be932990ce92b2f64e65fc17de6155f67e5c0d937e4864777e451877de3a5c78ce37eb3dee33c5bace2a697a7e1f42fd4e1ca88f4e1bd6185e17ec7b6e17883c2e15231e2e0d83036df33dd6bdef18539dec5f737de928c14dca8836ada36547cda15b277d8f1a42dd841bf32d8104249d7bb7746
  | 4, 5 => 0xff0b67d3
  | 5, 0 => 0x1276ce2312467b4a12055132119f723911927a61114f0cab1146bda3113c3c0a11273dce1122086510f5bde410f1d9f410d7a64f0f818b240f436fd70f2c4d770f2a95460eb976a60e5085a70e452ce90e18d6390dfea2940ddb20840dad28ec0d751e1b0d62c6d60cfbf0ec0cbe33e30cada8290ca993c10c8ccfdc0c6a6c1c0b021cc90a89c31b09e2f46609b3cc210994d831093d03770917f06308f96f7a08f2517d08384d0a063eeca805d05ce205c1dd8705b921df05403aea052d4db3051f508404d7f95f04b9995203906a07033abe2902d7914902b4d260024781550246cc45019e40ac01956e55016319e6015eb3840134656700759248005678fc
  | 5, 1 => 0x256e08412568f76424dba2e9247b00f4245b622a244e0cab242293fe2400a81123e0024c236d2b7b2353c8c423509a0c234dadd522f0795f22efc92a22b2576922583d992223543d2207092021eba97d219d163e216f93cc211e20f120c86a5d2038e4381fb5d19e1faf63de1f3d77f01e8a45221e53e9e01e2da31e1ddebc9f1ce39b121c04c67b1ab2d6281a8253111a684655194efeab191372301908bf1518bc6d4d189a0d1f17bf4ef517b9423b16ea88c316e4cd0215f2d63e15bdd65d15b37dcc15a639431587127d155adeb5152e2ee21469ba5e1468a5b214452103143063f313f8c96b13ee39281358686112d41dd512a25c25129b5c1a128a177d
  | 5, 2 => 0x38d168df38cb61ae38c0978a38077d9938061f7c37c5f83236ce09ea36c8e324360fe8f435dba9d8344df4d83448ccb633f5062f33dede7b331161b33204c87931d366d83142b99530d2d2b9304642882ffdf6432fe3c29e2fc3c6682f1c6dbd2f18bbbe2e5118262e06b6102d52b0622cf66f122c6ee3252c1f76d02bcc0d812bcad2352ba7bc6c2b9a21522b98188d2b722a3e2b6561c32b2db2552a8d84812a6e6b3529bbdf9d29a1abf8295b6973294d813b2943c1132903475a28c1df9d282ad8bf282aa7352781370e274a1f2e271a449826e2dbe226cc887026c8a83d2691214e267978ee26375fd0262ccc7f2626b19025b22e8925aac75325920885
  | 5, 3 => 0x4c157ede4b8491d24b7a95a34b750dfd4b5cadd04b0585dc4af737b14a5965254a3a2afc4a2961d34a04d56a49c9c87849841e5748a8bb0448a191e8481ce87147dd2a7c473b92dd45e172d84595430f45773634452ca5b1451f143f4496132a44922d72429e327941f758e941aa34c641027afc40f4de6840cbe54640945f28408207974054e6b93ffe2af53fe1672a3fc733853f56d2733f46211b3f1e552e3e74b4bf3e6c27083e5066413e32fd0d3dfc5dad3dd7c4523d8074df3d5487063ccaadba3cc9a0b23c52540c3c4c391d3c3ed71a3bd91e993baa6c9a3b9bb1043b7c5d123b66fee43b3215883ad960f23a9efbed398cd4653968c4c039629e7d
  | 5, 4 => 0x5cb136db5beb59115be7dd6a5be4a66a5b9cbdc15a8bd8b15a540e8a5a15e87c59d89bbc59c8594459c6339f595a05b95933722a5878d24c587074db581ce076577b0acf5751e74e5727b52f570ef66156ca3ecb5656b7a256438df555e3ffba55d0801f55792764555bc3f35552449a553a5fbb55163ec654b51dcc549a3c4c546467d0543b2fd653d20a035337137652e9da2652bebc6452b0563652a023a95242996e522e8dbb51cff42751992947518777d75160d89950a5490950a067ed505e0fbb505c0d9f504f65d950272443501b709c4fca20c24f1985b84eae918e4e0da4434d851db44d6270b14d2f17ee4d1a4d744d12d25f4cf391774c79ad07
  | 5, 5 => 0x695c9b03693ad1dd6930561c692d08b768a4844f689fac86689743fa6868587a682b9c8168111a2b67c4a8ba67ba10b06798c3196767fbfc67608b7f675f81676753d87e674657da66f7fc726691cc4566197533660cc8c265d667ab65bd97206560836d653816706511c49064b919b664867dac644044646413b8fa63f25c0d63d1786163c7ed5263b8c88a63a4b49862d889c362ce50fd62cc3056629e144b6293645d624e2400621b0d4b6200f7c161a998db616740a9612e150261039b11610071f160f5bed6607c6a07606e434360540f9e5ffcb8d45fba60a25ee665c65ec720115eb46a675df5e72a5dc512305d5546bd5d3b13185d2389a85cdf3025
  | 5, 6 => 0x7a096c2379f0b30a79ebcb45793a32817907a52b78c683c778b8ebea78a6f33a78a1f40778859327786c7d5f786084617825724277eaf6d177cd987e779a7cf27784ccb97727156276f51400761af57e758780a67507b14c74b90b07746e15777466c36a743abcb47420890f7402dfe5739778b97335e43e72efed3671657eef70aba9966fad35486f96465b6f3b75226ee5a3856eae05636d6cc1456d6441f56d4a7b906d156df96cf22bba6c8eea8a6c7176086c2ebfa46c17089f6c148bff6c060c726bda81c26bab61f26b9eaef16b6c3f126ae991666ae7457c6ae3d77f6ad0d2986acd08e66ab1e2ec6a99f9d06a3f098c6a270277698e8923695e56f8
  | 5, 7 => 0x870268b686fc4d1886dbd9a486c92914867c960d8606257785bf05a8859b0d8784f3f3ed8475679b8450b99f843fdd79842609f783fb41df83a1276a837425e983626563834a3581833f9bf382d12b8b829a1c39827b6f3c822b93ff81a269b4812a12a28102913780bddeb98094a915805b802e7fc925a97fc1187e7fbb5cbd7fa26b817f98d7e77f63236e7ed8df057ecd10057ec965f97e36a1b87de3d0bc7de0bd8c7dc689e77d8508f47d831f5f7d4f05af7d2ae7d87cf232537cd6ae9d7cc9b6c57cb753d27c7c7d757c030c487be0a8e67baf49e17b97dc4c7b71ebd57b296e967b26855a7ab85a267a7e43917a7e29127a7601f47a65cbf17a51aa6e
  | 5, 8 => 0x964f0e9d96190a0396057ef695ba55549581597b94da4caa94cf060b9474cd539470b10d945a99ae94562056943bf17e940885de93ff14a993b1f77a937d1ace93748d3c93679564930bf53a92467a1192290c6491cbbd5891b0b5529182f193914f98d090e5ba3590d03caf90c64117908e91a98f5008a98f29b6c98f1cbef18f0f97828eae608f8ea467df8e860bee8e8002748e69d4458e0a4e468dd2e7b38d6568828c46f8e98c43bb368c329f848bda43a38b2571978af9e3f88a8c64c78a85bf7d8a4af6148a4878738a44650f8a3b357b8a2849c889b02428897b2ed48946aa64885206a2880dd9638803442187dc6bc287b3cd1e878fc9a48767e874
  | 5, 9 => 0xabce984aabb943fbab49fdafaa6e0a29aa0d13c0a9fff9b7a9f927b5a9589752a904ac4ca8793428a870f9f4a8699bf7a84e93f1a78d518da726f5fca6eb16c0a6e1a8fea6aafb69a6a5c40da68d8beaa6511791a644f84ba5f089a4a59acd1aa5734c35a542467ea52d3158a4961b4ba46164eda408a543a403bd7ea3b31e4fa3b0f620a398ed3ea38af00fa29a487aa2864727a202e90aa1ebab4ba1a151e9a0d7f265a03056c69fd277699fad98cd9f7c22c79f40199c9e2c41029deb67719d3f45289ce292249c57ad939bd98b619ae88d3399a94d6d98bfa3c698a0f6c99893590f985f1fcf97dd834c97c7f1419733a412970e59e5970a1df396d9433b
  | 5, 10 => 0xbd7f879dbd6fbcc3bd370b4dbd24aec9bcc274e9bc713771bbd6b7b9bbc0772cbb934a03bb3ddfc3bb1594e2baa683e2ba7e98c5ba5e2504b9d67dadb9b85fa9b934b12ab92789bbb90645d1b8fdb3feb8d647ddb8c9e0eab8bc5a18b8bbe3bbb84b97b3b7a37c07b7a10696b7852149b71b283db65bad6fb6301f6db5f0dd2fb5e2e000b511d02cb4710d48b45b218db3b87505b2925d80b273b1b3b1d31146b198098db17fdaadb16afc72b144d685b0de8765b0d682fab0d41b38b0956fc7b091f6eab0261a32af5dab68af580819af4377c3aeb8e09cae6bd2caae68abd8ae605594adfd7f3fad6e072eacd5576cacbc36cbaca377fdac319b0dac24c177
  | 5, 11 => 0xceb04f3eceace5a9ce73216ece69969bcdc758dfcdba3592cdb168d3cd895b26ccc8ebc8cc9bca8ccc7ec2d7cc728784cc38d61ecc1ea279cb82ffe1caa49204ca9d16efca9694d5c9a57aa0c92a959fc8e457c9c8a9c300c8844a22c7be11c7c7af0354c794876ec782e645c707e8e2c7034005c7004502c6fc0a87c6cc76e5c6123ee7c6114aeac6076e4dc5ea50e2c55144efc50cfc40c4491746c346c10dc31f879fc30553fac2bf32c0c2b13414c257229ac22c4a52c1a046dbc16f853cc146db9cc0cf4c78c0a0fd34c0912a16c064b142c039702bbff5e298bfd304d0bf907481bf534697bef86516be207817be0c4c27bdc9e9b3bdbfbcf3bd8bad87
  | 5, 12 => 0xe1bd0a64e1a41161e17ca09de1626cf8e0b75757e085f5a2e017db3bdfcb022ddf9a2d33df3347e2dee76b51de928c14dded8d7fdde6883edce5ac0ddc8ba3ecdb9230abdb802bbadb65f815db063916da398ae5d96eeafad8ef86edd8ce2244d8a1bf30d851d1dfd818a8f8d7f1189cd7c8000ad6d92cdcd68a38cfd6498d46d647c573d61777b1d5d13634d5c8bb75d580fe3ad53e3a14d4b6f471d4b5edc8d40ee4b7d406fb6cd3cdd285d3b39ee0d370898bd2c52149d2a08356d297d6f4d27d0778d2653659d23f625cd2252eb7d1fc3f46d185e964d13b6116d0fce35bd03ebf67cfe84ad8cfd84889cfb2bf53cfa1ef83cf5a38b7ceef6877cee3587d
  | 5, 13 => 0xf141aa86f03e782fef50bae0eec746bdeea47b14edca83a8edc30a4eeda75cbced87a6afed0351abec6f14d3ebdc1b4febdac6a8eb9b8b93eb78b91feb63c1a1eac644efea623ca5ea61efc7ea309744e9e6352ee9d646efe94db23ae90fb8d6e903e7d9e8e42ad4e8b6e28de89fb564e83c277ce8243e60e7fae624e7b96e20e7ab70f1e79e3ee7e744e0e1e718eb2ee70d3173e6ed5d2ce6cf694ce62dbc88e5c8c20ee59b5ebbe58f5a5ce5812b16e56c99b1e5093c35e4f38da4e4864777e439be59e4113c14e3fffe51e3aa2c63e3609a7ee354b8cde2e3feb3e2d96770e2d58cf4e2c25b00e2a8275be258e36de230387ae20c4b9de1e5340fe1db7a85
  | 5, 14 => 0xfee8c3b6fe4997c0fe31e939fe1aea14fda9df5bfd990ee1fd536a39fce377a5fcd45d86fca4bc81fc792f15fc75d48dfc6186b5fc534415fc26abf9fc151544fbc0e648fbafedf1fba6b2a3fb94669afb901ab8faf7dc7afa127c2bf9c78490f9c011d4f9a6cc6af99fafe6f99cd0d2f98aafcef92a6806f8aa2cd8f890b0eef831d32af8086da2f7ee39fdf7a14d5ff79fc622f75bdc30f75877d4f6e3ed4ff6e3d0e7f6b07824f6a640e9f6337a17f55b07bcf524c182f5092f3ff4e43a9bf4c50839f4795a84f447d1d9f403391af3e6fcb7f35c4f38f3496301f34287d8f33a99f2f3177beaf2f91e47f2565913f1e62843f1c6f58df1bddb48
  | 6, 0 => 0x20430dda2008f5051e286fb21df3a8581cab59be1ca84b1a1ca1fe751b3fc826186a9eb3183709d6180b7bd417fe875e1760dd5a16ea88c316cbdbc61617511115f2d63e15704800153da8bc14a6b23413d1ffbe13c0a56113a671bc133ae37c119f723911927a61113d3554111a234f1085cab810710c50105d20451056e1ad103192430ff292320fe011240fa80a5c0eb976a60e50dca60dced2330ccf06a10cb0f0eb0b0410e40a5e13fe09fa3b3c08c0a321066ea6de04e9a55003f2196303de45710322b61c0311e4a202faf5b5026fef6e02524f20024a52df0211824901e5f4470176ab7100dc434200d1709f0096414b00804d26007a1d53005678fc
  | 6, 1 => 0x44608fe243e8630843b39c2b437a0f7d41d08224416dcc4a40c6c339408207973f1df3553f020b743ed527903e9797923e5066413d7cca673d22f5d73c7becc63c111c863bdaaa453baa6c9a3b3215883aa3c6ac39f23b4438d168df380162aa36e6c8b836a95e29355327d8340dc4fd336d847a3262073831d366d831010f7f30d5817d2ffdf6432f7892332d3aa8552d0dfcc72b4844bd2b02e9f02afc17e62aa13bac2a54025c2a28e49a2932dee328770473286f4102284bd6bb27c837f127b801ee267978ee2666bb472659db2825cd91e924cc98e72485f879236d2b7b22df363322afdb282223543d21ce839f21b5d50c2182bb76216efda0216887d1
  | 6, 2 => 0x65d655ee65381670642975e763f25c0d63cc237f638b3669635af2f063069edd62457c0660769a71602d9b22602887c16021dc625fd736de5df5e72a5d68cb145c4907235acf0d6c5a3bd4ed5a37d1f359a155e65996289b5990c8e257adc6a056da9a8256bd24e056baafed568436f9567cb6dc566a035456438df555bbd1f4551d18f754cfd6d554b51dcc5496adee53a251f4534ad11c53083dc552f523db51cff4275159c67a5071cd61502724434f577b814f3d47dc4eae918e4e872d3a4dd5ab314d851db44d1a4d744d0c50454bc868634bae297f49a9e3904973cb5a48c179d2479e5ac5477f15a4459eca234595430f4526ef8444a985df446534ef
  | 6, 3 => 0x7fd3c42d7fc925a97fbd10297fb17ead7e36a1b87dc654b37d1de78e7cd87af27cb261947c89c1b17b10204b7a7e291279ebcb4579d197a07959a8bf792d7168792c266a78d1490b783eeb3e7824b79977eaf6d1765cb82775a9ceb274e14ff774c71c5274afd820742a57f473c1d5c973a3229273991315737c8a9572c2b7ec72908bda71523cd96fbbb0286f7eb70a6ed249926ebff4bb6e78821b6e2182756e01e2966de3f2776ddf7d246d263ee76cf22bba6cc8a91e6c6c579d6c5436476bf945d76beba3996b70d9b56b56a6106b454bb36a99f9d069b4de39698ea69e6935e58e691c5f1e69129fde68ed19c968111a2b67e1c69766643a24663d2296
  | 6, 4 => 0xa2f2b99ba2103d09a1b33360a13b8999a0dd3c66a0550c9a9eda41989e3895129dc1d6c89d685ced9adf2fac9adb30cf996aad23990c6155983974ae9661eed3963660d19553c75a9519b07393d979ab93b1f77a9375d0cc93679564927f06f492096e9e91f62c1391e8c0fb910e8eb590c64117908e91a98f8b5b538f79c49e8f1cbef18f028b4c8dfb50e08cef5f288c43bb368c2987918bf2a1508b8dabd38ae39ac58a3b60988a2394ca8998297188b4a8188885b5d187e8588e87ac81338767e874869f6fdc863cd907856379f18544b8f784f7d11f84d010b88289d7c082112b2682092a6e8202ddc9811e803b8118f01380acfaac8092c707802b286e
  | 6, 5 => 0xc635aae5c53e9485c5095a34c4a0223fc3d1ff8fc305b3c9c257229ac1ead472c1d0a0cdc1bbf05bc1975700c16b656ac0f8fbd4c0aa4293c079e10cc04e530abe98f3a0be9261afbe5bc154be4f6e8cbe0c4c27bdf21882bde63789bc67f6b4bc5f6c20bc45387bbbb63d2abb8aaf28ba7ef3f2ba7d3909b9c2216cb8d05902b4d44326b437223bb273b1b3b14e5d99b1452999b0102358aff00714afbb20acad371f9dac3a71beac319b0dac211ca7ab525bfcab07f9e6aaf62602aa84bb06a9f6f27ea9589752a912d827a82ef62ba7abb74ba75d78c5a6bd2373a6a2efcea655bdbca542467ea52812d9a3f876e6a3e41fb8a3c9ec13a393dc61a32e1055
  | 6, 6 => 0xf0447a19eff69d78eea47b14ede69525edb8bde4eda75e71ecf79b0dece08e9decb5009bebd3e294ebaf4939ebabc705eb919360eadfba29eaa6bd03e9d646efe9c993eee9b0a380e9a5e9c5e96d8581e8b0e5d9e8939fe4e81cb3e7e80e2744e7878000e703f20ae5da9ff9e55b1352e2ec55e1e2e3feb3e0ba0062dfe6ef12dfcb022ddf4f67d6deffb08ede1e2226dd1e0fa6db671b95d9d115ebd8f9f269d891550bd887ca38d7dd32b9d70844bdd6f81230d647c573d49ae56cd40ee4b7d3806238d3461684d32be2dfd2c52149d1cd36f1d0a75e7dcffad924cfb70366cf4fe8d5ceef6877ce7d3e72ce10691fca21c25cca141635c94cc53dc7af0354
  | 6, 7 => 0xff936efeff793b59ff3c613eff387e8eff0cf08cfea998f5fe4e40c0fe3581f2fcf3387dfc6186b5fc39995ffc045be0fbe5292afbafedf1fb295814fae238cffab4a6aefa846335fa7716b0fa5cabccf99cd0d2f8c743faf890b0eef7570b67f7218548f6e3d0e7f6b07824f21919c1f0f1c6abf0ed9ce9f05af2a0
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1cffad924cb373542bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d182092a6e6e21827567d0cec255bbd1f444608fe2408207973ed527902932dee327b801ee2659db28236d2b7b2352f7d61fde185d11927a610eb976a60322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008000aa0080aa00aa00aa00aa3f003f003f003ffa00f000aa0000aa00aa00000000fa00f000000000c000c000c000c088008800880088
  | 0, 1 => 0xcc00cc00cc00ccaa00a000aa00a0f000f000000000aa00a000000000f000f000c000c0aa0000000000008800880000000005000f00ff00ff
  | 0, 2 => 0x80008000800080aa00a000a000a055005500550055aa008000800080aa008000000000fa00fa00000000c800c000c800c0a000a000a000a0
  | 0, 3 => 0xff00ff00000000cf00cf00cf00cfff00ff00aa00aaff00f000000000f000f000f000f033003f0033003ffe00f000000000cc00c000c000c0
  | 0, 4 => 0xfa00fa00fa00faff000000ff000055005500ff00ffaa00a000aa00000f000f000f000fff000000000000ff000000cc0000cc00cc00000000
  | 0, 5 => 0xff00f000ff00f0fa00f000fa00f0ff00550000000005000f0005000f00000000ff00ff33003300330033ff00ff00cc00ccaa000000aa0000
  | 0, 6 => 0xcc00c000cc00c0ff00fc00cc00ccfa00f000f000f0a000a000000000aa00a800aa00a8cc00cc00c000c0aa00a000ff00f0aa000000ff00ff
  | 0, 7 => 0xcc00cf00cc00cfaa008800aa0088aa000000ff000088008800cc00ccff00fa00000000fc00fc00fc00fcfe00f000fe00f0ff00fc00000000
  | 0, 8 => 0x99009900990099aa00a000aa0080aa00a000ff00ffaa00aa00800080ff00f000f000f00f000f00ff00ff00000f00ff00ffff00ff00f000f0
  | 0, 9 => 0xaa00aa00a000a033003300cc00cc30003000300030c000cf00c000cff000f000a000a0aa00aa00880088bb00bb0000000055005f00ff00ff
  | 0, 10 => 0xc800c800c000c0ff000000f00000ff00f000ff000066006600660066c800c800c800c8aa008000aa0000ff00c000c000c0cc00cc00cc00c0
  | 0, 11 => 0xcf00c000cf00c00000ff000000ff55005f0055005fba00ba00000000ff00ff0000000fcc00c000000000ee00ec00ee00ec88008000880080
  | 0, 12 => 0xfc00fc000000003c003c003c003caa00af00aa00afff00fa00aa00aaf000f0000f000fff00f000ff00c0ea00c000ea00c0aa00a000aa00aa
  | 0, 13 => 0xfc00fc00cc00cc55007f0055007f5a005a005a005a55005f005f005f5f005f005f005f0f000f00f000f0dd00dd00cc00cc55005f00000000
  | 0, 14 => 0xaa00aa00aa00a055005500aa00aaff00c000000000ff00f500000000ff00ff00aa00a000000f000f000fcc00c800cc00c8a500a500a500a5
  | 0, 15 => 0xaa00aa00550055ff00c000ff00c0f000f000e000e0ff00f000cc00c033003000330030f000c000f000c055005000550050ee00e000ee00e0
  | 1, 0 => 0xaa00a000880080aa00af00ff00ffff00f000aa00a000000000ff00f0ff000000c00000aa00aa00ff00ffaa00aa00aa0000ee00ee00ee00ee
  | 1, 1 => 0xaa00a80088008855005500000000c300c300c300c33f0030003f00300f000f003f003f55005f005500ff55005000000000cc00cc00330033
  | 1, 2 => 0xf000f000f00000ff000000ff00ffaf00af00af00afff005000ff005044004400440044aa00aa00a800a8ff005500ff0055ff000000ff000f
  | 1, 3 => 0xf0000000f00000000aa000000aaff000000ff00558a008a008a008a0000ff00000000fa000000fa0000aa000000a00000ff00f000ff00ff
  | 1, 4 => 0x770077007700770a000a000a000a00003f0000003fcf000000cf000000000f0000000faa00aa00fa00faff00cc00ff00ccff00ff00ff00f0
  | 1, 5 => 0xf000f000f300f300000000fa00faea00ea00ea00eaaa00aa00bb00bbff003000ff0030aa00bb00aa00bb00000000f000f03f0000003f0000
  | 1, 6 => 0xbb00bb00bb00bb55005500440044ff00c000ff000050005000500050fa00fa00f000f0ff00ff000f000fff00ff00c000c0c000c000000000
  | 1, 7 => 0xaa00000000ee00ee00cc00ccff00ff00050005fa000000f00000ff00ff00550055ee000000ee0000ff00ff00440044cd00cd00cd00cd
  | 1, 8 => 0x5f0000005faa000000880000dd00dd00dd00ddff004400ff0044ff00a000ff00a0aa00aa00220022f000fa00f000faff000000ff00cc
  | 1, 9 => 0xa800a800a800a8ea000000ea0000ff005500ff0000ff00fa00ff00fabb000000bb0000f000ff00f000f0aa000000aa00aaf800f800f800f8
  | 1, 10 => 0xf000f000ff00ffff00fc00ff00fcff000000ff00aa00000f00000000ce00ce00ce00ce0f000f00000000ff00f500ff00f5ff00aa00ff00aa
  | 1, 11 => 0xff00a000ff00000000ff000000aacf00cf00cc00ccff00a000000000ff000000ff003333003300000000aa00aa00aa0088fc00fc00f000f0
  | 1, 12 => 0xf000000ff22002200220022aa00aa00ee00eeff000000ff00f0cc00cc00ff00ffff00ff00a000a000000000550055ff00ff00880088
  | 1, 13 => 0xaf000000af0000c000c000cc00ccff005500550055ff005500ff00ff550055005000500000ee000000ee03000300030003aa00aa000a000a
  | 1, 14 => 0xff00ff00ee00eec400c400c400c4aa00aa00aa00ffff0000000f000033003300300030ff00000055000037003700370037ba00ba00ba00ba
  | 1, 15 => 0xc000c000c000c0a0000000a0000ff00ff00330033fa000000000000ff00f000ff00a0ff00a000a000a0ff000000aa0000ff008000ff0080
  | 2, 0 => 0xee000000cc0000f000a000f000a0aa008800000000aa00aa00af00af00000000cc00ccff000500ff00050000ff000000f0f500f500f500f5
  | 2, 1 => 0xfe00fe0000000005000500ff00ff000000000f000fcc00cc00cf00cf55004400550044ff00000033000000000000aa00aaff00ff00ff0000
  | 2, 2 => 0xfa000000faaa008800aa000055007700550077f000f000f000c0550055005500ff5500550055000032003200320032fa00fa00aa00aa
  | 2, 3 => 0xf000f000c000c110011001100110000ff000000ccff00e000ff00e000000000330033cc00cc00c800c833003300ff00ff55005500770077
  | 2, 4 => 0xff00ff00fc00fcff003300ff0033330033003f003f00000a0000000a550055005f005fff001100ff001105000500050005f300f300f300f3
  | 2, 5 => 0xff00ff00ff00aaff00cc00ff0000000000000000ffff008800ff0088ff000f00ff000fff00ee00ff00eeee00ee00aa00aaff00ff00ff00cc
  | 2, 6 => 0xff00ff00fa00fa00003300000033cc008800cc0088fe00fe00fe00feec00ec00ec00eccc00cc00cc0000ff00aa00ff0000ff00aa00000000
  | 2, 7 => 0xe000e000e000e0ff00cc0000000000005500000055ee00ee00000000cc00cc00880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10042a60d00850c1a0109980802103090041c60208840c160f061808020e3068041860200830c160a0498040c083010040e60203014c080101980802003
  | 3, 0, 1 => 0x6402063010040660d0c058c04010b983402163
  | 4, 0, 0 => 0xf8040c2c40d83c482b40e018542341486c5009411034020340f83c0e2340e0040c2340e09c020641302c1e2540f83c482341102c400641082c400640f86c3c0e40e02c1e0640e86c1e0c40e06c0c1a4
  | 4, 0, 1 => 0xf8e8020e40f8e4020641102c1e0341082c1e0341c06c6e0641b06c1e0c40f86c1e1640f8d41e3440e06c1e3340e06c640640d83c622b40d83c0630417834020340d83c0e2b40f8b8020641686c1e254
  | 4, 0, 2 => 0xf8b81e17413034024440e06c062a42183c0c4240d8dc0c4140e06c6e0640e06c020340106c1e0040d83c0c4140e06c1e064200341e2440e06c7e0640f86c6e3e41782c1e0340d8f4782b41d86c1e0e4
  | 4, 0, 3 => 0x13034644f41306c0c4e40f86c1c4d40f86c980641312c020341302c404a40e03c062340d924502a40e06c1e484218341e0640f86c1c0540f898364740f82c1e4640e06c3c0640d83c8a2b40206c1e034
  | 4, 0, 4 => 0xf8b82210400008020630f8b8020e40e06c6e0c40f86c1e4640d83c0c0840f86c182a40d83c184140e06c1e0c40f86ca60e40f86c020c40e0e802064110340c0540f86c0252428834020640f86ca00e4
  | 4, 0, 5 => 0x1306c1e5c40f86c220e41302c020340f83c182340f834022442d86c1e0e41b06cb40640f86cb25840f8b8202a413034ae0340f8b8021041c06c1e0e42b034640642a834020340f8d4020340f89836544
  | 4, 0, 6 => 0xf86c1c2a40d83c1c4140f86c021440e06c1e0e40f86c021340f8b80215406804065e40f86c1e5d40f86c020e4110040c4240d83c182b41302c062a40e06c0c05406804062840d8a0782b40f83402074
  | 4, 0, 7 => 0xf8040e2340583c065e41318c1e0641703c202b417848020640583c062843102c1e0340e06ca006413034640340f86cc21740e06c6e0e40d83cc02b40103c020640f97c0c2340e06c0c4d40f86c6e5d4
  | 4, 0, 8 => 0xe06c6e1540e06c1e4a40f86c021641302c400340d83c1c2b40f8dc1c2341119c020640f8980c6640d83c2a4140e06c1e6540e06c1e1540d8040e2b413048a61040f83c1c2343206c1e0c40e06ca6064
  | 4, 0, 9 => 0xe06c020640f86c1e2440e06c1e3e40f8981e6d40f86c1e6c41486c400e40f8781c2340f8b81e6b41303c0c6a40106c1e0c41306cd20340f86c2c2a40d8dc1c2b40e06c1e1640f808020640f86c1e684
  | 4, 0, 10 => 0x218341e164200341e0e4170081e1040f83c2c2340f86c6e074131bc02034170040c2b413048021040d818544140f86c1e6e40e06c0c2a40f86c1e3140d8341e0c4218341e1540f86c1e0740d8040c414
  | 4, 0, 11 => 0x21834020643a834020640f86c7a3c43a06c1e0640106c1e0e40f86c301641a8341e0343986c1e0c40683c0c7241306cd22541486c140940d83c2c2b40f8b8021740f86ce20e40e06c1e4f40f8981e704
  | 4, 0, 12 => 0xe06c300640f86c6e3340e1e81e0640f8b8020341302c060040e06c1e7940f86cf00040e0dc0c2340106c1e1040e06c1e774218340c2a41306cb84d40906c1e0e41306c1e76407818464140e03c0c234
  | 4, 0, 13 => 0xd83c064140e06c1e03413034024f43e06c4006413034060540e06c182a40f810020640f82c500040e06c020c40106c1e15417008020640f86c1c7b40f8e8020740e0780c2340f86cc20040f86c1e454
  | 4, 0, 14 => 0xe06c1e5d40e06c020e40f86c1e4840f834020e40f86c025d41306cb82a40f86c0e0540e03c1823411034021540106c0c2a40106c020640d8341e1640e06c6e0340106c2206421834300640e06ce2064
  | 4, 0, 15 => 0x103c0c2340f86c1c1a40f8b80200413004064240e06c1e8140e06d000040e06c1e2542b03402064218341e0341306c1e7f40e06c1c2a43f034020343e06c1e034131f41e0340f86cba2a40d83c92284
  | 4, 1, 0 => 0xd83c1c84441834020640e06c021540e03c1c2340f8b80c0540f83cba2340f8041c2340f89c020e40f86c1e0c40f86c503c40e06c1e8240f82c1e0e40e06c0c7b40f86c1e524288341e0641302c06094
  | 4, 1, 1 => 0xf83c202c44286c1e0340f86cbe0640e09c1e10406804060a40f86c640e40d838542b40f86c1e60413034020340e06c2a2a41486c1e0c40d83cba2b40d8041c2b40f86c6e0c40f8b8020740f83854234
  | 4, 1, 2 => 0x106c1e03411034640640e034020640f8991a0641302c1e0340f86c022440f86c0c8c41303c068b43a06c1e1540f86c1e8a40e06c1e8941306d100641319c020340f86c1e8740d83d0c4140e06c1e864
  | 4, 1, 3 => 0xf86c6e0e40f86c1e1440f86c1e13413034022540583c060a40f86c1e0e41686c1e0340f86c7e0e407838462b40f86c0e2a40e06c1e8e40f86c026e40e03c2a2340f86c482a40f86c020740e06c1e244
  | 4, 1, 4 => 0xe06c1e8f4
  | 5, 0, 0 => 0x1106c1e8215a87c160f0317943e260d8c89ea1f07a54502351c098360f032898360d0789543e940d83c0ca1f0d83c509350f898360f492a44360f030ad43e261383cd6a1f0583c0c2850fa40360f03287cc40b0781943e260d8dc2aa1f1306c1e4a5
  | 5, 0, 1 => 0xfa68360103286c0206140ad45e1b07a0856a1f00818465e50f86c1e4f4ca898160f030ad43e06140a846a5b1306c1e0650f898361e0aa87c441b0301543e01030a046a980d83c0c2b50f8992e0103287ca21b008194521f0d8a000a1f4b06c1e825
  | 5, 0, 2 => 0xf888360626a87c4c1b0081943e7e0781846a1f1302c40065130040c2315a86c02062f0ad43e9a0d81854a1f0d8c80c2850fa74360f03286c0c28150ad43e2f0d8180aa1f1306c1e9c50007c5c0103207c360f0081d43e061508cbca1f0d8040c9b5
  | 5, 0, 3 => 0xe09c360f03287d421b0783943e1b030a93ca1f1786c1e0e50f8983606152898360f031055401f0d83c1ca1f130c80c2350f86c1e060b287c36320317943e1b078553ea26030a8462b50d818545e15a87c36011405d43e1b030a936a1f0d8040c9e5
  | 5, 0, 4 => 0xf8bc363707287c360f030b144c1b1901856a1f5203c0c2350e098363703287c360f0728d43e260d9a40ca1f0d83c6e0e50f898360f512888360d0780d43e2f0d8189aa291302c400650007c360f0b2070360f0308d4fc1b0781856a1f1303402035
  | 5, 0, 5 => 0xf86c1e2804a87c441b2981943e560d8c80ca1f0d83c50a750fa44360f01a87c4c1b0f27143e260da0878a1b07a087a2b51786c1a0f01a898241b0780143e2f0d9400ca1f1303d2aa650f898360f27a87c360f0329543e550d83c0ca26138481e105
  | 5, 0, 6 => 0x6c1e0620a000381b0781903e260583c06a1f0f2900c2350f884360f0aa898360f01aa543e0f0308d36a1f1786ca60650e06d000f03287d340f0308d43e620d83c0ca0f030a0462b50f86c1e0e06287c360602aa143e261d0042aa1f1306cae035
  | 5, 0, 7 => 0x4b06c1e1515a86c1e064d8ad43e260dab400a1f1d06c1e0e50d83c0c3015a87c5c0f0081943e260d83d58a9a0d83c0c2b50f83c0c234f287c4c0f0308d43e1b0080c50a1f5586c0c2a50f86c02064fa87c4c1b07aa943e26378040ca0f0308cbc2b5
  | 5, 0, 8 => 0xd83c0c9e15a87c4c1b079e543e261b81846a1f132bc1e06514898160f01a87c4c010188d44c1b078195ca1f0d804065e50f8bc360f32a87c5e1b078554001c0d8dc0c81f0d80c502a50f86c0c2a4fa87c4c1b079dd43e220d83c94a1f1086c1e4a5
  | 5, 0, 9 => 0xf898360f5b28a43e1b0783943eb50d83c0ca1f0d83c50b45132cc1a0f03287cfc1b0780d44c1b0080c56a1f1786c6e1550f8bc360f25287c4c031508d43e1b018a8bca1f0d83ccaa3514898360304a87c360f0aa8d564260d83c06ab11306d60065
  | 5, 0, 10 => 0x148983620032ac8440f0308d576260d83d1ca1f0dae81e1550f8983c0611a87c361e03179480260781884ab91306c1e0650f89836b803287c4c1b1900d44c1b018a856a381786c1e0650f86d6e2815287c361e030a148026068c80ca260d8dc0c2b5
  | 5, 0, 11 => 0xf8bc360103287c360f01afd438260d83c18a1f0780c502350f8981606002a583601030ad43e210d81854a1f1786c1e3e50010c1a0f03216c360f0328d43e260daf800a260d8780c2b50f8843601032af44c1b078194b62f0d83c0ca1f5e06c1e035
  | 5, 0, 12 => 0xfa68360f01a87c4c1b07b094360f018a056a1b078193e2b50f888360f27a871421b0781943e2f0d81854a1f0d8040ca350f83c06232f28bc360f0310545e1c0d83c0caa00e06c1e0654b06c0c2a15a87d821b0781943ec00d83c0ca1f1306c2a055
  | 5, 0, 13 => 0xf898360f01a87c4c1b0a93543e1b079298ca260780c462b50d83c065e15a87c4cb3078d145e1c0d8dc0ca1f4886c021550f86c0c2a51a87c4c1b62a4d480260683c0ca1f0d83c069b50e06c1e0651a870360f1b81943ec40d83c0ca1f6186c1e0e5
  | 5, 0, 14 => 0xf86cb20f07287c4cc80081943e1b078198ea291306c1e0350f86d7406152898364b0780d43e3a00818bca1f1306c6e0350f8780c234fa87c36ba0081943e910d85454a1f1d0040c2850f8bc360f27a87c360f01a7943e260d9c40ca1f0d83c1c105
  | 5, 0, 15 => 0xf8981a0602aac44c0d0781944c1b410a856a1f6606c1e0e50f86d960615287d941b078194249a0d83c0ca1b07819922b51486c1e0305287c3601032a143a1f0d83c1ca000e06c1e0c4130e8020615a87c420f0308d44c1b00a0856a1c0d83c0c0c5
  | 5, 1, 0 => 0xf898360107287c360f0310543e0f0308d46a1f0e06c1e0650f9f836010aa87c5e1b079dd43ecd0d83d1ca260906c1e0650e0e8360f03287c5e0f0308d43e1b078382aa1f1306ca61550fa58360f03287c4c1b0f00d4421b0781856a9607818462b5
  | 5, 1, 1 => 0xfa44360f47287c381b1b81943e910785446a1f1306c1c2a50fb40360f0728704c1b0783943e1b078a19ea1f0d804500050f8bc360f3ca87d861b0785545e1b0781856a1f178dc0c2351306c1e4903287c861b0785543e1b670040ca1f1306c1e5d5
  | 5, 1, 2 => 0x1306c1a0101a87d740f0308d452220d8800ca291086c400650f90c360f0b287da21b0781943e260da0000a2f0d8dc0c2b52007c360f07287c3628000a943e2f3d03c0ca1f110780c23514870360f03287c360f01a7d43e260d83c4aa1b07819462b5
  | 5, 1, 3 => 0xf89836063da8a45e1b1001943e1b07819a8a1f1306da60650dae81e0615a87c360f031c944c1b0680c54a1f178780c23500008360f0320a44c1b078954360f410a056a1f0d83c142550fa50360f0aaac84c0f0334943e2e0d83c1ca910d83c2a2b5
  | 5, 1, 4 => 0xf89836061e286c1e061e8ad43e2e0d83c20a1f130180a2350f86c0c052f287c360f0317543e1b008181ca266b83c0ca950fb583637032954360d0780d43e260d83d04a1f6a86c1e0651303d042315a86c1e822f0ad43e350d83c06a1f0d81850055
  | 5, 1, 5 => 0xf86c0c2826a800381b0783903e430d8040ca40110341e06517870360f06287cfc0d0081943e1b07838b0a1f3a86c020650f86c0c0e15287c4c3a0080d4381b078181ca1f0d984020650007c360f2ea0003e1b0083903e7c0d83c0ca1f131f41e065
  | 5, 1, 6 => 0xf83c500011a87c36062697944c1b0583c06a1f2186c0c2a521870360f03287cfc1b0781d43e1b0683c48a1f1086c1e0350f899b00103287c4c1b0085543e260783846a260d8180a2b50fb0c36010328003e1b070a903e430683c0ca1d1306c1e035
  | 5, 1, 7 => 0x1306c1e0e15a87c4e9a07841562260d8800ca1f1306c024a51335c020615a86c1a0f018a143a1b0780c14a40178341e0650fb6c360f03287c4c1b0a8a944c1b018a9b4a1f1306c1ed950e098360f0aa87c4c1b5f02543e260313446a1f6186c0c2a5
  | 5, 1, 8 => 0xf898364a15287dbe1b0780d44c1b0313456a1b078a0002b50f86c1e066f28a4441b0780d43e260d9a42aa1f1786ce206514884360f01a888360f0310943e260db740ca1f1786c1e0350fb70360f032870360f0304152c1b0780c56a1f130040c425
  | 5, 1, 9 => 0xf86ca6061428a45e1b0780d44c1b7183c06a00110340206471098360f01a87c5e1b1b80d44c1b0780dc2a1f0d83c06a350f8b8360f0aab804c1b0780d43e261383c20a1f0d83c143450f954360f0aa8981a0f0188d43e9a0d83c00a1b0683c065e5
  | 5, 1, 10 => 0xf86c1e0306287cfc010308d4381b078182aa000f83c1c2340f89836011f2b30381b0781943e1b07819cea1f078181c2350f86d740f01a87c4c530308d43e1b29818bca220906c1e0650e870360f03287c4c1b5bb9943e260d83dcaa1f7206c1e065
  | 5, 1, 11 => 0xf888360f12a8704c1b0081943e260785446a1f6183c0c2350f86c1e010728bc241b078194360f0303856a1f1306c1e24500070360f0aa0983653030ad43e430781846a1f1306c7c2a50e898360f12a87c4c0d0081943e1c0d83c18a1f1306c1ee85
  | 5, 1, 12 => 0xe098360615290c360f030ad438d00d83c0ca1f0d83c0cea50f86c1e0e15287c5c1b0881943e220da0000a7e0d8040c2b50f898360f03a87c4c01033a543e2f0d83cbaa1f6686c1e0650f898360f47287c5e1b008394001b078385681f0d83c94285
  | 5, 1, 13 => 0xf8b8360103287dda1b078194801c0d83c0ca1f7606c1e0350f8bc360f12a87caa1b0081944c1b0785456a1f1306c1eeb50f8981e4a11a87c360f251795861b0781856a1f1306c060550f8bc360e15287d0a1b07819562260d83c06a2f0e06c1e0e5
  | 5, 1, 14 => 0xf958360f0aa87c441b07a0943e260d95c0ca1f1319c020650f898364f15287c5c1b030a944c1b0792856a1f2a86c0c2a52a870360f03287c1eef0308d44c1b7701856a1f1786c1e8150f8bc368000287d221b0781943e260d8049ea1f0d8040ca55
  | 5, 1, 15 => 0x4b06c1e8215a87c4c1b4029d4440d078040ca1f1786c0c7b50f8983c1511a87c360f4a8a143e260781916ab91306c1e1550f898360f22287c4c1b0193543e260d81834a223386c1e0650f898360678a87d301b0781943e260d83de0a1f2186c30065
  | 5, 2, 0 => 0xf86c1e0603a87c4c1b07bd543e2607a7046a1f7a03c0c2350f8981e3e11a87c36805d0014001f0d83c4881f1306c0cf350e888360f01a8a44c1b1005543e2f0d83d04a1f0d83c0c2450f808360f0328d8381b0781943ef20d83c2aa1f1302c1e065
  | 5, 2, 1 => 0x1306c1e064228a44c1b03025438260781846a260d83c7c2b50f83c2a234fabdc4c1b0780d43a2f0d83c06a000e06c0c2a40f88836151528a44c1b1012943e260081846a000f86c1e0740f8b4360f03287c4c1b7b0194001c0d8040c81f1106c02155
  | 5, 2, 2 => 0x1786c1e0e15a8983606150ad43eec0d83c4aa1f1109c1e1050f8bc361515287c381b0783945e1c0d83c2aa1f0d83c060e50f898365301a87c360f278a143ef80d83c0ca1f3f06c1e0651306c020615a87c5e1b0085543e2f0783846a1f1301854235
  | 5, 2, 3 => 0xfb0c360f01a87df21b0785544c1b07a8856a1f2b06c020650f90c360f01a87cfc1b1b819480260683c2aa1f1303c9e2350fad4360103287c360f2797943e2e0781846a1f3f06c020350f898360f19a87d881b0785543e260d8c80ca1f2a83c0c235
  | 5, 2, 4 => 0xf8881a0103287ca21b0781943ed60d83c1ca1f130e80c0551306d043c15a898de1b0780d44c1b0793c56a2e0d83c0c2b50f9583606152898241b0784143efa0d83c0ca550d83c0c2b50f86c1e821ea87c360f1003943e2f1383c20a1f1307938235
  | 5, 2, 5 => 0xf81854234fa87d2c1b078554441b0785456a1c0d83c020650f86c1e0618287c5e0d00819424fc0d83c0ca1f0d83c1c5d50f8040c234fa87df61b0781943e220d83d1ca000e03c0c23413048365303287c440f0a88d43e1b078197ea1f2b06c1e4f5
  | 5, 2, 6 => 0x17870360615287c360f1405d43e1c0d83c2aab21303c062350fa0c3601032bf44c1b033694381b079680ca1f1306c7e0650e06c1e061528981e06118ad44c120d83c2aa1f1786c1e8e50f86c3ca40328bc381b0081943e2f0785446a1f0dae81e005
  | 5, 2, 7 => 0x1486c40061428704c1b0780d43ef90d81854a1f2b03c0c2350f8983c067fa9004c0d030a943e1e030a046a1f1306c020352186c1a0f03287c4c1b610a943ef90d8040ca1f0d83c1c2b51786c1e1515a87c360f0502548026068040ca1f0781846fe5
  | 5, 2, 8 => 0xf954360f01a87c4d0007ad1452261001846a40130341e4f51486c40062f2958360f030ad452260d80406a1f1786c0c1a5201541a0f03287c36010182943e1e0308cbca1f6886c1e1550f888160f03287c420b0781943e260d80c54a220d83c0ca95
  | 5, 2, 9 => 0x1106c020615a87c4c1b07c1143e22030a846ab1130340206559088360f03287cfc3a0081943e260d8780ca260f018462b50f888020611a87c5e0b0781943e2e0d83c06a291306c062a51306dc60681a87c3603050a943f020d83c0ca1f0d83c0d015
  | 5, 2, 10 => 0xf8bc0c2a11a8bc360f0321143e220d8c80ca1f0e06c020650f86e0e0f01a87d2c1b030a945e1c0781846a220d818542b5200341e0614287c5f060781943eab0d83c0ca260906c020650f898360f82a87c5e010308d43e2f138040ca1f4b06c02065
  | 5, 2, 11 => 0x1786c0c2a15a87e141b030a944c1b2481854a1f7c83c0c23500070360f01a098360f4142543e1c0d81854a400683c0c5e50e06c1e0620ab00360f030ad4381b0781806a2f0d8040c2b58407c360f072898241b030a941e0611a7c56a2e0106c1e065
  | 5, 2, 12 => 0xf86c1eb714287c360f070014381b078800ca260683c0d0d50f898362515287c4c1b8601943e260f0040ca1f1306c1f0b51486c1e0314287c4c1b00a0543e040d83c0ca1f1786c1e3350f8981e0311a87c5e1b1901943e261394c20a1f1306c02255
  | 5, 2, 13 => 0xf898360f892899660d0780d43e260d81a22ad60e06c1e065201581a0f032898360d0793d44d100d83c06a268786c1e065148981e0311a8a4360f0197943ec31383c20a1f0780c142351306c1e0315a87c4c1b408a944c1b0781a1caf90d83c0c2b5
  | 5, 2, 14 => 0xf8983c0311a8881e06118ad43e260da0854a3b1306c1e0651306c1e8201a848360f030a143e1b0781992a1f1306c1f1350f898740103287c4c1b7813543e560d83c06a1f0d8780c9f50f8bd2e0f03287c4cb3078414360f0182856a1f1306c02825
  | 5, 2, 15 => 0xf86c1e2812a87c441b0080d43e26258040ca1f13034021550f9f8360602a87c4c1b07c5943e1c0781846a1f1306c1e0c50e898360101a87c4c1b07c5543e268a03c0ca291306c40035130481e0611a848360f0317943e26030149aa1f4b03c0c235
  | 5, 3, 0 => 0xf86c7e0651a87c36011404143e260789446a1f0d83c4a5e50e06c1e0615a87c441b018a943edf0d83c0ca1f6686c1e1550f86d002800287c360f0345d4441b0683c2aa1f1786c7e0650e89836031528bc1e06118ad52c1b0781856a1f3f06c02075
  | 5, 3, 1 => 0xfa44360f0aa87dda1b0785545e1c0d83c06a1f1309c021051489836068ca87c3628080a943e1b0683c1ca1f5086c6e0650f8bc363703287c4c0f4088d43e264000046a1f0da00005e50f8bc360101a87c360f0328d43e0f0188d3ea1f1306c1f185
  | 5, 3, 2 => 0xf898371a03287c4c0f4108d43e1b07a08bca560d8341e0650fbe4360f01a87c4cd30308d480260683c06a1f130040cd250f8984e10152898360f408ad44c1b4000056a1f0d83d042850f888361e03287c36370328d44c1b0789456a1f1786c062a5
  | 5, 3, 3 => 0xf89836ad0ba87c4c1b7b05543a260780c46a1d0d83c065e50f8b8360f00289836200346d44c1b0780c84a260d83d042b56a86c1e0615a87c3601140554e61f0d83c1ca000f86c1e0c40e86c1e0314287c4c0b0785543e1b0781818a1f1786c3c065
  | 5, 3, 4 => 0xfbb0360f032c20381b0781943e260d8040ea1f8e06c1e0650f8881e0311a87c4c1b00a3943e260d8180aa26068040c0351306c0c3c15a87c4c010a88d43e1b00854bca1f1686c1e1551106c1a0103287c36280a8a943e1b078a068a1f1302c1e4a5
  | 5, 3, 5 => 0x1106c1e0315a87c4c1b0047943e7e0d83c2aa1f078a0202351306c021515a87c4e0f1404143e266b8040ca1f1306d1c2a558898360101a87c4c151508d43e1b0781a3aa1f0d854545e51306c1e03472888360d030a94c81c0d83c0ca001303402034
  | 5, 3, 6 => 0xf870360f01a87c4e0f081794381b0781800a1f1306c641551306c2a2a15a87c4c1b0313544c120d83c06a1f0d83c1c2350f898366947287c4e1b0783943e550d83c48a1f4886c020650f899ba0611a87c5e0f0188d43e55068040ca1f4b06c1e035
  | 5, 3, 7 => 0xf89a400626a87c4c0b0081943e260dbc054a261383c202b51306c1a0f01a87c4c1b0091143e260781a3ea1f1306ca00650007c5c0f08207c443a0081945e1b0780c56a1f4d06c1e1050f8b81e0608287c4c1b1b83943e910d81854a1b078a0202b5
  | 5, 3, 8 => 0xf8981e1090a898360f728ad43e1b078a11ca260d83c071b500098160f01a07c1e280a88d43e1b008180ea1b0683c060a51d8bc360f032b90360f030ad43e260581854a1f4d06ca60651302c1e0601a87c1a01030a143e2f1d0040ca1f0d9e01e065
  | 5, 3, 9 => 0x7c360f07206c1e280a8ad43e2607a3846a1f0d83d1c5e50f8bc360f06287e441b0781943e0f0a88cbca1f130040c4d5110341e0611a87c360f0303943e260d94c0ca1f0da001e0e514898360300287c1a010317943e2607ba046a000f86c02074
  | 5, 3, 10 => 0x1306c1e036d28981e15118ad43ec30d83c0ca1b07854bc2b50faac360626a87c4c1b07c8d43e1b1b8181ca1f0d83c2a9b50f9d4360f0328981a01030ad43ef80d8040ca260d83c4a8e50f9f83601032898ce1b0780d43e1b3083c0ca1f4d06c1e155
  | 5, 3, 11 => 0x7c4c1b770194381b0683c0ca1f0d83c506b50f898360692a875f21b0780d43e1b0781a48a1f4883c0c2350f8981a3203287c360f0aa794001f0d8dc1c81f1306c1e6550f9f8360615287c4c1b0785544c1b07a3856a260683c02035
  | 6, 0, 0 => 0x1306c1a0f030ad8801f1306c1e0661487c5e1b0781983e260db8c1e0668407c4c1b0780d9fa1f1306c1e0667107c4c1b0781983e260d818542360f8984e1b030a983e260d83c0c4d60f898360f018d183e260d83c0ce160f8bc4c1b0783983e260dc181e0667007c4c1b078198001f1306c1e4a5
  | 6, 0, 1 => 0xf89c360f030a183e2f0d83c0c0e60f89836970781983e260da000c2a60007c4c1b0081943e260d83ca60660f898360f410ad83e260da00020660007c4c1b078f943e260d83c0c3e60f898360f4a81983f261306c1e0660f898360f0180183e260d83c2ab460f9544c1b0781983e260d83d60066
  | 6, 0, 2 => 0x7caa1b0781943e2f1306c1e1560f898360f0313da501f1306c1e0660f86c1e061197983e261383c0c2360f89c360f0317983e220d83c0c1060007c5e1b078394001f1306c0c2a50f9f8360f008198001c1306c1e0659387c4c1b0781983e260d83c0cff60f86c1e061408d9621f1306c1e066
  | 6, 0, 3 => 0xf89a401b0781983e220d83c0c1560f898360f0348583e1b4003c0c2860e87c441b0781983e260d8341e0360f89836be0780d84c1b07818570368407c4c1b07a0584c1b07818462b61309c360f030ad83e2f0d83c0c1060f89a001b078198001f1306c1e4f50007c5c1b0781943ea11306c1e156
  | 6, 0, 4 => 0x98360f030ad4001f1786c1e1550fa844c1b078f983e260d83c020661306d000f030ad83e2f0d83c0c1560f898360f032998001f1303c0c2350fb305e1b0781983e260dca41e06600000381b078191ee1f1306c1e0660007c441b0785543e264003c0c2360e87c5e1b0781983e1b4003c0c5e6
  | 6, 0, 5 => 0xf8984e1b0780d8001f130780c2351487c4c1b078558801f1786c1e0660f898de1b0781983ea11306c0c2a60f898360f0305d83f2a1306c1e0660f8bc4c1b030a983e2f6806c1e066178704c1b0781983e260d83c0c2a62007c441b0781983ea11306c020660f898741b0785583e2f1306c02066
  | 6, 0, 6 => 0xfa584c1b0781983e260d83c060960007c5e1b030a94002f0e06c1e0650f898741b008199641f1303c0c2360007c5e1b008194001f07818469f50007c441b030a944c1b0781856a960f898360f034798001f1106c020651487c4c1b0792983e260d83c0d096000a44c1b1001943e260d83c06236
  | 6, 0, 7 => 0xf898360f10019852260d83c0c0360fb0c360f0304183e1b07818060a61487c4c1b00819942260d83c0c2b617898360f030ad8001f1306c1e0350f8704c1b0781984c270906c1e0660f898360f0300d83e260da001e036001004c0d0781943e261d06c0c2a60fa844c0f0308d83e2f1303c0c236
  | 6, 0, 8 => 0xe87c4c1b078558001f1783c0c2350007d2c1b07819400220d83c0c2b50f8e8360f030a183e220d83c020660fb584c1b07819852260d83c400660007c440f0308d43e260f03c0c2360fcac4c1b0781983e260d83d6e066000a44c1b0780d4001f0d83c060a51487c4c1b030a983e260d83c20156
  | 6, 0, 9 => 0xf89836061539983e260d83c0c8160007c4c1b0789543e260da000c006130e8360f030ad83e2f0d83c0c2a60f898360f030958521f0d83c0c286000bc360f030ad43e266406c1e0660f8bc360f008198001f0e06c1e0650f898740f0308d83e3a0d83c0c5e600098241b0781943e220d83c0c2a6
  | 6, 0, 10 => 0xf898360f41019852260d83c0c2b60f898360f034b583ea11306c1e0362007c4c1b0785583e260d818202a60f8bc4c1b0780d83e268806c1e0660fcb04c1b0781983e260d8040c1060fb404c1b078558521f1303c0c2360007c4c1b07a054521f0d83c0c5e60007c4c1b4000143e260d83c0c2b6
  | 6, 0, 11 => 0x7c441b0780d4001f1306c021550f888360f0300d8001d1306c1e0350fcc04c1b0781983e260d8040c1560f89836010301583a1f1306c0c2a60e898360f0300d83e260781846d260e87c4c1b00819a5e1f1306c1e0660f8984e1b078018521f1306c400660007c4c1b07a0943f2e1306c1e066
  | 6, 0, 12 => 0x2007c4c1b0081983ed01306c0c2a60f8981e060808d83e1b07818205e60f8984e0f030418001f1786c1e0350f888360f100198001f0d83c501050f8bc381b0781983f311306c1e0360fb404c1b0081983e2f0d83c0c0360007c4c1b0a8a943e1b07818501060f89836060a8a983e260d83c0c346
  | 6, 0, 13 => 0xf89836ad0781983a1f0d83c0c2861306c1e06080ad83e266c06c1e0662007c4c1b030a983e911306c1e0660f8bc360f1001983e260d83c0c0067e87c4c1b030a983e260da001e0060f89a001b0785583e260d818544d60007c4c270784143e260d805600660f898741b0780d8801f130341e066
  | 6, 0, 14 => 0xe898360f030ad83e260d83c0c8e60f8981e060a88d83e1b078182a5e60007c4c0d008194001f0d83c501550fc984c1b030a983a1f1303c0c2360e87c360f0317983e1b07818501562007c4c1b0793d83ed61786c1e0660f89836c5078198521f1306c1e0360f898360f0310984cd70d83c0c2b6
  | 6, 0, 15 => 0xf8bc360f030ad8001f4886c1e0650f9f84c1b0781983e260d83c2a2a600098360f0a8ad43ed01303c0c2362007c360f030a183e260d83c021560f898241b0781984c1b078182a2b60f888360f030ad8001f1306c1e8e50007c4c0f0a88d4001f0d83c2a5e500088360d078195621f1306c02066
  | 6, 1, 0 => 0x7c4c0b0781943e260d83c0c9360f898360f9a81983e260d83c0d0d60f898360f033a5880260d83c0c2b61306dc60f030ad83e260d83c0c6b668098360f030ad83e260d8341e0660f89836be0781983e269a06c1e0660f8983733078198801f1303c0c2362007c360f0317983e260d83e64066
  | 6, 1, 1 => 0x7c4c061508d4001f0d818545e50f8981e0611bfd83e263386c1e0660007c4c010308d4001f0d8040c5e50f89a401b030a98001f0d818502a50f899661b0780d9761f1306c1e0662007cac1b078198521f1306c0c0060007c3601030a143e260d83c061060f8981e950308d83e260d83c0d1b6
  | 6, 1, 2 => 0xf8984e1b0781983e260d83c061560f898360f034d983e260d8040c1760007c4c1b1901943e220d83c0c006000983606150ad43e274d06c1e0660f8983601030a983a1f1306c1e0368407c5e1b0781983a1f7c86c1e0660007cfc1b07819400260d8040c2b50f8981a0f0081983e260d83c0cda6
  | 6, 1, 3 => 0xf898361e0308d83e260781846a660006c1e06140ad43e260d83c0c0960007c1e061197943e1b078040c2860f898360f0329d83e260d9e81e0662007c4c1b0780d8001f07818502350f898360f1005583ed01306c1e0360f898360f0340da6e1f1306c1e0660f8bc360f0300183e260d83c0c236
  | 6, 1, 4 => 0x7c4c1b1b8194001f1306c020350f898360f9c01984c1b078040c2b60f89836010300d83e220d8341e0660f8981e061508d83e1b07818545e60007c360f032794002607818462b50006c1e062f0ad43e260da001e0660f8981e010308d83e1b078040c5e60007c360f0326d43e1b07818502a6
  | 6, 1, 5 => 0xf898360f032a584c1b07818570960007c4c1b0f01943e260dadc0c2a620098360d0781983e260d8800c2a60f898360f032d183e260dce41e0660f89836200081983e260d83c2a2b60007c4c1b018a943e2f0d8341e0660f898360f1901984c1b07818542b60f86c1e0611a7d83e260d818062a6
  | 6, 1, 6 => 0x5007c4c1b0781983e260d8040c2b60f86c1e20030a1a101f1306c1e1560007c4c0f0188d4001f0d83c065e54b098360f030ad9641f1306c1e0660f8981e060188d83e1b07818065e60f888360f0308d83e221386c1e0661487c4c0b078198001f0d83c062850f898360f034e983e1b0781806286
  | 6, 1, 7 => 0x1306c1e20030ad83e911306c1e1560fcac4c0f0308d83e260d83c001560f898360f018a983e2f1306c6e06600098360f018ad43e26078800c2360f86c1e200317983e260d83c0ca360f898360f1b81983e260d818542b60f898360f0080d84c1b07818062b60f8bc360f0308d83e2f1386c1e066
  | 6, 1, 8 => 0x8407c4c1b030a983e2607818462b60f86c1e062f0ad8001f0d83c0ca350f898741b07819a101f1306c020660007c5e1b0781943e1b07818502b60f898360f0aa39800960d83c0c2b50fcc44c1b0781983e2f0da001e0660f89836c50785583e260d8781e0660f8883680078198001f130e802065
  | 6, 1, 9 => 0x98360f410ad43e261d03c020660f898360f1000d84c1b07a080c2b60f898360f0aa4d83e260dab4020660f8983606000a98521f1306c1e0660f898364b0781983e260d8341e1560f86d00ba0781983e260d83c0ccf60f8983601030018001f4886c1e1550fa44360f030558001f1786c6e065
  | 6, 1, 10 => 0x7c360f1400143e2f5086c1e06684098360f030ad83e260d83c0ce665007c5e1b0781983e7e1306c020660f86c1e061400183e260d83c0d1960007c4c1b0783943e261386ca60660f898360f03039a101f1303c0c2360f898360f033498001f1306c0c0555d87c4c1b0785583e261386c1e106
  | 6, 1, 11 => 0xf899661b0781984c1b07818002b600098360d0780d43e260d83c0c1060f898360d030a983e260d83c062561306c1a0f0300d83e260d83c2a2360f8984e1b0785583e2f0d83c0ca360f8bc360f1b81983e2607818002360f86c1e060017983e260d834020660fb0c4c1b078198001f1306c0c4d5
  | 6, 1, 12 => 0x7c861b0781943e260d83c0c1560f898360f0301583e260da001e1560f898360b078198001f3f06c020650fb304c1b07819800000f86c1e0e40e87c4c1b0781983e221d06c1e0660007c360f030394001f1306ca60650f954360d078198801f1306c640660f899ae1b0781983e260d83c062b6
  | 6, 1, 13 => 0x3e260683c0c2360f86c1a0f0317983e260dcf01e0660f89836010308d83e261386c020660f898360f031298521f1106c1e0661487c421b0781983e960d83c0c2b60007c4c1b0785543f3b1306c1e0660f86c1a0f030a183e2f1d06c1e0660007d861b0781943e260d81854da6
  | 7, 0, 0 => 0xf898360f03001a101f1306c1e0660f898360f030ad83e260d83c400660007c4c1b0780d43e260d83c0c0360f898360f030a9800260d83c0c2b50f898360f008198001f1303c0c2350007c360f031794001f0d83c0c2850007c4c1b030a94001f1306c020652007c4c1b0781983ed01306c1e066
  | 7, 0, 1 => 0x1f1306c1e1550f898360f0305583a1f1306c1e0660f898360f030418521f1306c1e0660f898741b078198001f1786c1e0650007c441b0781943ea11306c1e0660f8bc4c1b078198001f1306c1e0650f89836800781983e260d83c0c2360f8984e1b0781983e260d8341e066
  | 8, 0, 0 => 0x1f1306c1e065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6a539b49ab6e6f26edd52a3ffff6a86ad91283fff54a89122ad5ca10a652
  | 0, 1 => 0xb962bd5dab6e6f2d5ad40a1ab644a0d5afedfda94448028401000000ab57
  | 0, 2 => 0x28949ab6e6f295246435a94e6d26a511203fff54a8b962bd5d022e272
  | 0, 3 => 0xfffd52a2edcafd7ffffdbebfff54a8d5afedfd1a750a8fffd52a2e58af57
  | 0, 4 => 0xfffffffff94ff809526ed7dab6e6a02a501203f945480fe53fe02e580400
  | 0, 5 => 0xfffffffffffffffff75522000000000002ad5d1a750a8fffffffda94e680
  | 0, 6 => 0xb962bd5fffffffffffffffd02240206adb9bcae58af576adbbfdda94efd7
  | 0, 7 => 0xb962bd5da94e6d26a53be00a10af57fffd52a3f7bff7ffffffffffff54a8
  | 0, 8 => 0x2c46d969ab6e6f26adbbfddab6e6f2fffffffca94afd70002ad5ffffffff
  | 0, 9 => 0x6adb9bc91a7fbff448d40a2448ab57d5afc9e9ab6e6f26edd52a2549bb5f
  | 0, 10 => 0xb962bd5ff94ff80fffffea34ee49a5b962bd5da94e680ff73ff5ee58af57
  | 0, 11 => 0xbb72bf5c06b007f95246435bb754a8fffd52a2e580400fbfbbfdca10a652
  | 0, 12 => 0xfded50a1b3354286adb9bcbffff6fad5ad40a3ffffffffb73bf5dab6e6f2
  | 0, 13 => 0xfdeffdfe56b192dbf747636549190dbf747634a94afd7bd66fd7e5491008
  | 0, 14 => 0x6adb9bca549b25aff715203fff54a8ffffdbe80000000b962bd5d022e272
  | 0, 15 => 0x6ad93697fdcffd7d5afedfffffffff469d42a3548fb5795246437efeeff7
  | 1, 0 => 0x6adb9bc9ab6eff7ffffdbe8000ab57fe53fe01ab6eff76adb9a83efeeff7
  | 1, 1 => 0x6adb9bca54910089332af5dbb754a82a501202549195f95244022e580400
  | 1, 2 => 0xd5afeca3f94ffd76adb9bcbfddff8d91202415ab6e6f2ff77fe37f94ff80
  | 1, 3 => 0x2a5012000220072fe53fe14a94a6d201ac00a3f94ff806a539a03fffffff
  | 1, 4 => 0xd7bd66b4a940480008c00a2e94af8000000001ab6eff7ff73ff5ffffffff
  | 1, 5 => 0xd5afedfc000ab57fbfbbfddab6e6f2fedffea1ab7e6fa0002ad5db945480
  | 1, 6 => 0x6edfdbea549190dff73fe02549190dfffffffffff54a8fffffffe4480000
  | 1, 7 => 0x880083efeeff7fffd52a3f94ff80fffd76b7e94ef80fffd76b6e58af57
  | 1, 8 => 0x1240035a94e680bd66fd7ffdcff85fedbffc9ab644a0d5afedfff94ffd7
  | 1, 9 => 0x68cb99cbe94ef80ff77fe23fffffff6e53da0356bfb7f6a539b4bf7bff7f
  | 1, 10 => 0xd5afedffffffffffe53ff480000000bb72bf5ca940480fffffffffb6fff2
  | 1, 11 => 0xfedbfe8006b007abb72bf5ffb654a0fe53fe011a750a86adb9bcbf7bff7f
  | 1, 12 => 0x15d0a640a06adbbfdff94ffd7b962bd5fffff6fa00002417ffff6fa
  | 1, 13 => 0x6a539a02448ab57ff757637fddffdf9524643406a007702100201ab644a0
  | 1, 14 => 0xfffffffe448ab576adb9bdff945480469d42a3f945d80469d42a1bb7f6fa
  | 1, 15 => 0x28401000a940480fffd52a3f945480ffffffebfb6f6f2fe53da03f94ffd2
  | 2, 0 => 0xfa53be03522fb726a511201ab6e6f20002ad5ff94ff8001ac01ff56bfb7f
  | 2, 1 => 0xfffd52a0000ab5700000002e58af5795206417f9454800002894bfffffa8
  | 2, 2 => 0x1ac01fda94e68095ac64b756bfb7f9524657e5491908469d42a3ffff6fa
  | 2, 3 => 0x2a501200101100801ac01ffffefff700000002e58af57469feffe549190d
  | 2, 4 => 0xfffffffffb7ffa8469d42a0000000095246437f95ff88000000035effbff
  | 2, 5 => 0xffffffebfdcff800000015ff94ffd2fe53fe03ffefff7fbfb9bcbfffffff
  | 2, 6 => 0xfffffffc0230028b842bd4bffffffff9ebbddee58af00fedbfe83fb654a0
  | 2, 7 => 0x346aeb77ff715200049000dfbf91282e58a652
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1839b03876e6f21e7dfeff860e6c0e1da01038608040e18201038708642
  | 0, 1 => 0xf9e21d0f860e6f0e18201038608040e18201038008000e1c2010079f7fbf
  | 0, 2 => 0xe1820103860e0701e2464378608040e18201038768040e1821903860e070
  | 0, 3 => 0xfffe0103fff87c3ffff9bcbfe08040e183e1f019f78bff9820103e608040
  | 0, 4 => 0xe1dbfbfbf80ff801e25feff860e6c01e7c1e0ff808000fe021c03e788040
  | 0, 5 => 0xff83fff3860fefcfe26000079f01030001fefc18778bcfffe1d0f800e680
  | 0, 6 => 0xf9821d03ff88743e183e1f38608040e1c39bcbe788040e183fff3800ffbf
  | 0, 7 => 0xf9fe1d0f870e6c2e003fe038708743ffda0103e78ff7ff983fff3ff88040
  | 0, 8 => 0xe7c6793b860e6c0e183ffff8768040ff83e1f079f7fbf007dfeffffff87c
  | 0, 9 => 0xe1db81c018707030001e0f387f8043e18381c38768642e7de010079f7fbf
  | 0, 10 => 0xe1c20103f80f800ff83ff0060e61b1e1c2190b860e6c0ff820103e788740
  | 0, 11 => 0xff821f0007f007f1e7c643f8768040fffe010fe608040f9e39fcf8608640
  | 0, 12 => 0xf9e201006187f3fe1ff9bcfff6e6f2e1821f0ffe0ffc0e1839b03860e6f2
  | 0, 13 => 0xf9e21d0c79f193f00587a3879f1f8f1e7c7e3c79f783cffe61d0c79f0000
  | 0, 14 => 0xe1db9bc078966b2ff820103fe98040ffff9bc001f0783f9c21d0bfe9e171
  | 0, 15 => 0xe1da6537fe0ffc0e18381c3fe087400601e2f3860f8401e006433e60e7f0
  | 1, 0 => 0xe182190387fffffff839bc00007fbcfe020003876ffffe1db9b03e7ee7f3
  | 1, 1 => 0xe1c219087890000e79e03007807fbc1e7dfefc79f193f1e000003e78f8fc
  | 1, 2 => 0xe183e103f80ffbfffff9fcff80ff8c18200407876e672fe27fe37f80ff83
  | 1, 3 => 0x1e001e000760072fe03fe3787686c201fc0103800fe80e0038003fe0ffff
  | 1, 4 => 0x1e3de6f40160682007c00fff808780007c000f876fefeffe3ff0fffffffc
  | 1, 5 => 0xe183e3f00007ebee1db9bcb876fefefe03fef3877e6fe0001e0f07807f80
  | 1, 6 => 0xe7dffbf87890101ff83ff00000180ce1dbe1f3fff87c3fffe01038608040
  | 1, 7 => 0x1d80103e7e8743fffe0507800f800fffe6537e00e780fffe0507ff98743
  | 1, 8 => 0x7c003f8008600ffe67d3ff88ff81ff83ffc3876e0f0e1dbe1fbf80ff83
  | 1, 9 => 0xe1c399cb800e680fe27fe03ff6fffee603fa0387ff87ce0039acb870fe7e
  | 1, 10 => 0xe183ffffff8fffffe03fec801f0000f9fa1f0c79f0000ffa7fff7ff6fff2
  | 1, 11 => 0xff83ff0007f0072fffe1d0ffe08040fe03fef01870000e1db9b0be78f87c
  | 1, 12 => 0x7c00fc00660b0e1db9fcff80ffbcf9e3fffffffe07000006437fff8642
  | 1, 13 => 0xfe039e038608743fe266437f89ffbf1e24603007e0073061c020387686c2
  | 1, 14 => 0xffff9fcfe688141e1db9bfff808780061de0f3f8099001e3de6f7876fefe
  | 1, 15 => 0x18601c0c0000680ffffe3f38008000ff83ffc3fe0e070fe039a03fe0ffc0
  | 2, 0 => 0xf8021c03860f870e1c20103876e7f300001c0ff89ff8101fc01f3fe9f97d
  | 2, 1 => 0xf9fa01007897fbf00001e0fe7887c31e206407f80f88000019acbfffffc0
  | 2, 2 => 0x1d801fb870e6c01e3c64f7860f8401e2464fc78919000019e2f3876e6f2
  | 2, 3 => 0x1e7c1c0c181180c01fc010ffe0fff00001e2f3e788642061dfefc78979bd
  | 2, 4 => 0xfffffdfff87ffbc061dfefc01600021e247e3ff81ff8c1e2404079e7f8fc
  | 2, 5 => 0xffffffcbff8ffc0000000ffff0ffc2fe7ffe0fffefff3f9fb9bcbfffffc3
  | 2, 6 => 0xfffffbf8007003cf9c21d0be7efffff9e39dcfe788740ffdbff03ff68040
  | 2, 7 => 0x3860e070ffe20100009000df9fa0103e788642
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 317 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 317 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 317 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 317 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 186
  | 6 => 123
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4fba681f
  | 4, 0 => 0xfd125bd8ed87a6af7ab61a39703852556f3b752259d89bbc4e8c0eb815f39611
  | 5, 0 => 0x49a574a348c179d247642cf34526ef8443fe3f31418c2a6840fc2eea3f9a6a393d7a87d6380162aa37e3a5eb36e6c8b8366e71a635897bd9356a32e5350aa230340dc4fd33619ad732b0781e32053f4231778844311129da2ce3c5992c5ce9db2b66a2db2aee4bc92960d230288d9f20283229412812136827b801ee276703692697b06523f223f023e752ce2352f7d622b2b23f21b5d50c2058882d1fde185d1f83c3fa1e37273116cbdbc61637624e1635af2f138a76a4135e5e93120ca1b4111a234f0fbb1d040f339df90cdbce570cba207f0cb0f0eb0b3632e807308f75068dd8170514ce1703784ca702f5976901e4ea80015ba87a0128c9a601066ea2
  | 5, 1 => 0xa0dd3c669f0e2ca29d685ced988d365998138e1697d09a259765a7cd93c563f48f028b4c8e8a343a8c2987918b8dabd38b1554c18a2101d68999395788b4a81886ac225d864426f984d44dd6829f12a781f950867c285e9f7bd105337a5685f279d197a07959a8bf765cb827759fa8ad74734a6970b27d536d90e2806b3d15f669f1ef6e698ea69e698cbdf66927b01c66d33321664ece7c65d655ee64f790eb6479090f6182b17260911c0d5fc4b3415e3244345b41aa875aedabc05a56301158aa4255567cb6dc5679a73351c0294d518c533e517ea54c4f4154564e092d784d0c50454c770c314baf03664aa7bd6e4a5b065d4a254feb49d012ed49be5705
  | 5, 2 => 0xfdb93c9ffcdbae08fc3a23a1fae238cff9c06dbff96e662cf92000a8f4385d19ee6b30f4ea680634e9c993eee91e897be7ceb94ee793b512e7878000e58a98e4e4bab157e152d218dfad1a5adf7434f8df20a3d3dcab91a3d9f00b22d9c7a2bed9ad7b1ed4cf0666d3ecc7c7d2c87f29d282abfbd077e84ecffad924cf4b40d5cdcb7877cc341275cb373542cb1e7674cad0e089c9d9e863c7f7dccec4936ad8c3dbe2e6c3cb1af8c281578abf08de57bdf21882ba7d3909ba771e1ab59fecddaa87ced8a9f6f27ea9b7d1e3a65d0e3ea655bdbca5e2e6eba52812d9a393dc61a22b8d0ea1b33360
  | 6, 0 => 0x7a37419577ab772a76699349744373fa73259031716a703f704b57ba6f149ea96edab9be6adaf0ae68c866b2685077d167d0cec2655387395f214d135f12804e5d0008a45a2704e9588575b057227ddb568a494f54cd25005246f92351d0eb2d4e181c2547cf14f83f9a6a393d08c2323c61b9213c2019e53c031f573993e2b938ecd9a837f33d3e37b848e4362910ed341dbe9632cbe8e732abd2bd3135faf82e91394b2ce3c59926f831bc25dd97ca25905e7a2352f7d62304940f1fde185d1c0f70781bda94ab1b6867671379cf5c12c3ee3b12bc9db91249c6e81103754510aca41e0ffabc5e0f2d56380ed4e76f0893e0840728131f046f0bf6003c1023
  | 6, 1 => 0xff1c5b1cf365db08f150752eec090fb3e540dfade4ecff9ee445f68de25e28a0e1cc0034e114841ce07f2fdedbfaeb30d9c7a2bed8c06300d071de20cc341275cb373542cb1e7674c9d9e863c8be71d0c5933e73c4dc379ebfb70f65bf98b147bef1a836bed2ec41ba771e1aba2e0454ba154586b024425faeadde77ace8e794aa87ced8a974081ba96ded2ca65d0e3ea5e2e6eba3330130a22b8d0ea0c9ccf9997e9dea970843d3941ee1eb91225c2090aa02728ffb421a8fd40b788d251d198c5f2bff8bef95da8a68fb87861e25147fbddc4a7df95a5e7dac210e7c76cc327be4219c7b2056a37a847ae5
  | 7, 0 => 0xf150752eba2e04541249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x810000038400000a1000001840000401000021040000c0100000104000000000000084000080100003204032084200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x2000100
  | 5, 0 => 0x47a43334444932791672487144465243
  | 5, 1 => 0xbaa62b644a9919377b78644b9147bab7
  | 5, 2 => 0x42486262624402361624b4abb4b3164a
  | 5, 3 => 0xa6a4a448917918478b1aac6131378418
  | 5, 4 => 0x6786479444947747a46643474444b44b
  | 5, 5 => 0xb3146a42838a492474464a9446
  | 6, 0 => 0x44a4644444a944744444444434444444
  | 6, 1 => 0x4749b744a4314343972446b4434444b4
  | 6, 2 => 0x444464644464744b4b4a4a6ba4944479
  | 6, 3 => 0x444444444449484444443444444
  | 7, 0 => 0x44444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 21 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 21 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 321 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 320 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 321 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144)))) (range_split (range_split (range_split z4_160 z4_176) (range_split z4_192 (range_split z4_208 z4_224))) (range_split (range_split z4_240 (range_split z4_256 z4_272)) (range_split z4_288 (range_split z4_304 z4_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 959 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 944 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 959 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464))))) (range_split (range_split (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576))) (range_split (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)) (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 (range_split z5_736 z5_752)) (range_split (range_split z5_768 z5_784) (range_split z5_800 z5_816))) (range_split (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880)) (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 479 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 479 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(10, 2), (11, 3), (10, 8), (24, 8), (11, 9), (25, 9), (11, 43), (24, 16), (25, 17), (49, 17), (26, 18), (27, 19), (51, 19), (27, 59), (49, 33), (42, 34), (51, 35), (42, 40), (56, 40), (57, 41), (42, 43), (49, 48), (56, 48), (51, 50), (58, 50), (51, 59), (57, 59), (58, 59)]
def r1sG : List Nat := [10, 11, 10, 24, 11, 25, 11, 24, 25, 49, 26, 27, 51, 27, 49, 42, 51, 42, 56, 57, 42, 49, 56, 51, 58, 51, 57, 58]
def r2sG : List Nat := [2, 3, 8, 8, 9, 9, 43, 16, 17, 17, 18, 19, 19, 59, 33, 34, 35, 40, 40, 41, 43, 48, 48, 50, 50, 59, 59, 59]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 37
  | 5 => 77
  | 6 => 26
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x66c541aa
  | 4, 0 => 0xeafbf0dde8018b03e6dab5c7decce239dd78220ddcb10fa9d0e79b6cc55bddd0bf7b409c9e7dc88f9b543f319715140594f08bc9943fb5c6941aae2b8756f12c768a422b68471b4c61b0db4e5e7fa3005dce95b3536e1be64ed616e34bb88bf6487938ef476d62593d69bc1330961a862fac100c2da943a42963ffa824ce78441d68a1e71d65c3ba16ded38615038f7c120929a2
  | 5, 0 => 0xb1ed9e36a20afa299d149ed09cc8eb909b543f31987c99cd95f4a8c5921fbbd99113e5438fab0a8287103efd7cb1d5ec795292f6774fc68e730a829272c14cf172b8b354718d9b286ecbae436e74fb2e6c4a3b78670f24d1670c46a4641c84cb5fc1321f5bf39d3a5bafac8c5b7d8c7758f87f2153adca9f518fca97511efd444ed616e349ce25c8476d625944c40fa43e30e43e38c9eb1637bc70d835136f9d33c71f2e31a80ded316393e7308138b1307c8cba2f4aa7302f4793972eb3dbda2d6c833b2a61473028736523264324a3230c595e21c98ad11eda70191c2b91e01a8e1e5619e4fef415038f7c120929a20f0260ba0921c3860387678201e47fac
  | 5, 1 => 0xf3af9f79e9763762e7330584e6b85090e4fac21bde970eb3ddc13115d0fd7416c9476eb9c7a7fedac55bddd0b71e5a6cb5dae5b8
  | 6, 0 => 0xff8168a2ebb17d13e4fac21bdf9b2bafc55bddd0bb341e12b5f0be62a967b5099cc8eb90987c99cd9374a8b29113e54389a9dbc07a230fa478f12a1a771306257407ca1a6ecbae43638b81de5bafac8c4638bc0343cbfcf33d562263104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c50505050f0f0f0ff0f00000f0f0000f000f000f000f00303030303030303f0a00000f000000c000c000c000c00a0a0a0a00000000
  | 0, 1 => 0xc0c00000c0c0000300030003000300f0f0f000f0f0f00f0000000f000000f000c000f000c0000f000f000f000f0000f0f00000f0ff0a00000f0a0000
  | 0, 2 => 0xf0a0f0a0f000f00f0f0c000f0f0c00a0a080800000000c080c080c000c00c0c0c000c0c0c00c0f0c0f0c0f0c0fa0a0a0000000000f0f0c0c0f0f0c0c
  | 0, 3 => 0xc080c080c080c08f0f0a0a0f0f0000a0a000000000000e0e0e0e0c0c0c0c80808080000000030f030f030f030fa000a0000000000f0c0f0c0f0c0f0c
  | 0, 4 => 0xf0f0c0c00000000f0f00000f000000505050505050505c0c0c0c00000000f0f0f0f00000000f0f0f0f0f000f00f000f0000000000a0a0a0a0a0a0a0a
  | 0, 5 => 0xa0a0a000a0a0a00f0f0f0f0a0a0a0aa0a0a0a0f0f0f0ff0f0f0f0c0c0c0ca0a0a0a08080808f0f0a0a0f0f0a0af0f00000000000000000000f0f0f0f
  | 0, 6 => 0xa000a000a000a00f0f0f0f0f0f0000e0e0e0e0e0e0e0ef0f0f0f05050505a0a0a0a0a000a0000000000a0a0a0aa0a00000a0a0000a0a0a0a0a0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x1444c0414404040841c0414c040414700a414448041441d144043c0414400e434c1c04101009414b1c041c028942041c041441c641440034
  | 4, 0, 1 => 0x14471b414100a41441c0415200a41440464107009414718a414401a41571d941400ca415804041570404584040414418341441d541445004
  | 4, 0, 2 => 0x10718941000c941447c045841c047841dd4
  | 5, 0, 0 => 0x144307014d1441c058d61078163144040514484701639841e058c51c0296314494358c506029451079005005107190014400348c5107816315280a588584781451078065
  | 5, 0, 1 => 0x5101012e1441c050051c029041e026851441eda16c14492058c5107ad4510701b5a8510701631200c9578510701631447e051441c10145a441c051441e5a1671441e05
  | 5, 0, 2 => 0x1441c095451073c051441e0a1631018095158107016314b1e058c780a2563a841f1540510701631441f058c51200d455c41c058c5101956c1441c058c51e529631441ef5
  | 5, 0, 3 => 0x8d610181621441c058c511381631441c050041c0252314406051441c0256314c06058c51e0294510700658c5112814510783258d010f816314480e58cd30781631070095
  | 5, 0, 4 => 0x510700358c51000d4510701951441c0756310780958c512069631600ca58c5601814511c1c05d0510781401441c048c5107cd4510700a5
  | 6, 0, 0 => 0xba31441e0602314780a58c510780068c510706068c5a441e068c510c1e068cd1441e0600510782858c5107920602314480358c510782868c510783768c51078036da31441e060231441e058c51351e06
  | 6, 0, 1 => 0x8c510780a68a31441e0602310780958c510780960001441c048c51073e068c56041e068d01441e060231441c050231440605
  | 7, 0, 0 => 0x231441e05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb93bc57956adfffed7fa8d5eadff46c43a8fed7fa8912ac576a95200
  | 0, 1 => 0xb813c0044c01a8fffffffd4c2da8d5eadff2a152000128057fed7fa8
  | 0, 2 => 0xffffffffffffff6a95200b93bc57b93bc57bb3fe576a95200fffffff
  | 0, 3 => 0xb93bc57fed7fa86a95200fbbfe5728110006ed53a84080000fdfbdff
  | 0, 4 => 0xfffd200fed7fa8956848db939000fffd200fffffffd5e80006a97b72
  | 0, 5 => 0x6a97b72ffffb726a97fffffffe576a97a52fed7ffafed52000002dff
  | 0, 6 => 0x4082972fffffa8fbbff77fffd68d6a97b7200029726a97b206a97b20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf91bc431e69fbffe03f80e1e207c06e43bce002000e102040e196040
  | 0, 1 => 0xf803c0000e003cffe3ffce002000e1020401e1df8301fc07fe003b00
  | 0, 2 => 0xe1f607cff03fc0e112040e112040f903c40ff1ffc3e182040ff1bfc3
  | 0, 3 => 0xe113842ff97fc0e002000f99fc43e1120401efdfbfe182040f9fbc7f
  | 0, 4 => 0xff1a040fe020001e6848df91a040fffe040fffe07ce1e2040e197b72
  | 0, 5 => 0xe183b70ffffb72e197fffffffc43e197842ff97ff2fe020000001fbf
  | 0, 6 => 0xe182070fffffc0f99ff73fffe4cde1960700001b32e003b00e197b40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 77 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 77 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(36, 4), (37, 5), (24, 8), (25, 9), (28, 12), (44, 12), (29, 13), (45, 13), (24, 16), (25, 17), (49, 17), (28, 20), (52, 20), (29, 21), (53, 21), (36, 32), (37, 33), (49, 33), (44, 40), (56, 40), (45, 41), (57, 41), (49, 48), (52, 48), (56, 48)]
def r1sG : List Nat := [36, 37, 24, 25, 28, 44, 29, 45, 24, 25, 49, 28, 52, 29, 53, 36, 37, 49, 44, 56, 45, 57, 49, 52, 56]
def r2sG : List Nat := [4, 5, 8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 20, 21, 21, 32, 33, 33, 40, 40, 41, 41, 48, 48, 48]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffd4a3f53fae4f0aff12bf1e67366ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ff8000e03f800f003f000f1e63366ca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 8, 24)] (by decide +kernel) (by decide +kernel) low_46

namespace S_63
def pairsG : List (Nat × Nat) := [(6, 2), (10, 2), (7, 3), (11, 3), (6, 4), (36, 4), (7, 5), (37, 5), (7, 39), (10, 8), (24, 8), (11, 9), (25, 9), (11, 43), (14, 12), (28, 12), (44, 12), (15, 13), (29, 13), (45, 13), (15, 47), (24, 16), (25, 17), (49, 17), (22, 18), (26, 18), (23, 19), (27, 19), (51, 19), (22, 20), (28, 20), (52, 20), (23, 21), (29, 21), (53, 21), (23, 55), (27, 59), (31, 63), (36, 32), (37, 33), (49, 33), (38, 34), (42, 34), (51, 35), (37, 39), (38, 39), (42, 40), (44, 40), (56, 40), (45, 41), (57, 41), (42, 43), (45, 47), (46, 47), (49, 48), (52, 48), (56, 48), (51, 50), (54, 50), (58, 50), (51, 55), (51, 59), (53, 55), (54, 55), (57, 59), (58, 59), (61, 63), (62, 63)]
def r1sG : List Nat := [6, 10, 7, 11, 6, 36, 7, 37, 7, 10, 24, 11, 25, 11, 14, 28, 44, 15, 29, 45, 15, 24, 25, 49, 22, 26, 23, 27, 51, 22, 28, 52, 23, 29, 53, 23, 27, 31, 36, 37, 49, 38, 42, 51, 37, 38, 42, 44, 56, 45, 57, 42, 45, 46, 49, 52, 56, 51, 54, 58, 51, 51, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [2, 2, 3, 3, 4, 4, 5, 5, 39, 8, 8, 9, 9, 43, 12, 12, 12, 13, 13, 13, 47, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 55, 59, 63, 32, 33, 33, 34, 34, 35, 39, 39, 40, 40, 40, 41, 41, 43, 47, 47, 48, 48, 48, 50, 50, 50, 55, 59, 55, 55, 59, 59, 63, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 39
  | 6 => 544
  | 7 => 1185
  | 8 => 368
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb991175fadf2db3f5d17892f42cf26aebb6b2fbe776916be22d262ae067d8c0dd12c799cc56916ac6d8997ec0b7698db96cd545b6eed59cb50a0ae4b434601db171b910a6385704a2278ce2826ba6537e2822a27a0c9bf775a9d19672fde34c71a1bea06e9b18eb54b10d0b4cd75e00497d214c47c492f238b6d6a12baf86b428d7f3c027f04b551ede97f30d56059f07265b86046743000017a2db
  | 6, 0 => 0x1d4a39ee1c89f04f1c69b91f1c1b3f1d1b617bdd19d4430a197e5ef618c903e617b693a7169f6270163ee1681615b4911396ebd4135e90b8130cb00912f8782f1233676912144d911161e45f114d5ad811274d230ff46ee00fb527a70f47b66e0f468fe50f34cc290f03be700ef6dcb60e6c4d7f0cce62560b231d290b10de740a532bb4099c1e5e09141e6f0889d267085d7afa07fd75a807d0354107c7ef3007b4d0b1076a3e3a074e1f2f0728c52106f786ca068d7f01064bea6c063eb5690607086f058871630529cf5d04ebb28c04611fb3044f6ee3040225c9030773d902b9adef01b5901d00eda6d000d9416700cc3594006244bc005988590012918d
  | 6, 1 => 0x383bee6b383a77d137f139a4379525d7377d550c3703b4ad340feda733f9600a33dca40d3348a08533343669325beb01321be8da3218c14b318ed2552f910b522f19cddd2f16d6662f04ff262e8e07ac2e62a3c52dfb73dc2dd1ad8b2c5315b62c257dbe2aee85942aabb1002a836b2f2a4c7b362a4b54ac295f5497291f44a828bc16a1288252a7287b697b2858b896280571d42801900927f04b55277272fa27608b4c25f5b6ce256b66e424df4e5224b8a0c523f5ee35237f1c912374b284234d2718234953f3233c9c0122fe4cef22ced8f721d5b45620d45b3b20cc838020689d7c205b78dc2006e5441eea5cb71e55ff281dde58651dbce7291d5098a8
  | 6, 2 => 0x5956b601580f57e757f8286e5738c896571aed1956f6c05a5609880c55f28404558acbc45523c47b54dd268854761e8b546f4794546421c453ed5d7f53c0a33553b9ba0953792fec52bd9f8f50e4481950a17daa4e150bd04ded216a4dcc17ce4da4982c4d0c75174cbc9d3b4c81bce74c73adc54bef001a4b0b17e0491e2c4d48deb89248dd3dd446bd5f23468652ba4671e38e45fdbc6c4555d85f44e470f943aebfc643a66a4d433abe0642ad9c654296982542766cfd4274edd6424b10224182607840e93c7e40b1764b40a68c9d3fdd0eb23eecd2843ed41cf93e471fb43d6089e83d45543c3bb28d163b1ea6523af3b84e3aaaf6cd3a151ed1396aa3ac
  | 6, 3 => 0x76bd09cf76741716750bf065744668cd74297a2b741b8e62738645cd72fde34c722867477171ba327154d3597017d87b6ee913736e2223bd6dce3ec56d7dcc7f6c7f9b286c0a59d96bcb920c6ba26c6a6ba22ebc6ba1925b6b0090b56addd2ff69fd26ac69ad4ed067e04e2667ae2a06671aeac066ad06a566828a27666f13d4664a7a62657e37b6657019e864c47c626493b3bf6447184c63dd0a9b63d624c263a44e82637dd5906355e50b624689f461464e055f932b0a5f6984a95f5e64795f1458955f06e1195ece62175eab866d5e5908365e2a31075e2725205d4346da5d013caf5bd60b9a5b7e003f5b49d8815abb562f5a87e8975a434fb4599658e7
  | 6, 4 => 0x9483fdc9937c620d937363cc92868b26917f7b8591639a73915efa7b8f4b88a18f2f69968f1475508ee932258d8bf1178d5541328cd044928ccbfc1e8c9add628c6da9628c5cd5bb8c00a5f58b2733418abef05a8953a5b98892e051878e82d6868e67f085695b09854eac188519a7da84d9857283e762d583db047683858d7e82e251ea81c973e88111cd6080b6dd7980a2987a808545537ffda3e77f4858967f3734197f32b6d07edfdb1d7e75bf247dcaccc77d56143e7d0a68257c60469e7bf792ae7bc996417b94c20a7b3832d67b17d6b57ab6d2f37a9b11227a6f5a907a56c64c7a108ef87a0c9bf778a79dc4786eb1d477c00d7577789a2c76eed6be
  | 6, 5 => 0xb0e5bad3b0a8cc00b0001035ae4df4c3adbfd3a2acde05cdac59af4cabb6b41dab99d814ab8bfbb6aa7810b9a9e02d41a9d951eaa9d70228a989727fa8f1578aa63e9e1aa6293a7ca61cbb88a5ca04b2a5c8de28a502294ba4b0469ba3f17190a37f1985a3445205a2cc197da2a12c99a26b1effa228cdd5a219dcb6a1d651c4a1ca3707a1bdb771a173404aa07725d09f0493a29eba257d9eb63d339e6cc6c29e671a679e0d8a9a9e0b50bc9dca5ceb9d3c1a939d0557f29c7a66dd9c1a15d69ade398d9a64879f9a3f3cf79a210f4199bd0b2a9950f833990af57e989e0221988e34309885739f97a78488973420ac96fc981195dad0b694c75a879497ef00
  | 6, 6 => 0xcf572473cf330d3bcef6b968cec1f621ce5c1ebbcd393586cd31eaefccec3d11cc488516cbeddc88cbc47570cb60df43cb58071bcab22979caae937eca85d20cca50469bca1c25c8c949a14ac889fe93c885b61fc8549763c83efe5cc6f8c983c6283815c54afa29c53176f2c52ff14bc5127b93c4e6d6e9c49bb5c9c4769010c45ac750c3a85e1ec18ca023c17b45e8c145deb8c125c4ecc035039ac021bcacbfea10d8bfa11cd6bf666da2bf197f6abec70359bdd81e3ebc3a33c1bb5a982ebb432797bb0e3f4ebac90f2dba7de778ba43ef67b96cd545b8975940b892642bb8729aa7b5b18193b55ace8db434601db35a52cdb312af53b2f9f9c8b188a095
  | 6, 7 => 0xee853c4cee8074eeed8ab358ed2150faec8faf72ec23bed0eb764b40eb4cd050ea29e71be8d7f4e2e897bfcee80a176fe771bc43e72d5d70e7156822e6ed3bcde6c47bbfe6b6a718e68a060ee67e1a31e57ab028e57667b4e54548f8e3fe0b68e3e97b18e22d262ae1d78511e1890723e17de153e0b59431e061b573e041ed9bdf54b7a2de7d51b8de167681dd1a5b1cdccdfb91dc91ce6bdc2bedacdc07ec56da91e211da4beb93d9f9fb5ad9afbb96d95f9d0cd83c308dd833d92cd7f30275d6aed120d5bf42e6d59e56b2d4f933abd4d440ffd2d32e1bd26f97eed24d5f03d1c5a1a2d1c0e224d1948ab7d11cc109d0bc9dfad061f1fecf994254cf879184
  | 6, 8 => 0xff7670ddff64ec51fe9ded11fe6e92e8fdf9659afd03f230fc077b04fc02cecffbdc5923fbafc72cf9bd7ce9f94acfaef922a4aff8d39dbaf8524b5cf7ede53ef7471fbdf5a0b63ef5960aadf58e1874f52a4ceef3f80dd1f3ef80fbf2f623a8f2aa959bf23f7728f221ca1bf1bef9a6f1389fc6f0344cfcef604983eec769e7
  | 7, 0 => 0xdc479fe0d6a41550d52fdb80d3c03aa0d39b4950d15d59f0cd48c5c0cce62560c8fcf4b0c4d96010c12d1f90bd00f4f0ae4e73e0ad0b8df0a7bfb9f0a6dfb220a0eeb5709ca1cde09baeccb09b8d4f8097f42550895d519086df8bb0801277907cb8134077e2f71076a3e3a0750f59206dccb2c06aa9b830694c23505c6c8a205c0e5f60584bedf057f5827053be41f0537870a0532d237052c793804fa6d9d04be8b60041cbc310408fbf9034547c702e42d5302c4fbd3029758200245bf83023de7c8021f22460212a70a01851965015f401001387c5e0129179e00e24e8900d64fc300bd628100bcc889009978f500868fed0069d02200339b290012918d
  | 7, 1 => 0x195e4838194a9f681929eff61907eea118f41537189eabce1867aefa181b6ec817ec8ed517e0543f17919cb6178e4e9e176b84f01714a0de16d1054216c7550716c4ecbb16bb34f81635ced61586e4e015653d6815613a26155cc9571515e26115154c3c14b7c4bd149a4ea11425a526140370d213fda56313f1bd2713deb8c613d3a4da138bc72e136036f613602742135a76ff1357233a133bd6551227f09d11ac3450118ab44a1158f64f114d5ad8112ec5f510da826310c9a57610b47c75108dfb001082e40b106d9edf104dd56b0fb89c5c0fb5a8b10f47b66e0f27162b0f232de10f1d523d0f0e4bb00eeac9300ee2931f0e5684bd0e375c160e233f92
  | 7, 2 => 0x2afbe5a92ae3339f2ab2c1112a9e670e2a5af2ea2a3de839297f45ea290449ee287632fc282ec36b282e0aca27d6774d27c9fb3926db802f2695edf626723f67262eb20e25fd7cc625ebd67325c7bf3b24d5ba0324bc32c924ac224e246ee10623efb98522f2275b2245a57f2222da932217f0e5218a645621883b5721677a512129344020b45b682076b11e206d00e32059c65c20448ff3202acbd22014b8842013111e1fcadddc1fc4463e1f24e3771eb1f0a11e82e74f1e41518e1df4fadf1de8e6291de8a87b1dda8a961daf8ff81da91cae1d9769031d2962ec1d1ff9bc1cbc6c011c6ef0421c6686f61c3444581ba9074c1b01564c196c97d41968ee0f
  | 7, 3 => 0x356a9e69355a85df3558608f354c0f9d354b3e7e3545db6c3526544434ea9d8534c7ce2534824e4b340feda7340c055d33f8b6f933e033d933df7b7b33d8322e33bf90e333b8069c33b3dc6c33b2c29e334a0a1c3326806b32d53144328dd6bf3276ea7c32681bf43260b7ac31ed32dd311656bb3107d3ae30fab30230f40e0b30b123c53050d8d7301c9a442fcef3112faa7f832f9ebac62f8670182f3d7c162f244e602f1c546a2edd7aa82ecf95bd2ea6c05d2e7cb76b2e7b65df2e73ac012e1f778a2e19b6e22ddbe4da2ddb3bc92dd5e4112dba570b2d81375d2d7eac952cfd4cb22c81bcac2c5db9652c5315b62c13df762c002f4b2b7d99b12b68f2ff
  | 7, 4 => 0x45f4fb8345c2dbcc4599525b4566e4914555d85f4515b2ca451526ee44b1607243fd432643e3fd0e43c2fb0343bdd24743b2a68f43a5743a43a4a4f9432c864e42bfc82842b870d0423d3c4e4234b33241e6977c40fbfef940dae8f1406610193ff1e5783fbcee743f36e8fe3eadf8b13ea34f7a3e9bf4f73e471fb43e45de773e2a98cc3e1c72803d964f053d69084c3d5db2783d35d61a3d03c2b33cfa499c3ceaa2313bfbc27a3bc75aa43b27d3a13b1ea6523a9e17353a57310838f9c63438df448338d4e1af38d0d95838168c59374bf4fe373557a1371fff31371be0213709d18b36f8386a36c90eb0369528c3364f2538362a412036271d6f35937adb
  | 7, 5 => 0x51d54e5151ccfdab518fdc6151750ba65142489f50fece0850fcb6f250fc21b750fc017750f4e59f50f2957050eaed985070e4ab5051ca7b5032f2b9502eaa454fbc89ff4f99b7914f968dac4f7e88544ee29ddf4eabf50f4e5a8cf94e40162e4e3475334e127cc74ded216a4deb64974dae62e54d8bf2394d2e31ca4cc68be54cc3be474cba213e4c2e2dab4bf1bf454bea604e4bb7c0614b9c124d4b6d7f204b4480574aee95694ad4adef4ac781234ab096b74aac3dc34a2917854a058ddf4a04c69849622c004904ab374887d501488041ea4879a9734853a48d4819470e478f50af474a10fc472aea9146de68bf46da15bd46a5aa93467e11b74623f110
  | 7, 6 => 0x5f1e84675ef22cfa5ecff8945eaa7e4a5e917e035e7bcc6d5e06b56e5dd275755dd010335dbd715b5d97f1e35c46243c5bb9c0fe5bad772b5b9966485b7e003f5b791fcb5af33ad65aca5d735ab8a9c859d2e09259cc583a59cb464e5992e51b594545ac59166efa58d923b1580f57e7580aba2258039e4a57d412c6578258d056f3747f56dc016156cbbe3e568b2482562c126855dcb79c55ca845455b239a6558acbc4557784d655440dc25539a68b5520f17955073dee54acc0f0548e179a5478803b546f47945466d4b0542a9fec541ccb8353dc75bd53b9ba09539e25065385da58537ad372534ac4ae530dd69552c060905271f78f52368d015209cebb
  | 7, 7 => 0x6b408f3a6affe7c36aea83286addd2ff6ad97ffd6ac5e7666a9e81306a6c21046a6356dd6a2d75566a13ecfc69fdfe6a69c7945069b46fdc69548d2468badc8d689eda7667bd3c8767a3272d67a1484c6775df166739e71167068df5670425a966c0728d668b0c226658320f664606fd65dc67c36594f47a658fd5736564da556558c71d64ef0a7e64a6aa8e645c9d1363ccff8763965c2863631456635ccb64632c349262ef45bf62e9c1c962b4f35b629b960b624689f46245d4796242053b6204ad4761d9161e61c7627361a59074616dfee361597ca760bb785b6098d66d608a602b607f4507605ea91860513f656030d05e5fc3c3085f71edf25f66e644
  | 7, 8 => 0x757cf46474fb6bb774a86c37749137247484cbd37480d24774730a657438a398743129e8741c5e4c7413256c7404923d73fec65d73e8c98073d503c773d319e273944620736c3eab7363d2567357c994731d845a72fae8f172f0dfcd72bc21e472ab5f4f72929234728a2c6b71e7969571d8fff671cee00e71c5b78b7192f2c971686d2e71541dde710fb162710533a270f3945670cc7a7070ac39d17098f8c17065cf2d6f987e2f6f43ea976eec8df16edf7c9c6ed13d906e41a8da6e3d60666e3433cd6e27620a6e0cd92a6e0c41aa6d89a1566cfbca986cb4bf456ca5bfe46c873f416c734e9a6c6767be6c0ecbaf6beb50a26ba8875c6b9ca6a46b584470
  | 7, 9 => 0x82b6236a8285a5d8827719248236f38f8232e66481dbb5a8817986fa8167be34813346f98130b74080a2987a80458e7c80355c7f803070bd7fda735e7fcb0c4b7f7faf457f7eeee27f7cb5047f68fc7a7e9642097e5eb0787e151cff7debcb257da992dd7d9e80da7d6e9ad67d02a2e17d00d2c87c960f687c6b304c7c3f68397bdfce387b768f437b6d87f27b5f89e47ad078527acc2fde7a9b11227a5716df79ff987879f15f8f799d34767976ef16795984b5793f4342788ad862786eb1d4786dfc59786a66567862d68978367974782718a177f91bf477ecd18a774c34fe77300fd3770519ad76bbf7e376af784d768b955475f5621175f001ec75885984
  | 7, 10 => 0x907751c89073d5f29063d3a4900e35ef8fd11df98f70e3568f6d04c48f46575b8f2f8aec8f1475508f0950aa8ecc8e8d8e5910f58e4e66158e3d634f8e29d7d78e1d627c8de28cee8d9ceb668d9225708cd297818c9493468c839dfd8c3afb688baa2aad8b61a7168b33bd8c8b2f2b7f8b226ac38aa3ab568a26ee3d8a224c288a1656d28a0183ea89e9d6fb89c707b2898c341e8964002f89274b77891c2945888b0dc6884bebd287e29fff8782d64e8778f3be87592602873c288b8739d4ee8737715887276c6e870c485c86bddedc868e67f086453eb985c3ded68574e5528519a7da84b611ad84b1beab84075be383f73f8a83db0476838cae8a8304c4bf
  | 7, 11 => 0x9e99c5e79e6a3a109e1c6a839dc5ba499daa7bcd9d61fcce9d533dd29d4e037f9d3f16bb9d3e8f329ce503cd9cdc8e519ca6bdbc9c926e6c9c8a9eb19c6d66999c15c5d99c14133a9bd7494f9bce6b549bcc03089b6f9ad19b3cd8b89b2dce579aeb76b19ade398d9ab8455a9a9a44729a43ff869a3d974f9a1dcd2a9a05b94e99b6e7dd99b2b20c995be1e199581412993636ee991ca95b98a20661985e398798455cd79836ef2697e2ad7a970db1d896f04a0d9635dc4295d6492b95cdd5a69553881e954c1bfa952c1b279421764c93c45b1293a98caf939c8143938d5b47934f2dc49277c35992646ea391ecb7d991d39d7891b41eab91b3d82e90c5b55c
  | 7, 12 => 0xb1074598b0c888bbb094df54b085131bb05f3adcb05b9922afbbda67af7e5c2daf470c66aedd696eaedbeef0ae515de8ae43e66cadcd7a96ad642a73ad35d9b8ac2a5629ac203c81ab94a992ab49c28aab141e4aaaf7e2b6aaf36980aabb0592aa820f7faa5036e3aa25f412aa0b2f28a9c34916a9801ee4a9744f92a947f467a8a83ea4a862bd1da7ff4628a77db8c7a778c454a76199bca7352dc1a715035ca7070867a6bc5e71a683dfdba6768364a65571c8a6365dcfa5c927e6a4b7b929a3a12717a37f1985a33c3edda307e057a2fc112ca22d274ca214873fa18ed7a9a16d9d43a162f7dca0cb8f37a0c6eeada0086c999f71efd49f67cab99ed62931
  | 7, 13 => 0xbc4e049dbbff4eb7bbecc5edbbce6b82bbbca07bbbb4f983bb475f2cbb0d1c18bb05c3b9bade97aeba6ddb7aba0e68efb9f6f76eb9cd3fe6b9c476c0b9a8cac8b9a82248b96466bdb95bf854b8fa157bb8bf1ce9b8b4c543b892642bb8852f28b881a6f5b82ebfcdb8203568b7aef41ab7a8f6efb793cbc6b77e00c9b6fac3c3b657f013b645a547b62871f1b5fb2458b5ca4c10b5ac1927b57154edb55cad6eb554a760b54a1540b53755eeb4728320b46b6fb3b46a988ab4497cfab4449263b40181b5b3c9c30bb3520c41b334208fb3268dd7b312af53b2e153d5b2dcfa5eb2a00218b29c2d66b299699db292ea5eb23ccd8fb2367835b2069b61b1200722
  | 7, 14 => 0xccfecc85ccf29522cce6e03eccbf29a0cc476d78cbf50b6acb87cac1cb877e07cb69ce5ecb4f5e73cb349801cabe2c2bca54dc08c9f8ee7ac9f3d846c9d81675c95b1a9dc949a14ac9326c37c90b667ac900de10c889fe93c87fb9aac87d6749c872647fc85ea015c7e4a317c4d7be61c48380a3c4745bfcc46975e9c45b15b3c45ac750c3d12e09c3a85e1ec35cbd48c2c79a78c2ae0e34c29ee904c23ae89fc17b45e8c14db770c124aa0ac102d8c7c0e46e0dc0c61beac091d8acc01666bdc00f909ebfe5d187bfa11cd6bf52f044beab9042be4f2cdbbe16890ebe14a030bd9d51f4bd575833bd569d44bcfe4169bceead95bcd904bbbcbad1d2bc878051
  | 7, 15 => 0xdc56894adc240b61dbd7e2b5dbd32fe2dbaaaeb5db73afb5db3dab48da34e9b4da1a3f7eda0f077fd9c9b650d9c3afa4d97f9688d95b6233d8efac19d8ed43cdd852b343d825c4b2d75e8d0fd73f0427d719f753d7076ef5d6dc649ed6d828a2d61a1439d5fe0fffd5c59650d5b41e40d5a576d8d5961590d5605e9cd51552b6d4f0f799d466f399d3eac63ed361a346d342f70ad32f5de1d2b65212d2818fffd25fdb2ad24558f5d1cce4d6d1c6eaa5d1689b67d13543f8d1085540d0f86a60d06fa9abd000bef7cff5abb6cfb35410cf6ae6fbcf0bdce5cef7f5b3ce6b0b63ce43ae61ce361821ce317d5ace1ce070cdebb28ecdc18071cd5d3db9cd58f545
  | 7, 16 => 0xe8e13f4fe8dba282e8cf8ba4e8bf8377e7e58adae7bd6f55e77177a8e75621b1e72c0a9ce6e489dbe6d3c175e6ce78c0e6c57e21e67d713fe67125ffe66072a9e62b425de61c5f1fe57ab028e549cb3ae50cd6afe4ae95b3e4966ad9e446398ce42f31a7e38d9811e3518b52e326f465e2dcb27ae2cbffe1e2ba2073e2b96760e2b7708de2a3a791e29557f5e1f35799e1d78511e1c39079e183f5d5e162ce29e1560784e0f74a87e0e4ad7be0d65099e081fa10e04d6edddfbfc015df6ad04adf51b9fedf21d78fdf0bc77bde9849e3de8ede08de4dbcd2de498400de3480bcde165839dd4c907edd29ad5edd28cce4dcc9e4eedcc2d6ebdc91ce6bdc8e32f7
  | 7, 17 => 0xf8d39dbaf82e5cddf82530ccf8249aa7f79c521ef7568747f732ec91f6b5bc52f66671a5f60f61a4f5e05daef56e4c46f5373f08f469dc77f43f2e9ef3e9d0cef3a4cbb1f383c215f374f7f6f34b22e2f21939acf2091ed0f1fe0360f1de31ecf1ce1097f1a6f290f165d328f12bd3c4f115e1fcf0b4a34cf07522b8f06840feefd05fcbefa703a7ef9917deef8bcdfbef7db586ee803053ee60f2f9ee5cbc09ee4a0ad4ee2e8df6ee28865dedf34286edc1f2daed7dc820ed652011ed1724e2ecdb1823ecaefd5dec663f4bec64835cec4ffe10ebe8a748ebb11d6beba52384eb222eefeb0d82a6ea6043fdea5edef2e9eb6b25e9d791d3e9a37503e95e1494
  | 7, 18 => 0xff86098aff52eed6ff3d1588ff0316fafe24198cfd8afa16fd87d69ffd2ce99afd03f230fcef1659fcbedbcdfc02cecffba0428cfb88fb78fb50f6a5fb3e6e67fb31eed1fb2e4632fb2abd33fb10699bfaf3b970fadb6ec2fad792e2fad3ffe0fac5e212fa2b1dc8fa00f519f9b38880f97849c4f9552142f94bec57f9208f7cf8ffd0ff
  | 8, 0 => 0x2781934226c74c06268e2ccc261b7d86259565192563fe1925029ba324f1d90e249d63ef23937e8522f2b390226d9e5f220a9a9b21f40ce01eb9c8591d43fbd41d42c60e1d291e511d0c61251cc1ea541c91f0b51c4478291c3bd1d81c1a73291b9b06e31ae5543519edd2a9194d07b418bc18ae180f157b179ba5681723715416ed244d159b56a615303b88141f8fdd140ddc3213ec0a3313b478a2128177ed10dfc44d0eccb7400de1f81f0dc479fe0d31a8270d2c2e290cda57470cd4669f0c11c00d0b8bbf6b0af1fed60a5133e10a4a180909d69a7109c8d28f08012779075d3abb0499b2c102b75e6a01dd076b01737d8800f26ece00339b29002f4827
  | 8, 1 => 0x4f85907a4f2308104e14e5134cfebf194bba97004a258bc549e5240849c137dd487c5601479295b9477294e64749554c4716cec646e757da44aae8624488eff6443331984307780a42de074341e4c45341a234a6417604ab409f8ab43ff1a89f3fd89f2f3f643da43f1911403eca17bc3eb72f933ce83b323c5cd0913bcc4b8e3b8c25f93a4a87f93a2919be3a1aa6c238d4e1af387f886f380b1a5e37fc88ca376a4f6936fa74a836aa157734bd92e333dbc03533ac494933833edf3263f9b831c32ec33092a0e2307f0a6530452eee2ff00c9c2f474c872f21b87a2eb1aa0b2ea7d59d2db401b12c9d909e2c8995d12c4612372aa950482900b4f728f2496d
  | 8, 2 => 0x86ac8c488646d6de84fccbd184135e9583490ab082fc963681477311813e6f72810644fc80d29a3980b185228077f7197f2d59fd7db0481d7c3a52057b9abeb87ad078527ac3e10876abcfae764401fc75a337077596bf2d74e1c74f742c1b0373e927a173be14ec73a4843a71e7969571e3fb21700149d46f1f7e7a6f014b916d7b8cdc6cd46e566cb455396c322cc86bf5ec266bee9c076afb3f026a866f276a75398c6a20792e69da4585679b211f6722ad00668b0c2264ede01564d6e24c644d1520608a602b6013f4555faaa4325f938c875c5597f65b8a9b545b7badac59bf3e1358bcfd23563a36375619d07f55e7a0d655da718053fb90b35062e442
  | 8, 3 => 0xaabb0592aa6baa8baa6b1466a99d0106a9536d8da906a98fa8fc3611a8aceb64a77db8c7a6304a8da5bb71b5a558841ea4c92733a3bd12ada3ac4ce7a12b7e51a0c6aa12a0bdc985a08ce91fa039bc459ee8568d9deb9d439d717a869ca6bdbc9c4dfd449c31e4e49bea8a5f9bce994c9b237b579972845b99661cd89914f27f98a6ec689839f57d97e410729790a9e097181da9967edfc895cb9afe9542aab194ffe11f94ea215094dbd1b49492ddb29452b81d9244de839242763790dec3a290c13cd390943691902d5b0c8faa1b9f8f6f46a38f0950aa8ed4acb68e6a85208d8425078cac4f718c27a7848c0b847c8b3625d889941c6688a3b6dc881c49d6
  | 8, 4 => 0xd6494dafd6363344d428db12d304bc80d2b37aa2d2598addd0c3bd27cff609b7ce904c00cdef810bcd52d7cdcaae28b9ca93785dc9d81675c9b1feafc90dcec6c87c4895c7abb727c6dc9e7ac66c1ee5c629c73fc5a6a101c5825014c5742e9cc52d073fc3d12e09c3753fb4c33bcbb0c3101f35c2d474bfc169a7a0c0edcc81c0d361dbbfd6d0e9bfb0bb14bd880469bd4946fdbb553d6fbab4727aba2b822dba11faf3b9c4a930b940c30cb8db3bf4b7794bf6b6e02c80b535655eb4659c05b3c7f7b0b399a266b35ff266b275c1e6b1f1f8aeb1838f47b141b29aaff87daeaf8e44b8af359018adf473f8adb8d1c0ad7136f2ad70b361ac719787aaea7c7e
  | 8, 5 => 0xfffdfc59ff0a3806fdf4a2a0fd1304b1fcf71076fbadfa39f8ec2452f8350b36f79c521ef779aaaaf75ba0adf36e4cfcf24622c7f198da04f071128bf029aa86ef7c4fd9eee8ad45eecba126ee9b0dd6ed652011ec9f0221ea5d0618e9e3dfc4e8f3ed30e8dba282e78c552be7311744e72b167be6527f1ce5f93c5de4d4507ee4386609e3412cc1e2182b15e183f5d5e042b81ddf0b1436ddce86eeddc41370dd44ebefdb4ac3addabcacbbd963f390d80e38fad7a6873cd749a837d676da41
  | 9, 0 => 0xf92dd199ee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab03b1c5fa0e187958f8b65ae7319db9a62a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000aaaaaaaa555555550f0f0f0f0f0f0f0fff00ff00ff00ff00f0f0f0f0c0c0c0c0cccccccccccccccc55555555ffffffff0000ffff0000ffff
  | 0, 1 => 0xcccccccc33333333aaaaaaaaaaaaaaaaf0f0f0f0e0e0e0e0aaaaaaaa00000000ffffffff000000009999999999999999aaaa8888000000003333333333333333
  | 0, 2 => 0xeeeeeeeecccccccc888888880000000055555555aaaaaaaa33333333cccccccc666666666666666600000000ffffffffaaaaaaaabbbbbbbbf0f0f0f0f0f0f0f0
  | 0, 3 => 0xaaaaaaaa33333333999999993333333355555555eeeeeeeef0f0f0f0f3f3f3f3babababa000000005555555555555555aaaaaaaa88888888aaaaaaaa11111111
  | 0, 4 => 0x2222222200000000ffffccccffffccccaaaaaaaaaaaa0000ffff4444ffff44445555555500000000ff00ff33ff00ff330000000055555555ccccccccffffffff
  | 0, 5 => 0xccccccccc0c0c0c0ffffffff333333333333333300000000eeeeeeeeeeeeeeeeffffffffcccccccccccccccc00000000bbbb0000bbbb0000bbbbbbbb33333333
  | 0, 6 => 0x55557777555577778888888888888888f0f0f0f0f0f0c0c0aaaaaaaaaaaa88880000000033333333aaaaaaaaffffffffffffffffffff0000fffff0f000000000
  | 0, 7 => 0xccccc0c0ccccc0c0aaaaaaaaeeeeeeeeaaaabbbbaaaabbbbffffffff050505050000ffff0000333355555555505050505555555544444444aaaaaaaa22222222
  | 0, 8 => 0xbbbbbbbbaaaaaaaaffff0000ffffcccc00000000ccccccccffffcccc00000000ffffffffeeeeeeee0f0f0f0f0f0f0c0caaaaaaaaafafafafaaaa8888aaaa8888
  | 0, 9 => 0x3333333322222222ddddddddcccccccc44444444444444440000bbbb0000bbbbffffffff44444444bbbbbbbbbbbbbbbb22222222222222220f0f0f0f0c0c0c0c
  | 0, 10 => 0x33333333ffffffffeeeeeeee00000000fefefefe000000005555555555554444fafafafa00000000ffffffff5555555500000000bbbbbbbb0000000011111111
  | 0, 11 => 0x5050505ffffffff555555555555505000000000ffffaaaabbbbbbbb00000000aaaaaaaaf0f0f0f0aaaaaaaafffffafa555555551111111100000000fafafafa
  | 0, 12 => 0x55555555ccccccccfffffafa00000000ddddddddddddddddffffffffccccc0c0ffffffff00000303cccc0000ccccccccffff000033330000aaaabbbbaaaaffff
  | 0, 13 => 0xff00ff11ff00ff115555555555550000ff00ff00ff00ff33aaaaaaaaffffeeeeffffffffffffcccc1111111111111111cccccccccccc00005555555577777777
  | 0, 14 => 0xfefefefe5555444455550000ffffffff88888888aaaaaaaaabababab55554444ffffcccccccc4444cccc4444ff00ff03ff00ff03fafafafafafafafa
  | 0, 15 => 0xffffffffc8c8c8c8f3f3f3f3000000005555444455554444ffffffff22222222aaaaaaaafefefefeffffffff03030303777777777777777788888888cccccccc
  | 1, 0 => 0xaaaaaaaaaaaaaaaaccccccccaaaa8888aaaa0000ffffffffaaaaaaaaaaaa8888ffffccccff22ff22ff00ff00111111113333333344444444ffffffff
  | 1, 1 => 0xfcfcfcfc00000000555555555f5f5f5f3232323232323232555555555454545400000000eeeeeeeeffff4444ffffccccaaaaaaaaaaaaffff55555555ffff0000
  | 1, 2 => 0xffffffff01010101cccccccc44444444fafafafac8c8c8c80f0f0f0f0e0e0e0e00000000fcfcfcfcaaaabbbb00003333aaaaa8a8aaaaa8a8aaaaababaaaaabab
  | 1, 3 => 0xffffaaaaaaaaaaaabbbb00000000fffff0f0ffffffff00000f0f00000000fffffcfc55555555ddddddddaaaaaaaa0f0f0f0fffffaaaa00000000
  | 1, 4 => 0xffffc4c4ffffc4c4555555555555ffffffff5555ffff55550000333300003333ffff333300000000aaaaaaaaa0a0a0a000000000fffffafaaaaaaaaaaaaaa0a0
  | 1, 5 => 0xfffff0f0ccccc0c0f0f0f0f0f1f1f1f15555545455555454aaaaaaaaa8a8a8a855555555f0f0f0f0ffff0000ffffffff00000000ffffccccffffffff00000505
  | 1, 6 => 0xf0f0f0f0f0f0f3f3fffffcfcccccccccfffffcfc00000000ffffc0c0ffffccccffffaaaaffffaaaaaaaaaaaaaaaaafafaaaaaaaaffff0000ffffaaaaffff0000
  | 1, 7 => 0xfcfcfcfcfcfcfcfcfffffcfcf0f0f0f007070707070707070101010101010101ffff3333ffff0000fffffffff0f0f0f0bbbb000033330000aaaaaaaa0000ffff
  | 1, 8 => 0xffff3333ffff3333fffffffffcfcfcfcfafaf8f8fafaf8f8ffffccccffff0000fffff0f0fffff0f0f2f2f2f2f2f2f2f2cccc8888cccc8888ffffccccffffc0c0
  | 1, 9 => 0xfefefefef0f0f0f000000f0f00000f0ff3f3f3f3f0f0f0f03333333333330000ffff0000ffff3333f3f3f3f3f3f3f3f30303030303030303fffffcfcfffffcfc
  | 1, 10 => 0xc8c8c8c8c8c8c8c8f4f4f4f4f4f4f4f433333030333330300505050505050505ffffeeeeffffeeeefefefefefefefefefffffffffafafafafffffffffffff0f0
  | 1, 11 => 0xffff0000ffff0f0ff5f5f5f5f0f0f0f0ffff8888ffff8888c8c8c8c8c0c0c0c03333333330303030f8f8f8f8f8f8f8f8ababababababababfafafafaf0f0f0f0
  | 1, 12 => 0xa8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2c4c4c4c4c4c4c4c4ffffffffffffaaaafcfcfcfcf8f8f8f844444444ccccccccffffffffffff8888fffffafafffffafa
  | 1, 13 => 0xf0f0f0f0ffffffff0000000005050505ffffffffcccc8888ffff5555ffff0000cccccccceeeeeeeeffff0505ffff0505050505050f0f0f0fffffccccffff8888
  | 1, 14 => 0xf5f5f5f5f5f5f5f5ccccccccccccffff0000000000003333cccccccc88888888fefefefefcfcfcfcfcfcfcfcf0f0f0f0ffffeeeeffffcccc000000000f0f0f0f
  | 1, 15 => 0xffffc8c8ffffc8c8f8f8f8f8f0f0f0f0fffffefefffffefe0000000000005555f0f0f0f0fcfcfcfc00005555000055555555505055555050eeeeeeeeecececec
  | 2, 0 => 0xeeeeeeeeeeeeccccfefefefecccccccc0000000003030303f0f0f0f0fafafafacccccccccfcfcfcfeeeeeeeee0e0e0e0f1f1f1f1f1f1f1f1aaaaa0a0aaaaa0a0
  | 2, 1 => 0xcccccfcfcccccfcfffffccccf0f0c0c0eeeeeeeeeeeeaaaafafafafafafa00005454545454545454f0f0f0f0f0f0ffffffffeeeeffff0000eeeee0e0eeeee0e0
  | 2, 2 => 0x111100001111ffffffff11111111fcfcf8f8fcfcf8f8fefefefefafafafafafafafaf8f8f8f8fafafafafafaf0f0fffffcfcffff0000fffff8f8fffff8f8
  | 2, 3 => 0xf0fffffeeeeccccccccfffffffffffffafafcfcfcfcfcfcf0f0eeeeeeeeaaaaaaaaffffeeeeffffaaaac0c0c0c0cccccccc3333222233332222
  | 2, 4 => 0x30303030f0f0f0fffff0000ffffaaaaffff1111ffff1111aaaa2222aaaa2222ffff2222ffff2222fffffafaf0f0f0f0eeeeeaeaeeeeeaeacdcdcdcdcdcdcdcd
  | 2, 5 => 0x50500000505fffffcfcfffff0f0ffff0303ffff0303fffffafaffff0000f0f0f3f3f0f0f3f3ffffffff00003333fffffffff8f8f8f8000033330000ffff
  | 2, 6 => 0xfafac8c8fafac8c8eeeeececeeeeececfffffffffffffcfcfffffffffefefefeaaaaafafaaaaafaf0000030300000303eeeeeeeeeaeaeaeafffffafafffff0f0
  | 2, 7 => 0xfcfcfcfcfcfc0000ffffffffffffeeeeeeeeeeeeeeee0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x200c040c00281c08020a8154080d0103000a07020402a085038101e0e02a81c080307051416070204c0aa07020401412503810200f08a810200f0700140e040680818a0b038101405503810060204a81c08030082140e04010180aa040180802005
  | 5, 0, 1 => 0x2040040600281c08100107540e040e03c1ca0702040360850200c180800281c08030100540e040803c34a0702034040150581c081005281c08100786540e040800830a0702038280550381006170b2810200e0a00140e040183010a070203418085
  | 5, 0, 2 => 0x1c08101007d416040802800a0b03810201e503810060f07281c08100783140e040801810a07020401e0e5
  | 6, 0, 0 => 0x1581c0810178318560702008020561701c0810060b58160702040580a61581c082a0601581604080a4180860204004190004980e04068081c0c60581c08101409d84c070200c040c6038102025040498162402040042360581c08100882180e22080081c12603810200c0408580e04018081c126
  | 6, 0, 1 => 0x1e01020020700180e04018081812605810200e040ed80e0408008741260381020021c84981607020e0100561701c08101003981607020406e086038102002008cd80e04018081c0c6038100602060d981607020d4043460001c08100105540e04080a8183360204064080004986230020401c086
  | 6, 0, 2 => 0x581c0803010058162402040340861e01c0810070218860702040040c60581c080207109816040183810006038102002060e58160702040044160581c441001101816040808c1000603810062a070cd816070200c0440613010203f0704980e04080087c1260581c4410010f580e040806410126
  | 6, 0, 3 => 0x3810040c0288585607020d4540e60581c080d160d980e0408030104f61581c080d0103181607020409c4d603810200f1503981604080081c4c6058100429070158960702040040c603810400e0291581604081289200603810040e2404980e040811c1808623010202007115888070200c040e6
  | 6, 0, 4 => 0x2181c080301031816070204004546020086405000498160702070041960214c200e0400180e04080e0101262901c080301039816070200c583660381020020714580e040800818506038101808168158860702034040c62581c08100108d80e04010940a1260581c08020881581626020407e406
  | 6, 0, 5 => 0x38102020060cd8960408008340060581c081c0106980e0401958040e60581c08102c82180e04010640a1260001c080d0103140e0408008185862581c0810010e580e040e03810126038100602060218560408038ae0060581c08021b81580e0406958040e61801c08100602180855080081c006
  | 6, 0, 6 => 0x581c08100117980e0408008645d60589008020d01580e0408170340860381020022d84980e0429840940860581c08101604d800070200c040c50581004230280185607020401c1460381020022d04980e042a8401c0862301020020d04980e04190200a126038100602150658a4070204004396
  | 6, 0, 7 => 0x3201c0810010318c60702040040e61301020620704980e0408008221260001c081007051416610204034086058102002190018160702040046060581c08170b0158560702008184860581c0823040158081001038be00603810204e0100580e04080083e0c602040042907049896070204034086
  | 6, 0, 8 => 0x15810540e028018560702040041f60581c080301095816070200c0468602040040e1d84980e0408008220c60381020020619d808100103000126058103408028018cc07020401c086059180802070158160702040640860581c08100783981607021949a0560581c084a2481580e0408038105f6
  | 6, 0, 9 => 0x1581c080e2b8158480408008341260200c040e0004980e04080a8223360581c080d01065808100108c0012603810200c040498602602040040c602040540e000cd81607020d41c0863581c08030103181604080d8d40061581c08103483180e0408004102d603810200f070cd85c04080385a006
  | 6, 0, 10 => 0x581c081c0103980810010f80012602040045c070018160702040ca4a60581c4410010698080301038180060581c08100082180e0401838101261581c08100119d80e040808c101260581c0810370218960702008340560581cda10010398160702034041a603810200e2b8cd80e0408008d8126
  | 6, 0, 11 => 0x581ce2100103981607020086405621810200206001808100d020001260381020021c0cd80e0438040045c6058900810329358160408008820062301020020704980e040183818086059180810010c98160737840040e61581020020600180e04080304608603810204a2484989604080081c006
  | 6, 0, 12 => 0x230102002060498860702040180860381020022c84981626020407e1a60581c08020c9218160702040047663a81c0810060218160702070040c60581c081020821816070205c6c0561581c0810060218160702040047460581c0810011cd80e04080f810126058900802070158162602040e41a6
  | 6, 0, 13 => 0x1701c080e1681581607020b0f205605810520e0401580e040e0081833602040040e0016180e04080b0f01261581c08100b8598160702008344860381006021503181607020087a05603810205c0602180e04010300a126038102002071dd8160702040040a60381006170103180e0429840044d6
  | 6, 0, 14 => 0x3f81c08100103180e043f040180860598408100602180e0408038105860581c08103e8218f80702040180860381020023d849816070200802056038100423028498160702008dc0562589008100106980e04150380a3363d01c08100103181607020d8d405605810200e04131856040180818006
  | 6, 0, 15 => 0x3810045c0701581607410401c0860581c08100b20588c04080087c1260200834050004984804080081c1262581c08103293580004018081800505810180802801856070200c5419603810040c1181580e0408039000860381020022e1a980e0408038105162901c081011821856070200c18086
  | 6, 1, 0 => 0x2181c08020601580e04080090c1260581c08104282180e040d0200a1263a81c080206015908040803010006038102002060cd80e041a8081c1261581c081c1503980e0408009061260001c08030602140e04068b0040c61581c08020601589607020081c05603810043e02849856070200c541a6
  | 6, 1, 1 => 0x381020021922d81604080c81000605a280810010058160702034040c60581c08100122580e04080d8d41260581d0410060218081014838101260581c08100122181661020081c0561881c08030103180e04080a0182d60204004320021d80e04080087a12603810062c010318160702040d0086
  | 6, 1, 2 => 0x223c20020600181607020411c086020401808000498160702040948d62901c08021181581607020d4044060581c08023e8158160702040048c60581c08100c8218160711040040c603810201104049816070200c040c60381020320421d80e0401808641260581c0810010e580e0408008dc126
  | 6, 1, 3 => 0x381006020700580e0447840180860589808101f83180e0408008189360581006020c8018160702040049260581c08104882181607020401c0a60581c0810050d981607020081c4860581c08100124180e04080081e0e62201c083501039816070200c042360581c0803010d180e040180818336
  | 6, 1, 4 => 0x1581c081001005816040e0081c0061581c08104b06985607020d4040c60001c0810010194160702008d0056308102002070498160702008184860581c08030c82181607020090a05642010040c0280180e044a840040c60581006020d001816070200c043960581c080207251816040800410006
  | 6, 1, 5 => 0x3810043202a1d80e0408008645860581c081c07021808102e038100060581c08104d02181604010c80a0064201c080c040158160702040049962181c08100100580e0401808180160581c08030d0218560702034540e60581c081c0104581607020406c8164c01c08030103992e0702040040e6
  | 6, 1, 6 => 0x581c08100107d8160702040045a615810202a0c8018164602040041a60581c08320401580e0408138040c603810e0102e0218162402040047d60581c08020c81588c040803810126038102002062759380702040040c60381020023e8498560408030100060381020020726d816070204012086
  | 6, 1, 7 => 0x3810a6100d0218160408288100060381018080284980810010305a0060381020020f8cd856070200c0401603810200207285856070200c540c615810202a0d0018160702041400861581c0810150e58160702040045b61801020020727d8085308008340060581c081001279808020601400126
  | 6, 1, 8 => 0x581c08105302181607020d40425605a940810011f58081010008180060581c08021c015800070200c040150581c08010401580810010c80012605810203f0729185607020a81c4860581c0840040158000b03810200a55181c0810060218160702040041160581c08100119d81604010040a006
  | 6, 1, 9 => 0x58900810010698780702040040e60381020200602181604080084600602040040c000cd90807020400208623010040e0284981604160d80a0060204004320600180e04080c8101265401c08100103985604010300a0060581c08020481581604068081c00605a9c08100106981604080081c3b6
  | 6, 1, 10 => 0x381020201f11585607020a8320560581c0803070218160702040460860581c08101a02180e0408030103360581c0810012ad80e04080c8180861581c080c0401580e04018081c8760581c08350106595404080081ca960581c08030104581607020341c0860581c0810011b180e042e03810056
  | 6, 1, 11 => 0x381006020c84980e0408100101260581020021f001816070204004ad60581c0810448218160408064100061e01c08100103181661020381005603810202a0c8cd80e040800802676058100602060018081001004001260581c0810560218160408008740060581c083501069816040800872006
  | 6, 1, 12 => 0x381006020c8318160401038900061581c08100783980853080086c0060381006020d049816070200c180860381020010404980e04010305a05603810202a0d0cd8160702040740860581c08101c82195e0702040040c60581c08ae0103985c0702040342d61581c082a0d01581604080a434086
  | 6, 1, 13 => 0x381006020605980e0410008180564201c0802008158000b03810201350581c080e0412180e04010c80a1260381006020606980e04298406c08605918081001031816070204004596020405836000498560702040541162301020021904980e040e0081c1260581c080253015960070200c040c6
  | 6, 1, 14 => 0x30810200e04049816070204004b260581c4402070158160702040047b60581c08021181581607020086805603810040c028cd81604080e0100060381004320601580007020401e0e52581c0810010698560408008020060381020011182180e04080096212615810202a0600180e0429840044a6
  | 6, 1, 15 => 0x581c08021c81580e0408288101260581020020d1318080e04014001265a81c08100702180e04011000a1265a0102002070498160702009120560581004190280185604018a81c0061581c0810008218160702040f26a60204004a20004980e040e0a81c3360581c082504015966070200c040c6
  | 6, 2, 0 => 0x581c08100121981607022dc040e62901c0803010698160702040048360381020020d1458168a02040040c64201c080d0103181607020087c0560381020020d1618081010038004560581c0810051a996c0702040040c60581c081904015856070200c1c57603810040102849856070204004096
  | 6, 2, 1 => 0x581c083501031816070200c043260581020b90602180e0401004460560381058360284980e04080a81c3360204018081680181607020406c6a60581c0810012e180e04068081c12605810200208801808100103000216058900810010318160702040043d64201c0803010318560702070040c6
  | 7, 0, 0 => 0x1582c0e04080b06ce07021c0a61007021c16c003810200207381c08bf08008641275d02c08100106800e0b5f01c081001039c160702008940e02b82c0e040800880a4705810202c010d800e0b038102002072f5d0804080081c0009382c0e04080081cbc705aec0e04080081ceba0581c0810010e9c000b03810200200b0000e04018081c126
  | 7, 0, 1 => 0x1881c08100109424e0b61ac0081001039c1607020409c0211bb216a0702040040e705b1c0e040803010ec60581c081007021c16070231420022039ac0e04080081c127218ac0e040800818e0b6201c080207015c16c31301020020d382c0e0461040040e70581c0802608380ae0702154e01001039c16a303810200e0438aca40702040040e7
  | 7, 0, 2 => 0x581c08ca0103992e2b03810205601039c160408080040e0038b8160702040180870001020020d00024c07020081c1a02849d740b03810201a04382c0e04080b01c0874201c08100702024e0005810200c04001800070200c040e06302c0e040b8081c0571581c08100103010e000381020020608d8160702038180802b90c16070204058367
  | 7, 0, 3 => 0xac0e040800818c0b5501c081007021c860702040ac0207382c0e045f84004ac70581c08cd080081ce002581c0810010398d60b038106a020738000e04080087c1265d0ac0e04080a81ce8403810e01001031c000702040045c07302c0e040803810cc705b2c0e04080081ce2b03810200215065c1604080b0040c00382c0e045f84004237
  | 7, 0, 4 => 0x1c08100d02024c0b02040040e000cdc00750381020020630ac0e0408008541a702040040e1b00024e2b0581c081001289c000b03810200220b02c0810010c81c0074201c08100703010e31618c0081001039c16c358010200206382c0e040800834ce70581c0810011a44ae2b05810040e02801c16260381020020cb82c0e0408030102d7
  | 7, 0, 5 => 0x6882c0e040800818e070204058020d049c1607021c020021938c4160702040180870581c08100104466eb303810040e02849da00b03810200e04382c0e0401038d405703810e01001038bee0b03810202c06021c1604080086400093800860702040040c61301c08100702024e0b038102e0206015c160702040400e04382c0e0467840040e7
  | 7, 0, 6 => 0x381194100702024e0b03810200217831c160702040640e0439980e0438040040e71582c0e04070200ae310381020020d049c16070204004a204382c0e04328081c0570581c0802150300ae0b03810200e0409dc16045f840041a00382da607020401c0870581c08d2080086ce0b020081c0802801c0e043804004360939ac16070204004407
  | 7, 0, 7 => 0x2040040e0600024e0b03811941001069c16070204004d907382c4c0702040049174201c08d80800818e0b6381c080207015c160702040640809382c0e04010380a9f70581c08d20835c1ce6b2201c081001039c1607020401c0819b82c0e046b040040e705b0c0e040803010e0b03810200e04355c16070204004366a381c0810070d810127
  | 7, 0, 8 => 0x1c081001038b0c000581c0810011f580e0408008647809382d9007020401c0870581c08d20800818e07021c0200206049d74070204004a20938b81607020081c0570381020026083824e3c0581c081001039c0e04080081cc909382c0e046d040041a70581c08bf0806810e0702040044a07049d860702040041a093a100e040805c040c7
  | 7, 0, 9 => 0x381020170103824e0702360200207049c160702040040c6a381c0810070301012705abc0e04080081ce0b61b74081001039c16070204004dc063800a4070204004236058980e040810010e2b038117e1015039c002b03810060206302c0e0408008184d70581c081007021b6e0b03810200234869c160702040180813bb100e04080081c127
  | 7, 0, 10 => 0x581c08700800802e0b6f81c081001039c16070200c040e0cb82c0e0408038800870581c082c010d80ae8403810040e02849cd62b0381020020638001604010300a00605810e0100702000e0b03810e01001101c16070204004d70638ac160702040042571582c0e0408008d0e0b03810040e16815c16070237820020d381020020700024457
  | 7, 0, 11 => 0x581c0810010688ae0b02040940e04001c0e040805c040c09382c480702040041a705aa80e04010380ae0702360200206049c162603810200204b82c0e04080380208703810200e040488ae2b02040040e00049da030038102002073b84160702040040e70581c08100109410e0b03810200211935c16e00381020020638c41604080081cce7
  | 7, 0, 12 => 0x1301c08020701424e0b038102002072a5c160429840040e0038001607020400485602040040e0400024e0b03810400207015c0e042a84058020738000e04010680a1260021008100103000cb303810200219049d863003810200206380000070200c040c54201c0802070300ae0702040040e35049c000b03810180802b02c0e04018081c1a7
  | 7, 0, 13 => 0x581c08100139434e310581c080206015dc80b03810200212b90c160702040041971581c088f080081ce2b05810202a07001c5604080081c0c0038ac0e0408038101276881c0853080081ce0b03810e01025021c16070238c200207382c4caa02040040e70002c0e0408008d0c0b03810200200b89c1607020b0040c02bad40e045f840040e7
  | 7, 0, 14 => 0x1581c08700800818e07020081c3602849c160702040041a1cb82c0e0408039ce0870581c08100b80802e0b03810043207015c160702360200200b82c0e0408030020876381c08100103824e0b03810200e04235c1607020401ce604382c0e04080083208705b4c0e04010380ae0b02040041a26801c169803810200e0438c58604080081c127
  | 7, 0, 15 => 0x5acc0e040800846e0b7601c081001069c160702008640509390c160702040041a70581c0810010a018e0b02040540e04001c160702041d60207382c0e04298401c0870581c0870080b06ce0b03810040e028cdc000b0204004320030010807020401808605ba80e04080081ce0b0381020020d0e9c160702040040e74b82dd00702040040e7
  | 7, 1, 0 => 0x18a100e040800818e000581c081001065816c313010200206382c0e04080689a087059180e04080081ce0b1301c081017839c000702040043243b011de1001038001274201c08101600818e2e03810200207049c160702040040e7738ac0e0408038180877682c0e04080081ce0b5981c080301039d740b02040040c00382c081001038ae007
  | 7, 1, 1 => 0x3811de100702024e0b03810202c010c9c0e042984004d707382c0e040800818e9703810040e0601424eba0581c081006021c162603810044002b82c0e04081941c6a74230c0e040800818ec603810200207049c0e0429840040e6a382de20702040040e70002c0e04080c810c4b0581c081001069c1607023bc040e78381c08d229840040e7
  | 7, 1, 2 => 0x58980e040835c1ce0b03810040e20015c160702040041a523918081001038244577001c0853080081ce0b5b01c081001039c5607020402e020638ac0e046c040040c71882c0e040800864ee40581c081001069d740702040041a09381c0810160086c1270002c0e04080091cc0b03811e41001069c00040800818000930ac16070200c04197
  | 7, 1, 3 => 0x581c0802070040ae00038111e10010318d60b03810200212b81c080207014244570001c08100602024c2b03810200215031c1607020401ca204382de20702040040c705b0c0e040800864e07021c0200207161c560b0381006020d382c0810013d01c0070581c0810010319ce000581c08100124581607023cc2002073a10160702034040e7
  | 7, 1, 4 => 0x6801c08100103824e0b022fc200206001d66070214c200207382c081001038002170581c08100103902e310581c083501039c0e04080b0040c09382c0e04080081cf574202c0e04018081ce2603810200219049c560b038103802073800160408008020061702c08100702000e0b5981c08100d021c1607020400441783999860702040040e7
  | 7, 1, 5 => 0x581c081007021f4e0b03810202c1b1a9c5607020081c0509382c0e040800834f970581c08107c00944e0b03811ee1001135c16c702040040e52382c0e04080681049705810200e040b400ed303810200207049c000b0381006020cb0ad660702040540e70002c0e040810010c0702040043f07049c620702040040c09382c0e04083d8040e7
  | 7, 1, 6 => 0x3582c0e040800832e000581c0810010e181607020401c0810b82c0e0401030020570581c084a070200ae0b02040580e04001c0e04080081c1219b82d7607020401c0876181c08100103024e0b03811941001031c000b03810200104302d3007020081c0570581c08101600880e2b03810060215039c1607023cc200206382c0e046f040040e7
  | 7, 1, 7 => 0x3810040e0401424e0b038102002073f1c620b03810200237381c08fb080081c127058980e22080081ce0b03811841007021c008403810040c02b02c0e046d040040c74202c08100106800ed105810200207001c162603810060207382c0e04080b0040170581c08bf0803010e000581c0803010698162603810200211b82c4c070204004347
  | 7, 1, 8 => 0x6401c08100103824e001581020020600185c0b03810200e16b82dfa0702040040e70002c0e040800812c0b02040042f07001c000b0381038020730ac1607020a81c0571581c0802070300ae0b038102002513c1c160702040046906382c0e04081e4340871882c0e040800802e07022fc20020d049c1604010a81c0500382c0e040800818817
  | 7, 1, 9 => 0x38102020010388ae2603810200220049c16c303810200200b82c0e04018081c36705bfc0e04080081ce0b1201c081001039c160702040540e19b81c081001038183370011808100103824c0005810202c1b0018560b03810202f0739ac160702040041a70581c08fe080081ce0b03810041a26815c1607021c0200212b82c0e04160386c057
  | 7, 1, 10 => 0x581c0901080081ce0b038119a1007021c160469040040e003810e010010380012705b4c0e040800880e0003810205c0702181607020401c0843b82c0e0401038ae0570581c082a070200ae0b7001c081001401c16070200c040e093800160702008640564202c0e040806810ed10581c081007021c160702040040e45b82c0e04080384a087
  | 7, 1, 11 => 0x581c08100103874e0b038102002070e5c1607021c020020cb82c0e047f040040c7038102002190488ae2b03810202c01031c160702378200211b80016070204004a0605b0c08100103948e0b6201c081001215c1604080081cd400382c0810010389a0070581c0810012241cec61581c081001031c160702040580273b80056070204018086
  | 7, 1, 12 => 0x2181c08101600818e0b03811a41007021c0e04380401c0809382c0e040803832087058980e040806810e310581c0810160d9c0e0408008180816b82dd80702040040e72182c0e04080081ce0b03810e01001135c16070204204020738c4560702040040c70581c08030103818e0b03810200206115c002b03810202a0cb02c08100135c1c007
  | 7, 1, 13 => 0x1581c0810010c824e001581c08101506981607020401c086a38ad860702040040c71301c0853080081ce0b5981c08020d015c160702040043e07382d900702040044070001c08530800834c0005810200251001816b003810200e043ae9080702040040c70581c08102383810e0003810040c02849816040800834000938001661020401c086
  | 7, 1, 14 => 0x2c080e0401400c0b0381004f407015c000702040040c16b000160702008800560581c0870080082ce0702410200207049c1607020406c1a04382c0e0465040340870581c0810818081ce2b0581c081001031c16c7038101c0802b81c081001038249372582c0e04080081ce0b0381020021f049c562603810202a07382d86070204058367
  | 7, 1, 15 => 0x581c08100112834e0702040043204049c1607020420e0212b800160702008020561702c0e04070200ae0b7001c081007021c560b038101a0207382c0e0483040040e70581c08100103a0aec60581c081001289c860b038102002063800160702041440865d02c0e040800864e0b03810040e02be9c160702040340809381c08102503810127
  | 7, 2, 0 => 0x5b100e040800834e430581c080d01039c17090381020020738ac0e0408008183370002c0e04080094cc0b03810202c01289c160702042100207382c0e040800834c970581c08020701442e0b5801c081006021c0e042aafc2002073810200215038001270581c08100b80832e0b6981c0810160d9c1604160081c0500382c0e0408038104f7
  | 7, 2, 1 => 0x581c08100b80834e0b02040041a11801c560b0381020025638f00e04080081cd470581c08d80800834e6b05b0c081001039c160702040181a04382c0e0408008350b7058900810010689ae0b03810200207141c160702038102d02b82c0e0485040040e70381020020d13424e310581c081001289c560b03810200211b8ac16070204004347
  | 7, 2, 2 => 0x581c0810878081ce004201c08100100581607023c8200206382e1c0702040040e703810202a0702024e0b03810210d01039c560b02040041900382c6007020401c0870581c082c070200ae0b03810200212a7dc860b0381006020738000e04080086412605bb00e040800846e0b03812181001039c16070231420020738c416c30204004257
  | 7, 2, 3 => 0x581c0912080084ae840581c08020d015c16070200c040e04382c0e040805c041677202c0e040800818e310581c080e04015c1607020081c2502bad44c0702040040e70381020023103824e0b03811b01001059c171103810200207382e200702040040e75d01c08100103024e0b03810200211821c16070204018160438000e0408080040c6
  | 7, 2, 4 => 0x1582c08100106800e0b03810200e1c021c1607020403423043b4016070204004a270581c0914080081ce0b038102020070cdc16070244c20020cb8ac160702040043970581c081001039f2e0b03810200206291c1607020081c0543b82c0e04080081c587038102002070493ae2b03810200207005d0807022fc200206382c0e040800834f07
  | 7, 2, 5 => 0x2c0e22080081cc0b03810e010011e5c16b303810200c04382c0e0408194044d70002c0e040800846c000581c0810010d18000702040040c19b2e8160408038100071582c0e040806410f160581c081001039c16070245420020738001607020b06c0565d02c0e040800880e00038102002190318560b03810060206380056070200818056
  | 7, 2, 6 => 0x2c08100106400c2b03810200206005c560b03810201a04382c0e04080b0042570581c0802070640ae0b1301c08020d015c16040800834080038ad300702040040e705b740e040803810e000581c0810012b19660702040041a09382c0e045f8400432705b0c4c040803810eba0581c081001005c000b03810202504302c0e0408008346a7
  | 7, 2, 7 => 0x5b1c0e040800834e2b0581c080207121c00040803810000930ac0810010a81c0070581c0810010693ee2b03810a61001039c000702040044009302c0e04080081d1771882d86040800834e0b6401c08101f839c000b03810200244b02c0e04010389a0570581c08100602092ec703810200e04049c16b003810040e02b82c0e22080081ca47
  | 7, 2, 8 => 0x1702c0e040800834e431581c081015039da284038102002063b18160702040041970002c0e040806410c0b03810041a02849d080b02040040c003810202c01038001270002c0e040180818c000381020020084985c07020401c08093800160702040043a60581c08021b0680ae000581c0810010e580e04080081cfa09382c0e04080a018087
  | 7, 2, 9 => 0x2902c0e040806810e6b0581c081001031c000b13010203f07302d86c402040040e70581c08101600832e0b5801c080206015c0e043814c20020d381c0810070205a12703810200207048bae000581c0810010f981607020401c0867381c0853080081c0873202c0e04080081ce0702348aa1001039c1607020081c1602b81c08bf0800818127
  | 7, 2, 10 => 0x5811b4100103800e4b0381020020d135c160702008181a02b82c08bf08038100074202c0e040803010e0b038117e1001101c0e04080b01c08093b18160702040041a75d02c0e040800882e310581c081001065c160465040040e003ae8160702040583670581c08100702230ed00581c081001095d742b038102002063b180e0447840040e7
  | 7, 2, 11 => 0x1581c08f2080a81ce07020401c0c040b5c0e040800a320e09381c0802150380a1270581c08bf0800802e0b1301c0810010ddc16c30381020020cb81c090629840040e705a940e040806810e000581c080207121816070204058020d3b440e04080081c1271881c08100702024e0003810a610010d980810100081c0009382c0e0408008220e7
  | 7, 2, 12 => 0x581c08020d08c0ae0702040400e04049c160702368200e04382c602602040040e70001c08100100446c0408008640e00049c1607020081c4902b82e340702040040e70001c0810160d824c6b0581c080301039d8607020401c08093aa80e0408038101271582c0e04081a41ce0702040042f07049cd60b0381020021a382c0e04010302c057
  | 7, 2, 13 => 0xac0e04080a818cb003810200207049c000b03810042502b02c0e0408008647870581c08107c0081ce0b0381020020c8cdc0e0469040040e09382d660702008180570581c091c080081ce260381020020d049c0e0438040043209382c081001030001271582c0e04010640ae0b1301c081006021c16070204004720d382c08108d8081c007
  | 7, 2, 14 => 0x581c08d8080086ce07020401c08090cdc160702040040e85b82c0e04080306c0870581c08ca0803010e0702040040e6a049c1607020081c7902b82da60702040041a70581c0810010fc34e001581c08100100580e04080c81c0809382dba07020081c0576802c0e040800834e0b6181c081001245c0e04080081c4d09381c081001038f0127
  | 7, 2, 15 => 0x581c08100106866e0b038117e10160d9c160702040180809382d8604080081c9f78e82c0e04080081ce2b038117e1001031c000b03810203804302d5404080081c9f70581c08f70806810e070204004d707049c1604080081c0022b82c0e040846c1c0870581c08100b8081ce0b02040040e11801c1607020402e021b38ac16070200834057
  | 7, 3, 0 => 0x581c08100708c10e000581c08020c8159600702040040c093b80cc0702040040e705b100e040800818e001581c0803150398160702008340802bb800e04080081c1270581c08100103192e0b03810200206389c1607021c0200211b8000e0408009441260581c08100112818e0b12010200207069c0004010380a000930016a0702040040e6
  | 7, 3, 1 => 0x581c0913080081ce0702040042a070cdc16b303810200219382c0e04080081c6a7059100e040803810e0b0381020021b1a9c860b02040040e0039ac560702040540e72902c0e04010680ae2b0381020020721dc560b03810200208b8000e04070200a1263a82c08100103800e2b03810042a07015c1607020420e0207382d900702040041a7
  | 7, 3, 2 => 0x581c08100103a3ee0b5281c08020d015c000702040400e22b0c40e04010380a1275d02c0e04080084ae0b021c020020d001c16070204004960d38ac1607020401c0870581c08102503892e0b038102002063c1cccb303810200207382d900702040049174202c0e04010300ae0b8f01c081001039c0e04160081c0509382c4c04080081cce7
  | 7, 3, 3 => 0x581c081001030d4e2b0381020020c849c16265281020020d382c08f2080081c0071882c0e040800940e0b03812241001039d8c0b03810202f07381c081001068244570581c0810900081ceaa03810040e02849c160702040041a37382c8c04080081c1272182c0e040803810e0b020401c1a04001cea0b03810200e0438ac16040800818007
  | 7, 3, 4 => 0x581c081c0103866ec313010200207049c4caa02040040e0938000e04080084a126058980e04010300ae000581c081001045816070200c042a07382c081001030100070001c08100103042c0702040040e092a5c160477840040e00382c0e04081701c0870381040020701424eb303810200206049c1607021c0201a043ae808100103800127
  | 7, 3, 5 => 0x3d02c0e04080081ce2b0381020020d049c5607021c0202a0738c416c302040040c70581020560103800e2b05810060207001c160702348200273b8000e0408030102d62902c0e040803810e6b0581c081034839d740b0381020020cbb740e04080081c1270581c0802348380ae0b6181c081001281c0e043814c20021b38ac16070204018087
  | 7, 3, 6 => 0x581c08ef0803810e2b5801c081001031c160702348202c1b382c0e0408128340870581c0802060d80aee40581c081007021c0004080086400093000623002040040e605c880e04080081ceba03810200e04049c560702040041906382c0e0408484040e70381004320701424e0b03811e41007021c16c703810200206382c0e0408008189f7
  | 7, 3, 7 => 0x581020021506800e2e0581c081001031c0e040800834080939180e04080081c1273f82c0e04080081ce841301c081001031c1607021f8200e04382c0e04010300a1275d02c0e04080091ce7c0581c081007021c16a503810200e043800160702040043761701c08100103866e0b03812360207015da00b03810200250381c0810758081c127
  | 7, 3, 8 => 0x15b100e04080a81ce0b03810200217a89c000702040640809302c0e047b8081cd470381020020733824e0b038117e1001095c160702040040e66382c0e04080b1ae0e71581c08100103034e000381020020c84981604080381049003b4416070204004a272581c08100103834e0b03810205607021c560b03810060e04382c0e040e040040e7
  | 7, 3, 9 => 0x2c48040800834c0b03810202c01031c003c03810200207302c0e04080a834087058980e040800864e0b61898081001101c0e04080b004320938001604018081c0060002c08100108c00c0b9181c081007021c0e0408038ae08093b18160702040040c70581c0802070148ae2b03810200206059c1607020081c2302b8c416070204004a67
  | 7, 3, 10 => 0x581c081001039aae000581c0803070218000b0381020170b301c08ca080081c1270581c08102700834e000581c0810118219860702040043209382c0e047b8401c0870581c08bf0800832e2b5981c081001031c160702034580207382c0e040803a480870581c0810012253ee3103810200219049c164403810040e02b8117e100103800127
  | 7, 3, 11 => 0x1301c08100103024e0b03811f61001039c160702040ca1a04382e4a0702040040e70581c0803160081ce0702368200207049c160702040580211bb1816070204004ac7038117e100702024e0b1301c083501039c860b03810040e02b82c0802070680a0073a82c0e04010380ae0b03810201a041a9d080b020401c0800382c0e04080081c337
  | 7, 3, 12 => 0x5b1c0e040806810e000581c081032935816d303810200206382c0e04080087e0c70002c0e040812892cd00581c081001031c620b03810202504382c0e040803a000870381020023483824e0b1301c0810010f5cd60b03810200e0438c416070200c040e79301c08100103824e0b0381020020d1f5c620b03810200211b8c416070204004347
  | 7, 3, 13 => 0x1702c0e040806810f2a0581c081001039c160702040043d07382c0e0408008183370581c08bf0800922e310581c081001225c000b0204034080034a4160702040040e70581c08100103a50e520581c080207015c160702038340802b82c0e04080081d27705b0c0e040800846e2b0581c080206015c000b23010200207302c0e04080081cdb7
  | 7, 3, 14 => 0x5cb00e04080081ce0b03810040e02a91c16a503810040e02b810200207000248770581c0810070d8d4e2b2901c081001069c160702008180802b8005604080a81c00605810e010010d800e0b03812561001039c003003810200206302c081016008340077202c0e04010380ae0b1301c081001005c0e045fa3c20020638000853080081c006
  | 7, 3, 15 => 0x381020020704916e0003810a61007021816070200c040e19b82c4ca502040040e7058111e100103800e0b9681c081001039c1604080381000093ae816070204004a070581c081001038dce0b03810200219115c160702158040e02b8ad080702040040c705b200e040800818e0b03810201a040b5c1604080386c0800382c08ca0803810007
  | 7, 4, 0 => 0x5d02c08100128800e070214c202c01039da20b0381020020d38c4160702040340870581020020732400e07020401c080921dc172e0381020020738005607020401c576630ac0e04080a81ce434201c081001031c160408008940e00382c0e04380406c0870001c0855080081cc0b03810202c0d021c000702008640509302d66070203810057
  | 7, 4, 1 => 0x581c0904080081ce0b6181c08100d021c160408038180800382c0e04080085e1a70012c0e040800834c0b0381020020724dc560702040040e09382c0e0438040044a70581c080e041240ae3103810a61001039c560702040582a0738ac1607020400432705b0c4c04080fc1ce0b03810042a0d015c160438040040c003a100e040800818087
  | 7, 4, 2 => 0x581c0810014cc1ce0b038102002074c9c000b03810042302b02c0e04084c4040e72181c08100103824e0b03810200207235c081001038340009381c08100103024457058980e04080b06ce0b9801c081001039c16040805c040e0038ac4c0702040040c705811b0100103800e0b038102002074bdc622b03810202a07382c0e04478401c087
  | 7, 4, 3 => 0x581c08d20800834e2b03810200207031c0e0438040041a0938ac0e0408008183670381020021f03824ee44201c081001031c1604080081c00783cd4160702040040e705b100e040803810e8405810040e02801e680b03810200207382c0e04380401808715b0c0e04080a81ce0b03810200219021c1607022542002073ae816070204144087
  | 7, 4, 4 => 0x581020170103000e0b03811b410160d9c16046c040040c00390c0e04080081c0c70581c08d60800834e310581c080212815c000702040040e2fb01c081007068101273582c0e04010380ae2b03810200206049c1607020402e0e04382c0e0408008820e70581c08d80803810e0b03810ca020d015c7807021c020020738ac1607020d4040e7
  | 7, 4, 5 => 0x589808100103a00e0005810041a028018000b120102002073000cc0702040040e67201c08100103824e0b03810200e043c1c1607024dc200207381c08f2080081c1275d01c0810010c824e0b03810213601039c1604080081c6a003a10160702038100570581c08102503010e0b0381020026b869c000b03810200219302e600702040040c7
  | 7, 4, 6 => 0x1582c0e040800802e2b03810060207049c160702360200c04382c4c0702040047d70581c08109c0081ce0b03810200207275c0e04080081ca4093a70160702040040e705b800e040800834e0b1301c081001289c560b020401c080038001607020402e3660581020021503000e0702040040c04049c560702040540e19b8ac16070204004407
  | 7, 4, 7 => 0x2c0e04080087ac0b020081c0500049c160702040ca0e04382c0e04080a8180870001c08100103024c0b1301c080e04015d740b03810200211b800160702068100565981c08100702024e0b03810200220021c1604010386c05003ad5860702040040e70581c081007020d4e2b2201c081001039c1607020409c0207382c0e040805c18087
  | 7, 4, 8 => 0x3810200e0412424e0b03810200e0427dc087029840040e0038ac16070200c540e71581c08030103818e001581c082a070158000b03810202c3cb0001604080a41c0861882d86040803810eba0581c0810012b1c1607020b0041a02b81c0810010f8244570581c081001128d4e0b03810200200821c5c0b02040040e00382c0e04080081c7d7
  | 7, 4, 9 => 0x1c08100108c24c0b038101c0802849c000b0381020023733181604080081c007058102002070b400e0b03812741001039e58070214c20020738000e04080a81c3360581c080e1b0200ae0b0381020021ea91c000b0381020363530005c07020401c2d61882c0e04010680af390581c081001039c0e04010380a1243b81c08100103824587
  | 7, 4, 10 => 0x2c0802070300a007
  | 8, 0, 0 => 0x2c0e04080081c8770002c0e04010a81c0574202c4c0702040040e800210160702040041a700344160702040040e7000c41607020401c0870002c0e04080081c2570002c0e04080b01c0871582c0e04080081c1980002c0e0408038102d70002c0e045f840040c70002c0e04080081c21705acc0e04080081c1280002c0810160081c0070000016070204004016000b81607020401c087
  | 8, 0, 1 => 0x2c0e04080081cd470002c0e04080081c4d70002d600702040040e70002c0e0469040040e70001c0870080081c1270002c0e04080081c1970002c4c0702040041a70581c0810010383408805b0c0e04080b0040e800000160702040583660002d8607020401c08700000560702040040c60002c0e04080085e0e70581c087029840040e81582c0e04080081c1a81882c0e04080b0040e8
  | 8, 0, 2 => 0x5acc0e04080081c0885d02c0e04080081cf080002dc00702040040e705b0c0e04080087e0e80002c0e04080081c1670000016070204004a26058980e04080081c1286802d860702040040e80002c0e040800834127000001604010380a006058980e04080081c3680002c0e04080086c1a70002c0e0408009ae0e7680c4160702040040e81582d660702040040e805b4c0e04080b0040e8
  | 8, 0, 3 => 0x581c08bf080081cc98000c41607020081c05705b21860702040040e80002c0e0408008181677202d660702040040e80001c0810010a81c1270002c600702040040e70002c0e04160081c0570581c08bf47840040e8058980e04080081c0c80002c0e0408008181a70581c08da080081c3680581c0810010381049800000160702038100560002d600702040040c75d02c0e0408008540e8
  | 8, 0, 4 => 0xac160702040041a70002c0e04080081c7970581c08bf08008540e86882c0e0438040040e80002dba0702040040e70002d862602040040e705898880702040040e800000160702040042564202c0e04080081c0880002d660702040040c7002e81604080081c00721a10160702040040e8000ac160702040041970002c0e04080083423715a10160702040040e80002c0e04080081c497
  | 8, 0, 5 => 0xac0e0408008540e71582c0e04080081c1280002c0e04080081cce70581c08d238040040e8000001607020400419618ae8160702040040e8058980e04080081c0881582c0e04080081c3680002c0e04080083408772210160702040040e85d02c0e04080b0040e80000008100103800126632e8160702040040e8002e81607020401c0870581c081001038244581582c4c0702040040e8
  | 8, 0, 6 => 0x2a80e04080081c12705b800e0438040040e8058980e04080081ca48682e8160702040040e81582c0e04080081c0c80002d4a0702040041a7000c40e04080081c1270581c081001038101280002c08bf080081c0070581c0870080081c1a800210160702040040c70001c0810160081c1270581c087008009ae0e80581c0870080081cd4800148160702040041a7000000e040803810126
  | 8, 0, 7 => 0x2c0e047b840041a70002c0e040846c040e70002c0e0408008183670001c0810010c81c1271882c0e045f840040e805acc0e0438040040e80581c08bf080b0040e80002c0e0408008d20e70002c4c0702040040c70001c0810100081c1270002c0e046d040040e70581c081001038180886302c0e045f840040e80002c0e045f8401c0870030c0e04080081c1270002c0e0465040040e7
  | 8, 0, 8 => 0x2c0e0438040041a70010c160702040040e70002c08100103834007001d4160702040040e705b200e045f840040e81882c0e04080081c2584202c0e0438040040e805acc0e0408008540e80002c880702040040e7000000e04010380a1260002c0e04080081c4571582c0e04080081c0880002c0e04080081c2373582c4c0702040040e8218ac160702040040e80002c0e040800818127
  | 8, 0, 9 => 0x2c0e04080081ca470581c0870080081c1280002d4a0702040040e70002c0e0408008180871882c0e04080081c1a80002c0e0477840040e700390160702040040e70581c0870080081c368002e80e04080081c1270581c0810160081c1a80002c0e0479040040e700148160702040040e70002c0e040803834087000ac160702040040c7058980e0438040040e80581c08d2080b0040e8
  | 8, 0, 10 => 0x160702040042360002c0e047b840040e70002c0e040803810497058980e0408008540e80002c0e0408008541a70581c08bf080081ce7805acc0e04080b0040e80581c0870080081c0c8358ac160702040040e85d02c0e04080081ca2805b81860702040040e8000000e0408008641260002d6607020401c08705b0c0e04080081c1a80002c0e0408158040e7000ac16070200c040e7
  | 8, 0, 11 => 0x68ae8160702040040e84202c0e04080b0040e800000160408008340060002c0e040103834057002101607020401c0871582c0e0438040040e80581c08100b8081c0c8000c41607020400425705b4d660702040040e80581c08d8080081c0c80002c0e04080081d007001ac160702040040e70002c0e0408194041a70001c08bf080081c127002101604080081c00705b0c600702040040e8
  | 8, 0, 12 => 0x5b0c0e04080081cce80001c0810010382487700000560702040540e6058980e04080b0040e80002c0e0438040043670002c0e04080b0041a70002d6607020081c057000000e0429840040e60002c081001038001270002c4c07020401c0874202d860702040040e800000160702040340860002c0810010386c0075d02c0e04080085e0e80581c0870080081c08818a10160702040040e8
  | 8, 0, 13 => 0x2e816070204004a270002c0e0408009820e70002c0e04080081cc970581c0810160081c1281882c0e04080081c3680002c0e0408008940e75d02c0e04080081c1a80581c0810160081c3680002c0e0447840040e70002d860702040041a70002c081001038180070002c0e0408038101271582c0e0408008540e80002c0e04080386c0870002c0e04650401c087000c4160702040041a7
  | 8, 0, 14 => 0x2c0e04080081cf071882c0e04080081c0c85d02d660702040040e8002101607020081c0570581c0810160081c0c80001c0810010383412705b0c0e04080081c1280002c0e040805c040e71882c0e0408008d20e80002c0e046c040040e70002c0e04080381808705b4c4c0702040040e805b0c0e04080081c3680002d880702040040e71882c0e04080081c1280002c0e0438040040c7
  | 8, 0, 15 => 0xac1607020401c0870002c0e0408194040e70002c0e0408008540c70002c4c07020081c0570002c081001038100070581c08bf080081c1a80000016070200834056002cc0e04080081c1270002c0e04080081c6a70002c0e040805c040c70002c0e046c040040c705b204c0702040040e805b0c0e04080081c0c80581c08d25f840040e8000ac1604080081c0070581c08f208008540e8
  | 8, 1, 0 => 0x5acc0e045f840040e81582d860702040040e80581c0810160081c088000b8160702040040e75d210160702040040e80002c0e04010380a1272182c0e04080b0040e80581c081001038102d8188ac160702040040e80002c0e04010386c0570002d8e0702040040e71582c0e04080b0040e80002c0e04080081c9f7058980e04080081c408000c416c302040040e7630ac160702040040e8
  | 8, 1, 1 => 0x160702040180860581c081016158040e80002d540702040040e7720c4160702040040e81582c0e04080081c3385d02c4c0702040040e8002e8160702040041a70002c0e04080b004367002100e04080081c127000001604080081800605b0c0e04080081c0880002c0e04010381805700318160702040040e70002c0e04080081c2d71882c0e04080081c0880001c087029840040e7
  | 8, 1, 2 => 0x2c0e0408008640e7000ac1607020081c0570581c087008008540e80002da60702040040e70002c0e04080087e0e7000c4160702040040c700340160702040040e70581c081001038344d84202c0e045f840040e80002c0e04080b0040c7000980e04080081c1275d02c0e04080081c1280002c0e0408080040e7000000e040800834126002100e04080081c0c75d02c0e04080081c368
  | 8, 1, 3 => 0x68a10160702040040e80002c0870080081c0070581c08bf080081c368358c4160702040040e80001c081001038181270002c4c07020400440705b100e0408008540e80002d900702040040e7058980e045f840040e80002c0e045f840041a70002c0e0401038100570002c0e0408008641275d02c0e04080081c0c80002c0e04080081c3370002d860702040040c70001c0810010386c127
  | 8, 1, 4 => 0x2c0e04081281c0870002d300702040040e71882c0e0438040040e8000ac0e04080081c1270581c0870080b0040e85d02c0e04080081c0880581c08bf080081c0c800000160702008180560002c0e04380401c0870002c0e04080081c0170001c081001038244575d0ac160702040040e80002c0e04080081c40705b81660702040040e805b0c0e04080081d0080581c08bf080081c128
  | 8, 1, 5 => 0x2e8160702040040c70002c0e04080081c577058980e04080081c1a80002c0e04080a81c08700000160702040043261582c0e045f840040e80002c0e0408008344d70002c0e04080b01c367000ac160702040540e7000ac0e04080081c0c70002c0810010a81c0070002c0e0429840040e70001c0810010381012700001080702040040c60002c0e04080081ce770002c0e040800818017
  | 8, 1, 6 => 0x1882c0e04080081c9f80002c0e04080081cfa700000160408038100060002c0e0408009e80e700000160702040044060002d8e07020401c0870002d660702040041a70581c0810160081c6a8000000e04080081812605b0c0e0408008540e80002c0e04080081ca271882c0e0408008540e80581c08bf080081c0880581c081016008540e80001c08ef080081c1274202d660702040040e8
  | 9, 0, 0 => 0x581c0810160081ce000581c0810070218000b02040040e00302c0e0408008540e70581c0870080081ce000581c0810010318160702040040e0438ac160702040040e70581c08100103818e0b03810200207049c160702040040e1b382c4c0702040040e70002c0e040800834c840581c081001039c16b303810200207382c0e04080081c1a7
  | 9, 0, 1 => 0x1607022fc20020738000e04080081c1265d02c0e04080081ce000581c080207015816c30381020020738c4160702040040e7
  | 10, 0, 0 => 0x160702040040e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc5093fffe4940057256198473a8c69333b4d4d101ae03e0af093fc4324a7ffe0acc4b2b2eda51b41f5abe286e393f126b5fa8da9e67bef77ff7f0003af6c0001b6bff
  | 0, 1 => 0xabe286e02506494005725619bf1cde39cccc4b2b2efa51f41f557256198410880080fffffffc4908900a0033818879dc33ad6c57244090410800000541d791c6c0ed94a0
  | 0, 2 => 0xffe7e7fbd3f9a6bdf03200080010000000a8da9e67b8c57396c541d791fdaf9b6bfffcc7e778623cc529300000003b6f76ff5f5725619bf5cfebdcccc4b2b2efe51fc1f5
  | 0, 3 => 0x57256198650ec9480033818842d0659420a8da9e67baf577b7fcc4b2b2efe57fd5f5572d699c4908900a0a8da9e640e321c6335725619bd1c9a29cc57256198450a88480
  | 0, 4 => 0x54056118400880080fffed6f3ffff6ff5f5725619bf1ccc1080fffed6f3fffe4d613a8da9e64080010020f093fd4f24a7ffeaa0000000006320c613abe286e3b7f76ff5f
  | 0, 5 => 0xabe286e2935124155fffffffc6d0ed94a0541d791c4808900a0ffe7e7fbf3fde7bdfffffffffdbf9b6bffabe286e0010000000573c5093fdce49400573d799c6d0ed94a0
  | 0, 6 => 0xa8dbbf6c0e329c6b30320008391c12294ccc4b2b2efe51fc1f55725619bf1cde39cc000000002406494005725619bf7ffeffdffffffffffffed94a0ffff7bbc4908900a0
  | 0, 7 => 0xabe202a393f1241555725619bf3fde7bdf5725699ff1cdf39ecfffffffc492a906a20003af6c0000900a0a8da9e640e101c031a8da9e640a301423357256198610cc1080
  | 0, 8 => 0x573d799ff9cdf39ecfffc5093ffff6ff5f0000000392f126b5ffffed6f0490800000fffffffffbfdf7bff33b4d4d101ae03e0a5725619bf1efe3fce57244093f1cd6394c
  | 0, 9 => 0x541d791c680cd10a0abfa9ee79bf136b7fa8c286600230042130001290c0001b29ecfffffffc4b38942b3573d799ffdcffbdec54056118600cc108033b4d4d101a802a0a
  | 0, 10 => 0x541d791ffefffffffffe7e7f8410880080ffefeffc4908900a0a8da9e640e321c633df6f6bbc4908900a0fffffffc4f3a9c6b300000003b4c76bd4c00000000040208400
  | 0, 11 => 0x20909443b6f76ff5fa8da9e640e321c43100000003b6f76bd4c573d799c4908900a05725619af759ec1d55725619bf7ffefddda8da9e640c021842000000003b6d56f95d
  | 0, 12 => 0xa8da9e679af136b7fffff7bbc4908900a0abfa9ee79ff33ef7fffffffffdbf9b41f5fffffffc4908900a0abe0008393f126b5ffffc50906d0e494005725699ff1cdf7bff
  | 0, 13 => 0xf093fc4724a7ffe2aa8da9e640e3218420f093fc4324a7ffe0a5725619bf7ffeffdffffffffffffffffff001818040c0218420abe286e393f000000a8da9e642e365d633
  | 0, 14 => 0x3b6f56fb5fa8da96600e3208400ffffffffd9c9b29ec5725619bf1cfe3dcca8da9663bef76ff5fabe286e393f004213f093fc4324a7ffe0adf6f6bbfffddff9fd
  | 0, 15 => 0xffffffffdbd9b69fddc5f7b3c4808900a0a8da96600e320c613fffffffc690cd10a05725619bf7fdefbdffffffffc490e914a0fcdfff7c6e3edd6b30320008393f126b5f
  | 1, 0 => 0x3b0c56394c5725619bd3f9a6bdf57244093f1cc41000fffffffff9cdf39ec57244093f7ff6ff5ff497fd5b64afffe8a001818042c0659420a8c28663b6f76ff5f
  | 1, 1 => 0xefebafec4900900a0a8da9e650eb61fe3b540d691c6c0cd90a0a8da9e640e301c23300000003b2f567b5ffffed6f3ffff6ff5f5725619bf1cde7bdfa8da9e67bef659420
  | 1, 2 => 0xfffffffc490a904a0abe286e0033004213df6f6bbfdbd9b69fd33b4d4d101ac03a0a00000003b6f16eb5f5725699c4108900a05725619bf1cde39cc5725619bf1cde39cc
  | 1, 3 => 0x126b5f5725619bf1cde39cc00000003b6f76d555fffffffc490892aaa00000003b6f76ff5fa8da9e679ef33ef7f5725619941ae83e8afffd7198490880080
  | 1, 4 => 0xfffed6f3ffff6d757a8da9e640e333ef7ffffedef7fffe5d6330001290c0000900a0fffd799c4908900a05725619af149e01c400000003b6f76fd5d5725619bf1cde11c4
  | 1, 5 => 0xffff7bbfdbf9b41f5cc4b2b2efe53fc5f5a8da9e640e321c6335725619bf1c9e29cca8da9e66be517c175fffc5093ffff6ff5f00000003b6f76ff5ffffffffc4908902a2
  | 1, 6 => 0xcc4b2b2efe51fc1f5ffffffffdbf9b6bfffffffffc4908900a0fffe52b3ffff6ff5ffffd719bffffebdcc5725619bf1cde3bce5725619bf7fec9480fffd719bfffec9480
  | 1, 7 => 0xefebafeffff1febfffffffffeff59fc1f53094d450002e0160200101000000200400fffd799ffffed94a0fffffffeff59fc1f5573c50906d0e49400572561984109a6bdf
  | 1, 8 => 0xfffd799ffffed94a0fffffffffff9febffdf6f6bbfffddff9fdfffed6f3fffe49400ffff7bbffffffd5f5dc4f6b3efe5dfd1f5abe0008393f12294cfffed6f3ffff6d555
  | 1, 9 => 0xffefeffeff59fc1f500008440000002a0adc5f7b3efe59fc1f5541d791c6c0ed94a0fffc5093fffe49400dc5f7b3efe5ffd5f510145010000e01400fffffffffffffffff
  | 1, 10 => 0x8b6202a393d12695deccbaf6efe71fc3f7541d791c6c0ed94a020909440002200602fffff7fbffffeffdfffefeffffffdffbffffffffffffddff9fdfffffffffffffd5f5
  | 1, 11 => 0xfffc5093fffe4be0aecdbbf6efe51fc1f5fffc5093ffff6bd4c8b6202a2935124155541d791c6c08d80a0cf6b2bafffd1fe9fd5735719bf1cfe3dccdf6f6bbeff59fc1f5
  | 1, 12 => 0x4721218bf1c1e29cc5405611af04de11c4a8c28662927124357fffffffffffffbdecefebafefffd1fe9fda8c2866392f126b5ffffffffffffffbdecffff7bbfffffffdfd
  | 1, 13 => 0xcc4b2b2ffef7fffff00000000002200602ffffffffdbf9b29ecfffedef7fffe59420abe286e3b3f567b5ffffcd4d3fffe496022090944100a603e0afffed6f3ffff6bd4c
  | 1, 14 => 0xecdbbf6efe73fc7f7abe286e393f126b5f00000000000000000abe286e391c12294cffefeffffff9febffefebafeeff51fc1f5fffff7fbffffeffdf0000000100a603e0a
  | 1, 15 => 0xfffe52b3ffff6fd5dcf6b2baeff51fc1f5fffffffffffffffff00000000000004213cc4b2b2ffef1febff00028e64000014233a8da1a240e321c431ffe7e7fbf3f9e6bdf
  | 2, 0 => 0xffe7e7fbf3fde7bdfffefefffdbf9b6bff00000000000601400cc4b2b2ffed5ff9fdabe286e393f727f5fffe7e7faf359e41d5cc5b3b2efe53fc5f55725619bf1cde11c4
  | 2, 1 => 0xabe286e393f126b5ffffed6f2ff596c155ffe7e7fbf3fde39ccdf6f6bbfffdcd90a0a8ca8e640e301c233cc4b2b2efe51febfffffff7fbfffec9480ffe763bbf3fde51d5
  | 2, 2 => 0x804000010020fffffffc4d0a984a0efeb2baffff1fe9fdffefefffffddff9fddf6f6bbfffd9fe9fddf6f6bbfffddfd1f5fffffffffffed94a0ffff7bbfffffffdfd
  | 2, 3 => 0x2a0afffff7fbdbf9a6bdfffffffffffffffdfdefebafeffff1fc1f5ffe7e7fbf1cde39ccfffff7fbffffebdcc8842022392f126b5f541d71186c0ec9480
  | 2, 4 => 0x1014501100ae03e0afffc5093ffff6bd4cfffc5897fffe594205725619bf1ccc1080fffd719bfffec9480ffff7bbeff59fc1f5ffe763bbf3fde79ddabf296e393f326f5f
  | 2, 5 => 0x8440000000202fffffffffffffd5f5fffc5093fffe49400ffff7bbffffed94a0cc4b2b2efe51fc1f5fffffffc4908900a0ffffffffffd9fe9fd0001290c0001b6bff
  | 2, 6 => 0xdf6e42b3ffdd6f95dffe7e7fbf3fde7bdfffffffffffffffffffffffffffffdffbff5725e5dbf1cde3bce00000000000000000ffe7e7fbf3dde79ddffff7bbffffffd5f5
  | 2, 7 => 0xefebafeffff0d80a0fffffffffffffffffffe7e7fbf3fcc1080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0003fffe00000ff03e39b8e331e73332fcfcfd01fe03e0ff203fc030001ffe00cd030302800100100ffe383e381f10210f00fc1c647ffefdeff0003fffc0001fffff
  | 0, 1 => 0xffe383e3fe0fffff0ff03e39bf1cde39cccd030302f001e01c0ff03e39b800102100ffffffff800102100ff1f9f878fc31e73cff038383800102100001c7c1c7e0efdef0
  | 0, 2 => 0xffe3e3fb81f10210fff03838380010210000fc1c6471cce18cc001c7c1c01f00000f00e06078703ce18c3000000007ffefdeffff03e39bffcfffffccd030302fe01fc1f0
  | 0, 3 => 0xff03e39bfe0fffff0ff1f9f87fe0fffff000fc1c6471fce18cfcd030302fe0ffdff0ff03e39b80010210000fc1c640e321c633ff03e39b81c10210cff03e39b8e031e730
  | 0, 4 => 0x6018000000000ffff83e3ffff0210fff03e39bf1cd02100fffc0063fffe0000300fc1c64000000000f203fc1f0001ffef0000000000e321c633ffe383e3fffffffff
  | 0, 5 => 0xffe383e3800102100fffffffffe0fffff0001c7c1c000000000ffe3e3fbf1fde39cfffffffff81f10210fffe383e3800102100ff1c0003ffce00000ff1fff9ffe0fffff0
  | 0, 6 => 0xfc7c7c0e32fdef3ff03838381c10210ccd030302fe0100100ff03e39bf1cd0210c000000007e0efdef0ff03e39bfffffffffffffffffffff02100ffff0303800100100
  | 0, 7 => 0xffe3030381f100100ff03e39bf1fde39cfff03ff9ff1cdffffcffffffff8033027030003fffc0001ffff000fc1c640e001c03000fc1c64003000003ff03e39bf00de39c0
  | 0, 8 => 0xff1fff9ff1cde39ccfffc0003fffe0000f0000000001f00000fffff83e3800102100fffffffff1fde39cf32fcfcfd01fe0200fff03e39bf1ffe3fcfff038383f1cd0210c
  | 0, 9 => 0x1c7c1c700ce18c0ffff9fe781f10210f00e000600030000030003ff9c0001ffffcffffffff803102103ff1fff9fffcfffffc00006018700ce18c032fcfcfd01f00200f
  | 0, 10 => 0x1c7c1c7ffefdeffffe3e3fb800102100ffe3e3fb80010210000fc1c640e3200003ff03e39b800102100ffffffff8e331e733000000007fcefdefc000000000e021c630
  | 0, 11 => 0xfc1c647ffefdeff00fc1c640e321c030000000007ffee18ccff1fff9f800102100ff03e39bfe01fe1f0ff03e39bffffff9fc00fc1c640e021c630000000007fccfd8fc
  | 0, 12 => 0xfc1c6401f00000fffffe39b800102100ffff9fe78ff31e73fffffffff81f102100ffffffff800103f00ffe0000381f00000ffffc0003fe0e00000ff03ff9ff1cdfffff
  | 0, 13 => 0xf203fc070001ffe3000fc1c640e3200000f203fc030001ffef0ff03e39bffffe39cfffffffffffff0210f001c1c040e021c630ffe383e381f10210000fc1c647e3efdef3
  | 0, 14 => 0x7ffcfd8ff00fc00600e3200000ffffffff81c10210cff03e39bf1cfe3fcc00fc00607ffe0000fffe0006381f000003f203fc1f0001ffe00ff03e39bffcdff9fc
  | 0, 15 => 0xffffffff81c10210ccd1f7f1e80010010000fc00600e3200003fffffffff00de39c0ff03e39bfffdff9ffffffffff800f03f0000fc7c7c7e3efdef3ff03838381f10210f
  | 1, 0 => 0x71cce18ccff03e39b81f10210fff038383f1cd02100fffffffff1cde39ccff038383ffff0210ff203fc1b0001ffe00001c1c047e0efdef000e000607ffefdeff
  | 1, 1 => 0xffe383e380010210000fc1c640ffe1de3f000060187e0cfd8f000fc1c640e301c0330000000071fce18cffffc0063fffe0000fff03e39bf1cdfffff00fc1c647ffe00000
  | 1, 2 => 0xffffffff800302700ffe383e3803102103ff03e39b81c10210c32fcfcfd01fc0380f000000007ff0fc0ffff03ff9f8001ffff0ff038383f1cde21ccff03ff9ff1cde3fcc
  | 1, 3 => 0xfdeffff03e39bf1cdffffc000000007ffefc0f0ffffffff800103f0f000000007ffefc0ff00fc1c640ff21c63fff03e39b81ff03f0fffffe39b800102100
  | 1, 4 => 0xffff0363ffff0010300fc1c640e32fdefffffc1c67fffe1c63300007c1c0000fdef0fffc7c1f800000000ff03e39bf001e21c0000000007ffefd8fcff03e39bf1cde21c0
  | 1, 5 => 0xffff030381f100100cd030302fe03fc7f000fc00600e321c033ff03e39bf1c1e21cc00fc1c647e00fc0f0fffc0003fffefdeff000000007ffe0000fffffffff800102703
  | 1, 6 => 0xcd030302fe01fdff0ffff83e381f10210fffff83e3800102100ffff0303ffff0010fffffe39bffffe39ccff03e39bf1cde3fcfff03e39bffff02100ffffe39bffff02100
  | 1, 7 => 0xffe383e3fff1fe1ffffff83e3fe01fe1f000fc7c7c003e01e03001c1c04000200600fffc7c1ffffe00000fffffffffe01fe1f0ff1c0003fe0e00000ff03e39b8001fffff
  | 1, 8 => 0xfffc7c1ffffefdef0fffffffffff1fe1ffff038383ffcdfe1fcffff83e3ffff02100ffff0303fffffc1f0cd03631afe0dfd9f0ffe3838381f10210cffff83e3ffff02100
  | 1, 9 => 0xffe3e3fbfe01fe1f00000fcfc000003e0fcd1f7f1efe01fc1f0001c7c1c7e0e00000fffc0003fffefdef0cd1f7f1efe0ffdff0001c7c1c000e01e00ffff83e3fffffe1ff
  | 1, 10 => 0xff03838381c10210ccde30362fe31fc1f3001c00007e0efc0f000fc1c64003200603ffffe3fbffffe39cfffe3e3fbfffdff9ffffffffffffcdff9fcfffffffffffffe1f0
  | 1, 11 => 0xfffc0003fffe01e0fcdff1f66fe01fc1f0ffff8383ffff0210cff038383800102100001c7c1c7e00fc0f0ff038383ffc1fe1fcff1fff9ff1cfe3fccff03e39bfe01fe1f0
  | 1, 12 => 0xff038383f1c1e21cccd03631af00de19c0cde30362803100103ffffffffffffe39ccffe383e3ffc1fe1fc00e0006001f00000fffffffffffff0210cffffe39bffffff9fc
  | 1, 13 => 0xcd030302fffffdfff00000000003200603ffffffff81f10210cfffc1c67fffe00000ffe383e3f1fde39cffffc1c67fffe0060300fc1c6401fe01e0fffff83e3ffff0210c
  | 1, 14 => 0xcdff1f66fe33fc7f3ffe383e381f1fffff000000000000fdef0ffe383e381c10210cffe3e3fbfff1fe1ffffe383e3fe01fe1f0ffffe3fbffff0210f0000000001fe01e0f
  | 1, 15 => 0xffff8383ffff0210cff038383fe01fe1f0ffffe3fbffffff9ff0000000000001c633cd030302fff1fc1ff00001c6400001c63300fc00000e321c030ffe3e3fbf1f1e21cf
  | 2, 0 => 0xffe3e3fbf1fd0210fffe3e3fb81f10210f00000000000e01e00cd030302ffcdfd9fcffe383e381ff03f0fffe3e3fbf001e21c0cd1f1f06fe03fc7f0ff030303f1cde01c0
  | 2, 1 => 0xffe3ffff81f103f0fffff83e3fe0102100ffe3e3fbf1fde39ccff03e39bffcd0210000e000600e301c033cd030302fe01fdfffffffe3fbffff02100ffe30303f1fde01c0
  | 2, 2 => 0x1c0400001c630ffffffff8e031e730ffe38383fff1fe1fcffe3e3fbffcdff9fcff03e39bffc1fe1fcff03e39bffcdfe1f0ffff83e3ffff02100ffff8383fffffe1fc
  | 2, 3 => 0x1e0fffffe3fb81f10210fffffffffffffff9fcffe383e3fff1fe1f0ffe3e3fbf1cde39ccffffe3fbffffe39cccd03030281f10010f001c60187e0ee18c0
  | 2, 4 => 0x1c7c1c01fe01e0ffffc0003fffee18ccfffc1c07fffe1c630ff00601bf1cce18c0fffc601bfffee18c0ffffe39bfe01fe1f0ffe3e39bf1fde39ccffff9fe781f30270f
  | 2, 5 => 0x1c64000000603ffff83e3fffffe1f0fffc7c1ffffe01e00ffffe39bffff02100cd037f1efe01fdff0ffffffff8001ffff0ffffffffffc1fe1fc00007c1c0000fdeff
  | 2, 6 => 0xff038383ffcd0210cffe383e3f1fde21cffffffffffffffe1fffffffffffffdff9ffff03fffff1cde3fcf00007c1c000001e00ffe3e3fbf1cde39ccffffe39bfffffe1f0
  | 2, 7 => 0xffe383e3fff102100ffffffffffffe39cfffe3e3fbf1fd02100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 315 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 315 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 315 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 315 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 42
  | 6 => 1054
  | 7 => 3079
  | 8 => 705
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff83de64ff57ebb5ead1aca7e409410bdd1a5b1cd07d9d1dc96ee472c4035024c33dd456b9ecb5a3b8d910ceb476466da7a2cbcb99bd0b2a937d81e29287670f8c71ab4482c416dc7fd81e1a7d52a0be791f133d6eb3214269a05634652ef16c619cd1a053272dc14da254604d1171f64c18751645f2d05d40ba5b353ce530c7377d550c2c5315b62643064223c528b20fddd66b0c3f047e06f786ca06c1e7f20692970f056da780
  | 6, 0 => 0xfb71aff0efd143c0ed2e81f0eccb7400e9fc0db0e4f6be50e33c7b90dff82120dc479fe0dc001ce0d9371530d892b870d2893920d15d59f0c12d1f90c05aa5d0bc24eb10b7de1e10b7d11210b746de90b7126830ab1918c0a247bf209d61b6709c80e5009ba3b35099990ec0980610708f12b6408d7f62e07baf99f07b275e30776336f075b3a910756736a07522af60751eef807210c3a071bcfcd06dbce3906aa9b83067eff1d065902d10647a4c105fcea2e05c53e5a05b67ab30572a5fc056da78005398d1005250efe04f4acec041caea80395bc37030fae0c02f4eecb0220f75e01eae11801bcfde20105986200ecd97100b93685005914fa00339b29
  | 6, 1 => 0x1fbaa2701ec1db811e8136e51e56950f1e50d3981e120bcb1de8e6291de8a87b1dd983ee1dd3c1c51da245a61d962d691d7e9edc1c8f87d01c7063e61c4478291b9c5e751b9a70681b2f1bb11b21e3511ae554351ad4612d1ab91ca41aa153821a2c019b1a25df4619f0853419ac148319a4c6871916690a18abe9c5172686b11703f31a16ab8c8d166fd21316597d23160be5361606d7971603466915e62667159c5eca14e62f7214dc6d0b14d1e6ea14887efa14022c541314630812e6f40312507a59123f566811d8c778119fa2f21198568011692337115c3882113c0cc510db7bc910c7817110a849971094faf8108d56fb106d9edf1060ff8e0fdd39cd
  | 6, 2 => 0x30c0fbd430ae6cde30802c973005149d2f697ada2eb322642eb1aa0b2ea6c05d2e5295f42e4444692d4ce9c52ca7cc942bedc5d12bb3a9b02bae7fae2b95dbd02b5c24492aa5d51529d938ea296c5c4528c0518e28b6813f2884ead1280f6f56279915df276434a5275b920527580c2e2703085a26fedd3826ed46ef26d0a76c263ce2f525e1dcf9250dd18024f7fe9d24a4f105246bb9af2458270c244bec2623f5173423ef3fb923941cb92356a07a232f66fe23229a7a22ee0e7622afdc65228932ab225e523a225a720d223a9b8d220d095f21f40ce021d146cd2184f044217b5016211141d7210d603d20d921aa204a562a1fd76fd11fd528dc1fc4463e
  | 6, 3 => 0x417ecd76417a81cf40ea28754090fe93406fce263fbf8a8c3fba1ba73fb9c1a73f98aa6b3f7e6b503f43c51c3f25fd303ea34f7a3e90df733e3642b93e242ad43e1d34483e172a5a3e067a0a3d529e1f3d3a07cd3d3176853d2b01b03d2718ad3d22d0e43c9524c83c73d4ee3c6b0fb93c2317f03bcc4b8e3b7d1aa53b40bbba3a5ab3343a0eb1fa39fb5db839d7878039bddf0e39a071f639586dc1394ac25a393630d938d4e1af3844f333381aa4aa381151f737d6a15a3655d9c1364dba8d36369b91361baeae357a781a355e1f0434bd92e33492695c340c0ddf33d88edc33d11c9533a6ed97339a36b632fc7e7c323ceade321cf1c73209c3cc31491bd4
  | 6, 4 => 0x50c47b775047810c502e5936500882e54f99b7914f7aea7a4f7549bc4f3530154ee4194c4ec0e3b74e875dd94e6ca3e64e5c43724e0141004de35a004dc98a5c4db4e2bb4d5569194cd1cab54ccbf8324cc6026d4c58a61e4c2717ee4b7ddc064b6882954b215a824ab096b749dd534b49d2f6184971ec704966fcc04930a89b48facd0148a22a3748893a7a478ed1c947741cc446de68bf46d645d346ce433746ca3d1146946407468d23fb45c57ac345c2dbcc45ade49045185f43450b2a40446607d34459c9ea4443e5a2443571d943be693643a5743a437ce7f642e83d4842e1846c42cafaf142b3a3fe424c63c7421e5f374204d6ca41e2a88641a88d3b
  | 6, 5 => 0x614982626126773960804f1e5f8dc4f65f6c00435f3c4d2a5f26e13f5f1c9e2a5f16df6a5ef4abd15ea19efc5e4f32e65e3439a45e10bf4a5df2eb995ddb3f605dd275755daf18065daec0b05d8e50585d1a95a55c86ba0f5c331dad5bf0e2135acf5be05a3605d159cc583a59b6feb9593f47ef5913c98558bcfd2358878f92581e7dd957c70ba957186c755703ecf1568392b356821b02565b5541564852af55cf9c6255b8674f55a88e4555855a5b55747fe0554eb64e5543cca0550ff9ab54aaacd35483357b5478480c541ccb83540db02353c7623e53b8a38d538be06252d96295524e2c9b5216040d51551b20514b0d6150e1aec350e0c26850c9344d
  | 6, 6 => 0x7200ab4071ed6a2b71e7969571ae9d75716db0df713c9a2170c44dfb7020915d6fd531076fc9808d6f8839566f3e76856f2d60f66ec33b176e5d80296d89a1566bc96add6ba5ac266b38251d6b2ed6a86aba7bd46a76ed3169fdfe6a69904ec9694fe0066917c98368d3eb3e68b4d62668aa067968a06c3b689b49e267a3272d67a1484c66e60d1d66bf861a667616136654fe8866427f57661467a165a0cc8c659b8b73653d59ad65333af364dec28464cfacd264bd795b64adb8e06494cbc66493761164182a7d63eb977263d6d91f635e23ba634f199a632c349262facecc62ef45bf62df55df62555491624b916861d813c061a85c2561a23531619b4dce
  | 6, 7 => 0x803b3a087f85c0f17f7faf457f5676647f39b5777f04dc867e93fba57e8691c77e5dc07f7e1ba9fe7dc2aa607db1cedc7da68a6a7d9e80da7cacf5f97ca423e57c6b304c7c3a6b237c2cfebf7c1f12f67c1e2e7c7c11c9137b901b097b83513e7b47b9167b3352c17ae3893f7ae169ca7ad078527acc2fde7abe0b507a55aeb57a3c12e379f1ee4479eb1b29797ed135793f434278eb4ea278b1fbae78898d307837188377bb5590772d50a876ca0fdb7635476475ae4a4875518df37531fd4b74ec325374e30ca874c21ba87486095f74391d8f7429a63f7427dab4742353cf741b73fc73d319e27397d8a37319db9a72fe201872ef6dca72ec083372a64394
  | 6, 8 => 0x8cb996418c988ca58c59ea138c3d70238c22361a8c0b847c8bf41a728bd8e9ee8ba71b118b8de4ab8b8912128b7197cc8b5e4aef8ae849898a5041d08a4befb68a2d5b2f8a1c6d5589fd17fc89cb9c938989ed488914301388a9c96b88931dff8888c9e7884bebd288263da4881f883d875d8dfa8759faf8874bdd2a87266b2686fe8752866f35be85a2b4508581fbd3855998d2854e1d1084fccbd184d4a97584b611ad84224d3684075be3840158f883b56f8c83abf6ab836c085f834da95f833bb76a832e4de4831ea2848305193682eb38cb82c416dc823172d882064d6581ce0b4381c06b9081b2fbe48199a814817dee17817986fa80d0679a80565904
  | 6, 9 => 0x9bbac4269b557a699b54f94d9b0a5cb69ac799199a75c6029a688cc69a4cacf79a4a75169a2dbd9e99b6e7dd999bd0b7995c9450995be1e199545d6e99385e90992b1cb89898cd11987df0ac986a0d9097a8d55c97942e3e9760e774972a7c9e971d712996fa3c37967039849644852796053d6d9602e23c95da9f5395bd9b79958a8c70957a3ec59562efe795521fb29520dbfe94fb249d9442585894042a8993f58dc893f0395293d4726f93ca2cf293c45b12935845049330969b92a9604391dc8965915b644d90d0378190be119d9070b4e6905d05489041e811902d5b0c8fa533778f9e4d1a8f6a16ab8f508dfb8e7837368e6a85208e4e66158d46de9a
  | 6, 10 => 0xad0c5bd1ad03e4aeac9ab39cac4a4156ac420587abbbdc38ab857edeaa6ee141aa6ea393a9f637a7a9b1273ca94d8750a8fc3611a8b589f5a876e512a85fb602a7b74b29a7a1d3e7a6c2cba1a69872bda63e382fa6069ca6a5f8e102a5c1ad00a58c2b5aa47d430ba43b8d1da41db2a9a41cad35a303ad69a2643314a22d274ca1f7c6eba185d9f4a16d8495a1693c21a145af15a141cfaba11bc242a0c6eeada0bf761da06a51609fdbe15f9faaaea99f64b6dd9f2f7f849ed629319ec928479e2dbe589dd355f09d97fcbf9d875e6e9d7ba7379d533dd29d43c2f59d13f6189cf8d9929cf399f79cea49f89cdd57e49c932d949c4e77499bd9acbc9bcdb186
  | 6, 11 => 0xbcd5b388bcbc907cbc93c87bbc2067d6bc180e5ebbf09886bbe57f7dbbb4533abb2cbb75bb2650b0bae3eb25ba6136e1ba170c41ba0e68efba04a7adb9d2e626b9c4a930b98347cab8d910ceb85475b1b80394c9b72e1988b71c01a3b695e8a2b64f25f7b57273e1b5723450b55cad6eb5400809b51e3663b51bbf42b46bf6bfb4346eecb42497c4b3eaedccb36ec320b3419bebb334208fb32936e1b3035b66b2f6302eb2c42d7bb29848c5b25db24db242d147b18b9460b0f4dc1eb0e466d0b0dc1214b0d2ee23b06e2521b06d13a2b0499080afb58cc8af5a155faf527d73ae65ea58ae4fac10ae4c15e2ae237465ada75d31ad7913a2ad770721ad34a4a4
  | 6, 12 => 0xcacd1acccaa5600ec99e8a81c9995479c9326c37c90f3aa9c8b7e85dc87cad4bc827eabec8245490c803b5f7c7dbf01bc7ca463ec7a4a16ac74d6610c7461451c6e76b73c6004cccc5c9a184c59814e0c57d8d85c57aa553c56c9ef9c55adcc7c510d5eac502ed9ec4f23cc7c48b5772c44d7d6dc4494e70c41dd406c3ebe547c3a5fa49c3769d6cc325c5fec315fde2c2d474bfc2b1b8dec28a9bcec20ebbf9c1fcf93cc1f2a3d0c176fd74c159e19fc14fb94fc0d361dbc095e8bfc0920075c07e302bc072ccddc05fca4bc02e8fa9bfd8b2c8bfb57e29bfb47d19bef52a4fbef1370cbed967d6bec4f55bbea54c13be19c51fbe157cabbd5ddea2bd575833
  | 6, 13 => 0xdc240b61dc1fb2a9dc19cefedbe06c38dbcd1d99dbcba994dbb87123db8aa900da731c82da6f28a8da6f1439da674c8dd981d508d960a152d94b064dd941830ad92d2357d89f4207d8886d67d7f56e8fd75aa907d73691cfd6057213d5cd83e5d51552b6d4fe8f5ed4d1b38dd4bcd16bd4aaefdbd4a83640d46ed2a2d41c2e15d40cb338d3dc439fd36463d7d34f858fd317678cd2f6bc70d2dc9b5bd2d9ce45d248d6e4d1dbd377d1a0ca1ad18e0737d1085540d0ad432cd091c35dd0654d0ad02b6f52cfe8bf65cf6c8198cf64d69ccf54d149cf15236dce61b8dcce5580b6ce513842cdd66c68cdc32c7acd997d95cd736896cd32fe06ccc75c1ecb294a92
  | 6, 14 => 0xea8142f2ea58708dea4455f5ea3a5140ea2da875e9bc24cae986d3dae956b967e94a2e6ce8e0fa4de8ad03d6e848b8b0e803fb57e7be0d8de7772d12e7121fe5e6c4baebe65371bfe6527f1ce6525352e6416763e5ad9832e580f6c7e54af18ce4e004dee4cca1b0e49552ffe44562cae426eff2e3ccd4f1e3cb6d63e39955eee3753b27e2f0fe61e2da623fe29335cee254ebf9e229bd73e210c6dce1fd7feee1ef8d84e1d241a2e1a9ab54e19d6c1ae0f542ace0e71f34e0d4816be0a2c69be084d004e03fb521e006af77dfc4a1c8df3a5626debe1506de9edf87de3480bcddc41370dd82b20add331c64dd22934fdcd7c593dcc9e4eedcadc5e3dca52eae
  | 6, 15 => 0xf9155accf8f89debf8ded808f89e2872f86e0c57f85db49af8421c57f79c521ef790e489f763ce17f7560a7bf72001acf6dfd11ef6dd4e7bf683f982f6202e67f61be5f3f5e864f9f5dedc51f5a67af9f56a21dcf527a7aaf524d58ef5167eacf4c47380f4bce6bcf4940ed1f4292245f4274364f39d3f4ff2c91c3df25b3195f236ffd9f20c17daf1954d76f1750596f12bd3c4f086f045efb22faaef9917deef8bcdfbef7540d7ef5acb33eecc850ceec80053eeb193b9edf709cbedbb4cf6edb5bad5ed652011ed3b6f98ed374caaed06c1c9ec59aa37ec4582deebf7e90aebe74499ebb2e6e3ebb11d6beb9e1ad9eb94fe60eb30983deb01a236eaf6a99f
  | 6, 16 => 0xfff239c3ffcc4fdcff57ebb5ff52eed6ff4ea662ff0316fafeae66dcfea4e05efe6d91adfe671a4dfdf4a2a0fded9a48fdaefc54fd3b5006fcf71076fcdb54f4fcd31bdffcc93d0ffca4f3f1fc9291c7fc813e75fc48bce7fb8abde8fb5a9b40fb59b414fad3ffe0fa4e3deefa0f9c6ef9deee25f97145d3
  | 7, 0 => 0x630021d0620bd3c05f2387405dba0bf05d7d4d705b2eac505ab6a770560aa72055450540533fba60528aeeb04e70ca904d4175504d064d104b1bc0e0499b2c104715e16045b3bb6043f6445043d33b9043ba35504142472040897420405c08203f53a5403e863b503e0152903bf2a5503afd08103ad58cf03a7a7ad039a82b7038d424b036514f10351243e0331cac60328288202f6c71502a36d9d028e48480282a61f0265ec6202463e4702428f470229a8290229321f0221091901e6dac601dfe0b301ace79001ac8f3d018e690b018d07760167dd250118105d00fb7f9100e52d7e00c5aea2002f48270017d70e001528ba001167ce001147780010041b
  | 7, 1 => 0xa4a18090a3a77c00a3643350a2632930a200d4a0a1c88f40a110a380a01adfb09f7460b09c8d28f09bde8e109acb38409980d660993718c098a34cd097a53e009646595095537f9094b9571093db6800931d26308f2644d08cb9ce108c04d1d08c012b308bd92c0089bc0210893c4d7088ec9d50883b66b087d45640872eecf0870be5608359101081c4a800814753607fc058607f8a01807e5086e07cfa02807c8d1c207c6446507a1618d07983db607917b040781522d076dea3e0756736a074e33b20749dc20073325e007268fb9071ebcc6070b6e2706ee627e06dc1cba06d7851e06d1977a06d133fa069c9182068d4b130674bcee065e50b6065b88aa
  | 7, 2 => 0xeac46d20e6f1de20e68f5ce0e61175a0e5b61820e5a0b6a0e4dee2b0e499dbe0e4468b30e41de8b0de050250dcca99c0dc46a8a0dc2251c0d8b9d1e0d4b6ee40d37803a0d31a8270d2f75e70d1a20270d16ec7b0cfdf2310cf8593e0cd494d50cd053bd0ccafe550cbb9b490cb2e1170cac17b70c9832b90c9328990c516e970c4cdfcd0c3025590c2d1daa0c1f09b30c11c00d0c0fe2340bfacb4f0bfab2b30bf1fbec0be15d200bd38b9f0bb355150ba8a9e60b70e1e80b66943c0b5d6d290b56d81a0b4a5c000b32932f0b2d9dd90b2284d00afaed940af1588d0ae8e6460adb1bc30accf95f0acc9fe20a9cd3050a9570fa0a75aa570a6f545e0a51d1c7
  | 7, 3 => 0x14dd730214887efa146907d9145be6f1144ddb3d143441dc141f8fdd13eef65413ec0a3313e34d8013cfeb2813ce3c3e138eccc813525f60134ffb8f1345c7c51300569312ed65f812e220cf12a6ab24129e49aa1288b046123727b51231c29f122fef1111e861ff11d9279b11c9fc59119a20571194d57e1182c6e9118295c8115c587811514c77114bc14c113c00b61117f300110eb72b10f945ef10dd9bd910c79138109959ad10987933108cbea21065a98b105ccc45101e59b5101cf3100fe704c20fd8b3870fd7443b0fcf05c80fb172a50f8e768b0f70bc440f5e8c8c0f52f7e70f4801f60f4449ac0f29ba8b0ef2837c0ee9a55c0ed4fd100ece5ac7
  | 7, 4 => 0x1a0a201f1a0397ba19f944a419f1274919ed676819e4b47719dee4d419d6e25419ba77fe19a60036198257a319729319196926bf1957081119324a89191c88071904587318f4e10a18bc18ae18b4aa2b18b26e2218a8008518917f941873322d186b8f5c185ae16018570ad7180be6e417ec548417e17fa417d900ce17ce3e9517cdf58417bc20f0178afd721783d36c1769b970176707ad173d300d172babbb171bcf5d170706f51703f31a16bf2a3716b0e23816a13f0116a0d74d1684f77f168319a41682538b16697583161dea57161b6076161328e01603cda415c56983159b56a6159b4cde1585b98815845820158342ca155737d015303b8814e20fca
  | 7, 5 => 0x1fcef5c61fc1b3651facd7a31f904b671f8166861f25c4b81f0fd3db1eff32671ed603e91ecad99b1ec8cee61ec8714f1ebc9cbe1eb9c8591eb906901e9a33da1e99e7201e69adb71e4be8b81e2f7dc81e0807f01e056e4b1dfd14991df5c4f81dcde2e21dca328c1da3b7e81d9ebe2f1d7fe65b1d7597041d7550671d64beba1d1a31a91d134ea11d0c61251d0839f91ccbadaa1cb356241ca6c8251c9476741c54452b1c4478291c313daa1c0377111bfffcb71bf541bb1bf318101bdca4671bd07d241bb8628c1bb5557a1ba123781b9b06e31b8f4bc21b7ed3771b67bfdb1b5aa7ce1af080381adb9ef91ac426e21a939d131a7cb64b1a76b50e1a28899f
  | 7, 6 => 0x2579079a25613c15255eaa502549209625438452253426f5252ce78024ecb71b24bff09524b658dd24a4de902485e17f246a0b8a2457de7a242a74e023e95a4623e4b78223c9233623aa1339237b121b23715109236e414823602ca3231e048e2304dae022b12ef022b0f35f22670883225227cd224318f1222a6a2d22272e9b222383cc21f5914321f51c2d21cdfa6821c06e8b21ae4fdd2185dc3721701c682161cccc2156469b214d3e85213b82992125b1672118d8ca21148a43211250652109b4d6210940e420e5768320dc7ec920da045020cb0c8a20c2d72820b6d82820b14afe20814bc4204cfb9c202b40b2200848ee1ffbcd6c1ff8840e1ff253b4
  | 7, 7 => 0x2ab562032ab0e0152aa950482a97319a2a8f35402a7ffae22a71985b2a7096fe2a20277c29fa197129ebfa5729e3d32f29c9501129bfe79b29b4905c297cc0d4294b4036293c0fd52935e746292cb8d42919d83828f2496d28e4af2928e07b2128d62a6228c3a7c328b7dffc289b697328992b9b288c53202885da4d28708577286eb3dd2841347c283f1c4d283b0d952817f98f27f8177827c003a927bf8f0327bee5a627b47311279dd749278f7cf52773e4862748bb4a2736df0b2726dd4727183f2d26e2372a26d06c1026c65b7f26bb68d4269cb75626931444262615ab261b7d8625f87f7325f197ff25c5d19325c57f88259aed97258c71b6257d279f
  | 7, 8 => 0x3033c9c6303247ff302c87ea302a0ae32ff39f242ff00c9c2fd90f922fb4080e2fb342932fa9bd1b2fa75c792fa0d4092f33f4072f2664432eef37182eee210f2eed8aea2ee6a1a12ec9d9302eb1aa0b2ea3657f2ea15e5e2e8c28742e80ed852e80e4e22e46958b2e2cb24b2e1d68462e1add622e11824d2d9502332d930dd02d8a2b0a2d4ca52a2d0b08af2cf45da32ce283bc2cd48a3e2cbfb75d2ca651be2ca5acfa2ca409f32c60eef42c4612372bc1b1ad2bbc899e2b93415e2b7f1e142b6d142c2b55b7142b3e9fc02b351a482b343acd2b32ee6b2b32a9b92b3290202b18b8892b08aee72ada82fe2ada61fc2ad101ba2ad006ef2aca669f2abf74ef
  | 7, 9 => 0x353ffe893535d36d3532e67c352d7e57350939373502d30834dd061934d1c21a34d143a234bea71934b3dda734aeaf24348ee9a3346c53a43465f32b345c4899345c36853457b94234484942342d962b340e40b13403b3df339bda72338c9ad2338929b93382681d33725b2e335a9b0e333fecef333e7c0333102a5c33036e7132dfb21b32b7f3aa32b645a532ac8e8132a1551e32998b1f328aacd032887c6f327bd63e327951d132416ccd322f49853222b86c3217679231f3ad7631b860d7316e3c87313eddd230ec4ec230e763cc30dd2abe30da716d30d3ff1530c9794130c2219f30b5147d3092a0e2308ead5a307c57413059f8e13044f5a53037a380
  | 7, 10 => 0x3a7a6f103a6d9d903a6372fa3a57ddc13a46f6ad3a1fbb533a1c2db33a12271c3a046aa139f7320a39bb472c3979996d3977cb6c39737e13396aadc8393349ec3924d043391f6c3e390162f838f9f1d038f7929f38e99df938c12eb938bd80d83899b8e13893beba387cf532386f850c386b40d1380acf453805db1037f131a537e92e0f37dc1a36378a07dd3784d3f5376a4f69374100aa373c8f3c37223166371e8f0436fb12e036f1a5a336f10f7e36c0b59336936f6836817d763674c4ef36727dff366071743622fc1e3620a03035e7bfcb35d968a535b6dd3635ac22d8359ae37e3597574d35907712358f846f358231293574f6883564cd083548a1e8
  | 7, 11 => 0x3ef2c9303ef1fe203ee60e733ed70dae3ec4f5c93eb782c13e682fc53e51fe3b3e435d163e41d5433e4191e33e4085f23e354ada3e313e683e24e9a83e098a5f3e066e433df9cadc3def7ffc3de6cc3b3ddba7eb3dc8296e3da22b0c3d927cff3d71fd593d6f2a1f3d6b71c53d68e4823d51cce33d4d12c53d35d18c3d1bf2473d1bc8603ced2cc43ce427df3cdef75a3cc98e253ca233863c83af333c7ebbf73c7bdb083c771e663c73d4ee3c5fea2a3c5cd0913c08061b3bd23dc43bbb8b303b6671ed3b62a3043b58f2743b3c9a4d3b22fa393b0b4b273b02a7df3aefec363ae89a9b3ada7dae3ac692903ac40a993aa265f23aa0418d3a9deb413a891676
  | 7, 12 => 0x44b0b53e448b58424488eff6447e12ba4477af8f445d2992445383ff444bbacd44333198442669eb43ff470e43fb9b2c43f9671443f8662a43e12dec43cb05f943c11da543a70ae543a1de0c43858c5c437f917b4366279843546aa6434d0023432efcf842f9159c42ba4fb142ad945642a6c56a42a5c7fd429bb6704258c7cf424c735b423f8f0e42134c434206219041f7534641deef1b41cae48541bbd4fa4197cdb1417604ab40fdf0b840fd5c8940eb971d40eb068640e06b1a40b04b7940811af0405d22dc40587af640557fc2403aa2ec400633023ff414543fc6f07c3faa646c3f96f1e83f6527fd3f64b0643f633f803f02551f3efbbcfe3ef7982f
  | 7, 13 => 0x497e8ab749693c0a495faea74940b5f648ae4b2648a217de48a0c9da489e7dbe486b9cc54860daab485e935b485771654852601f4851f9d24833548e48240f18481bdd5b481091ad480895304804f0f947fbf96f47ef23c547c0936847a969a64798a98247989971479295b9478cd288477294e6476e0a9b473a6d92473088694710646846f3f1d646eb3efc46e4f07d46d9577146cfadf846b17d4546b099304697f60b4691d9b8469151e14686c907464aa4484646e00c462698db461df00c45bd00e645b5059c45a4de7d459ded53458f6e97457ce1024561370c455f94b34537953245256a4c4516de6e450d58f644efaef644e3171544d8eb5a44bf6ebc
  | 7, 14 => 0x4f1c75a54f0a1a614f09552f4f06e9054eea42664ee60e444ee201a54ed160d14ecb75194ebdb7684eb544c74e96e5c74e8e6f4a4e83672f4e4876704e31041e4e2ff7f04defa2b84dbcbe694da940f24d7c1ea04d595cf34d5415874d4aaa764d46f6c24d2885244d20604a4d121f5c4cfebf194ce47ce94ce2a00e4cd3f7294cb2d9fd4ca0b7c64c8b8f134c59db314c36b62c4c3196cf4c1021324bef9b8c4bafb81c4b9779ef4b5a26174b550f714b45bfcc4b36c4a04b2460544afcfe734adda6ee4acc8af24aaa954e4aa4504e4a97a0934a8e4a264a7975864a5fa1184a07ce4749f1948249e207c749c137dd49ba1bd749b6faac498aeb904988577f
  | 7, 15 => 0x54450db65431b23f542ddd1f5417a7dc5410031f5396465d5395b0f5538f338b538571565361c47f535def0f535d66b75359b3fb52fe543752f219fd52bf5a8352bc8da352afc25752996d67528577355270ec6c5247c3ba524746bc522c9c19522087b8520a8f8352084b2c51e1ba9751df53f851db4f1a51cea8ce51bce15f51bb968e515e990d515565325148472e512fe88d511c228a51004d2d50f8862250a3743350985a83508bf31550836d9850816807507c18da5073a0255062e442505729215047ce8950429db5503e3f22500d7a314ffb3acc4fc4320d4f961a4d4f8a3cb44f85907a4f84e4414f83d5dd4f5b7a724f5a6fd74f47ef4c4f230810
  | 7, 16 => 0x595870de5943b16558fc5c9c58d6963f58c2ef5958b5a95e58acce9758ac94e158a40ae15896b7bc5884b1ee5874c9ef586b8e7658612ef158543af7583b7423581980fa580cf40057db40a857b0cc4c57a282125778d0be574c8dd2574a3c07573423d1572e2ed25710d06857106ce8570607de56f51c3656d76f9056c33a9c56abf8c15695158656884bea5679d04356713ef9565e118d56590b9556468bb9563a36375637f9c7562fd87f5618d38c55eaa36555e7a0d655e3586255da2dc455d9162255cb81cb55b28f385593c9de558cd8445582580355733494553eb09b551ac6385514d8fb550f9dbf550d9549550243ad5496d325548cc5b554566bc6
  | 7, 17 => 0x5e449e335e3ee8a25e1f89135e0ae56f5e0044cb5dcbb89c5dac22065d995c535d6df2175d4631575d37922c5d2e1c305d068fe35d017f515cb8336e5cb2738c5c90af7e5c8704475c7c04cf5c5b81815c48e7545c4617e25c3bc1e55c2c90b25bef74535beebaa65be7e2d45bdb091e5b6d297d5b212d615b1b4a615b10def85afb41155afa021e5aef23a75aedf30a5aeb2e685adf0cc55adef2035a96d7c95a910ab55a757c235a6f97535a69bac65a656b815a64b4d15a5fdbb45a5f46385a55be6c5a4238f35a2919745a2687af5a24f22f5a1effc55a0603555a046b2659f1917d59e37c0159d8d2e559d88ff459bf3e1359adaf26599470e759716586
  | 7, 18 => 0x6354dce76348cae4633cbe4b6305ed416302ac7062e545a562d575d962bc2e5c62adb27b62a89ff7628c736e625bb74b62415fa3623567bb622d0e096205d88361e35eba61e2833e61bfce0461bad42a61ac1b6261a87c956194af82616d20b06142791d610981d060fba71a60e5b79460d6c195609ba710608f820d6088d7de607e89b7605c2bfe603fd012603482b5602bde886013f4555ffed7895ff7d54a5fef18d95fe54eea5fcd3a315faaa4325fa2262d5f87524e5f83829a5f712da75f6459b65f4c913f5f4a5e6d5f3dfddc5f3975ba5f32ed555f16df6a5f0fe0325f0d19ab5ee804db5ee0e9d25edf85f55ed1d7c75ebaaa545eb355125e88f3ec
  | 7, 19 => 0x68bee2ec68a3fc9b688509b668832f49686feb9a683ce1e368377a7467f8c41b67d807bb67d6a2c867d1992867d0bec567c3a345679e3ab8679c4559679b211f679472406793ee4667767087676e5419676ae4a96758fd15674b1edf6742a7d367412f306722e9246722ad0066c18c7966bb724e66af1a9a667cc29c6678e44966759eef6673126166704cbc664bccff6641c03f6640f86d6625159d6602e2d765e5a9e9658d8575656495ef655c4e5a6555e603655258d66539ae46652c7495650c780064dd6ca764d9641d64bf0da764a0ecf1649434126438425e640cd66f63ccaf2163b72ebb63ae7f0063a5592a639d7a816397fc72637ba8826376351f
  | 7, 20 => 0x6cd1684b6cca26066cc64b1c6cb455396c6b07056c453e1d6c322cc86c2278c76c195fe56bee9c076be1a7606bcc8d236bc738476bb38dc86bad69396ba70ca76b8cbb396b78b4ba6b58ac7e6b3d00db6b3a5b5e6b2864856afb3f026aefe1a56ae8dddb6ad963c86accd4e26ac103f16ac0491a6abefb056aab1d2a6aa9d6126a7bb2e16a4b76f66a4a0e886a161b4269f43b7669da458569cae70769c9e54d69c1909169be6e3d69bc6b2669afba88699d81266991695b69904ec96986998d697828dc69768c836974934769658e9969627b626956c7026951e5e66944a172693e0e7b6934310368ff83c268e6a22a68e6746468e057d568ddca6368c3f13e
  | 7, 21 => 0x71faf6d871ece1b871ebea7c71e3eefb71daa3c271b3836471afb552715a4b967127c7897124adf071155ac47114f9d670e8ab9670db175f70cd5ae470c1f59770be6121709a1b237084376f707dcbb8707543f1704e472a704a6590703978877038048270261a7b6fef05cc6fec830e6fd9346f6fca853e6fc727d96fc2e2136fba322f6fa458616f9d17036f658ee36f1fbb206f1f7e7a6f035f6f6ee798b26edb83966e9fdaee6e9840396e89117c6e6656486e2ca2d66e22d0096e09f0ed6df0fec26dc1dc046dc1cf2f6dbdca856d939a626d8dd8eb6d890c186d7663b46d72199c6d6196406d25116d6d0d50876cfba4ef6cee2f236cdf4af96cd332bc
  | 7, 22 => 0x76e3013076d0c1e376abcfae76a6eed2769ada32768fb0a376883f0f767a0851766a83c47669dadc765f42f5763e9c90763de20a761777c475e8794b75c014537579e848757828d875651cdf7563c62875619d9a755c77a1755497e57548f84f74f5d34074f44fdf74e4177e74ce106174cc570674c6a80d74898536747d87ae745ecf477445e3d37440dbf174391d8f74381a627419a07b7412504373ff5c9c73f750a373d2f70573c4e75773b7125c73b11193739605b47394312f73722950736b23c97367d916735d6ad2735d3d7c734c9f76733947597319db9a730b3a7572dc9b3e72d87a3472a64171729b2e07727f3775722f623071fe46de71fdaeeb
  | 7, 23 => 0x7d4b11047d4a419d7d2a18b97d28b80a7d15484b7cf70da37ca027e27c9f7e7c7c9266867c85f1297c2e85b57c1ebfe47c08c4527c024af17be529c17bde17317bd8a2127bac4d1a7b8acdea7b6ea85d7b594b057b2108ee7b103aa87afac6a87acc1eb87ac9b1e87ac3e1087aade3e47aa7c1fd7aa4be5f7a5ac6337a5120837a451b037a2269da79eb1b2979d5350479bcff0679b74c7a797b37ee79732626793ef930792de5327928a430790cff8978db4aa878d8d13c78c0438978a90b4b789e7b0c789d0a56788c2ff5786ee84478651067785ddb127846c68b78101b4377dbdffd773d6e78772d50a8771e7005771e382076fe0e0e76fbf0b876efe9c5
  | 7, 24 => 0x83b377ea83b31a7d8394a9d48387f403838594c78369a80983665084834bdbd48340d94b833c7e9483324e8f8315c73283079e2782f3bceb82c9e5be82b0af5c828ac9e3826bebfa8243fbff823301eb81f9b0d7819c32b2819b4b0881975c2381957b3581578c9481573a69813e6f728128f3f38114214f80de33ee80d3e75480c5473880b8c97c809d3ff5809566178077f719806943d1803a8c8f8032d8128023194e7ff196777fd996ed7fb1a60d7f8349fe7f6c93bd7f4a638f7f348d087f2d59fd7f2ae24b7f295a5c7f1dbf9e7f18940b7ec9c7b37eb814087e9f37be7e9e811e7e4c27237e1b01e17df47ec27dec58af7de5e2f37dc7732a7daf3cfa
  | 7, 25 => 0x89bf68078998ffc98997b88789934ba9897d0b8e895d1ba78952d79489469bc48945ac3a8941ba96893198eb89148cd3890bfb0b88ddb23a88c3bb4f88920c86888486d18875e2ba8869664f885bec338856635b8833f5518820d24187d4a50f87c93d7087b698fb87886c4b87693cd587614ac6874f8de9874d5494874a584a86eeafff86bae93986b04920868b04e4865fd91e865f7def864f2f86864345b385fefde185ca9cb485b33c3885b1d8b385940efa85721f6a85646c2b8549cd208521cc8f85061c8184f3169584eb872d84bc8fc684b77d6d84a52c198453f5e7844d6dd98428a1a984224d3684135e9583facee083e4530483e19bc583cbd3c0
  | 7, 26 => 0x8e5c4e468e4b49138e3915568e3270a98e26e5f78e032ec18dda56398db72a9c8d8accb88d8425078d7bbbdb8d7869e68d4289378d3ca74e8d0a84aa8ce6acb38ccad26d8cbc091e8cbb13f68cb996418cb5433f8ca31e078c7b7f7b8c5fd6378c5216ac8c488a708c2a30e88c040a918c03c8b18be58ad68bd8adc78bd84a478bd6858c8bd60d088bac2b128ba1dbf28b9aefbc8b90331e8b6a2f168b59fba28b55b5f88b3b80918b34a47b8b2d69678b277e8b8addff2e8ac1d3288ab280c48aa2abe88a9de2f18a7a9db88a7535398a551ed88a3b11f38a32fdbe8a22a43e8a201d6f89f3be1789dea0d689dd480289dcda8889d77b1e89c7447a89c21aea
  | 7, 27 => 0x9442dd5f9437159c93d56e6b938b73e29380534b9366d4d39353153f934ff48a9340ec7093384e8a92fb6e8992e7667292e53e3792ddd80692dc81ee9274f295925aa1b392427637923619c092321aa091ff6f8b91fddc5f91f26bdb91d7069f91b813ea919509529180cfe5917a50eb91710276911fadd99113a6ad910a122a90f2c9a690ccfe8890afc03390943691908305449076eb63906c05739061903f8ff893d18ff3586c8ff0a8ab8fedd4588facd3798faa2cc78fa4fb548f98755c8f8b65ae8f6f46a38f58e8148f533e868f3d59828f2d48e08f2723978f042eb78ef1cae28eef66838ee86b698ed3aa658ec7b0ec8ec351418e6a85208e630283
  | 7, 28 => 0x97d1cea797c4975d97b291b397956ff49791bdef9781008d977abe1e9773f442974a5a399747c874970f84cc9709d55196fce5c696d72ef996d0132196ae3f2d967edfc8967c8c2e9677bd2a965c9589964ecda7964d688c964c72dd96305e10962b57129619386496134b2695ff77d895feb81b95decefc95dd264195cf62b695cc8b0495c7433b95c31af8957c05e6957a4427956ad32895645b489556175c95522fc3954d6df6954c91e4954a07bc953a6712952f9fbe952591739524095d952250039520dbfe951eb3b894ffe11f94f20c5594e8795694c484a094bfb2a994b8dcd4949a11839492ddb29487229194726a869466b5f394603ffe944b5ff9
  | 7, 29 => 0x9c8ac0209c5e759b9c4060a49c3461a49c32c2089c31e4e49c2639cd9c0945a09c029e899bea9eb89bda45ea9bab3d6d9ba8ca2e9ba41fbb9b9703f59b8969d89b7956e89b751e6d9b65def89b5baa0a9b52b2589b3429579b2a611f9b27740c9b1514779b0132a19ad9e68b9abae1599a67f3379a5e5fd59a56ee569a538d659a4a75169a4707359a31aaa69a1dc36299f1845d99b7a33f9972845b99542108995097ba9944d26b9937be1a9929f7319914f27f990ffb6b98f5fe4c98f04ae198c6cc9598a6ec689897bb25987f2aae98755bda986e80b79850b2c2984429e79839f57d9832fbc79811ba83981060a6980f33cf97f411f197d96b0b97d861f8
  | 7, 30 => 0xa27497a3a26fa34ca26b8c33a24ca910a241a4fda22151bea21667e8a20c5869a1e53f60a1c3824ea1c22db6a1b636a0a1b60c82a19ac5dda18b31eea139947fa1146739a0eca533a0e18795a0a63845a0a58af5a093d74aa0855b69a072054ba06bbb55a06a0ba9a05b89aba04acc1ea03a73baa01eb416a00de0059f7f2c7f9f2debc79f1dec7a9f0592b79f03d0f89eede8199eddf8a19ea023f69e91afe89e896df09e6f30de9e68ddc59e672afb9e5912e49e56811f9e33d4ec9e2dbe589e05ebda9e04d2e49deb9d439dcf7e389da9a9399d8972a69d6869949d3df8079d2bd9599d14bd429cee05e09ce4fca09cd5fbe69ca61f269ca607d99c8e5d68
  | 7, 31 => 0xa82101fba7de7870a7dcea2da7db6d6fa78974f5a7752a14a76e1ed0a76cd643a76b4f4da7630b66a75d1072a73369e3a721479da71603c1a7153f15a70aed3fa6ff0d79a6b0199ca6a8e286a697cd48a6964205a67792b1a632cacda6326c2ba6304a8da5f1ecc4a5d302cca5bb71b5a5b088f5a5ae4bb6a58cf1bca57de989a57dc04fa5773f25a54714f0a54213c6a50155e6a4d35194a4c25faea4a067c7a49ea148a497a2f7a48abf72a4626ff5a451de7ea44994bba3f3bc78a3db5ae4a3d38329a3b74bbea3a86329a39c9fa5a381a8eba375a935a3731f65a33c0575a33be304a333f748a32d150fa317fe4ba2f4105ba2da248ba2cb45e7a2b50c6d
  | 7, 32 => 0xaeacd1bbaea90596ae7c8ff5ae7a07f8ae49084eae47d200ae45eeb5ae448bcfae0bcf42adf473f8addc392fadd89541add3218cadb0dd5dada685f3ad9e7681ad74bff1ad444677ad22087dad1760b6ad0c5bd1ad09eef0acebc603acd6670daccfe86cacbdc9beac8550d0ac7a8dfcac0970d1ac08012babf9e0bdabe1faf9abd387e8ab5fb83fab4af440ab3fc371ab277858ab17e77bab0b474daaadf602aa9df40aaa97029caa82d705aa6baa8baa687f22aa61b361aa4f8b80a9e57dcaa9abf4dda99fc019a9925c3da9851227a9536d8da938cf61a9208db7a917ebcda8d0e661a8ca7341a872668da84a90f6a84315e6a82ed5cca8255610a8251adb
  | 7, 33 => 0xb3a27437b3842a74b3686ebfb35f22cfb34fb490b34d471eb345a3a5b3353d15b320141eb313de72b2a1789eb28cc84eb27d87b3b275c1e6b274a0a9b26a3914b221b11eb21cccbcb2121efcb1e9f931b1d723d4b1b90588b1a60c98b1918fb0b18896bbb1838f47b177d426b16daea2b1680541b1514e89b14b4412b0df3a84b0dcbed4b0c810ccb0bf5608b09a7092b08e6291b086c2b3b08687b5b0772feeb0742a79b03e1077b03b1c5fb026e9fab0154818b00c731faffbd78daffa5471afd81807afd5efccafd59b76afa392a4af957413af88ed45af8455b4af81c9c5af78aea8af6a54ceaf552038af3327ccaf2bc6ccaf2022c0af074d20aee9412b
  | 7, 34 => 0xb91f90c3b91232bfb9114bf3b8ebcfe3b8d3c4d2b8cc0d4fb8acffccb8a2641cb89bc33ab8997bc3b893b11fb88ec8b7b87a7005b86683b3b8388016b802dc33b7fafb32b7dd1192b7c51bbdb7bc432ab791c31db791368db7794bf6b7570902b749d50ab73c8f19b72f4b60b6fea666b6e2d1dcb6e02c80b6bfb898b6b24b4fb6af85aab6967739b6837379b6632867b63e8ff7b6358400b62da85bb60754e6b5e1844eb5c668b8b5ba85f3b5902909b58b1f69b5784485b5636fb9b53b688ab5312130b528e0d8b5151766b4fab571b4f8b10bb4ddd1dfb4d3a14db4ae3bd5b484ec52b4826f84b4659c05b4265a72b4122ae2b3fa7eaeb3f5375cb3d1d119
  | 7, 35 => 0xbe76a2b3be4929dbbdfcbc5bbdef28d6bdbed188bdb59ca2bdb23caebd8b3346bd5c6ceabd189bfabd16353ebcf80b4bbcf03cf9bce0ee17bc885194bc7607b4bc689002bc5e90babc1d1430bc16551fbc0e880fbbf2c6b6bbe6e79bbbdaac58bbd8b0d5bbcd479fbbbb2494bbabd414bbaadf54bb49c479bb37a523bb35131dbb27b67dbb2415dcbb067030bae2b179bad421dfbad3f0c3bacdc140bac6d6c8babaebcfbab2e752baac00b6ba5539c2ba47a138ba4714d6ba39fcc9ba2fc850ba1aaad3ba042ecbb9fb3ed2b9f8d31ab9f8020cb9dd9279b9ca7d3ab9baf3f4b9aff4dbb9a1b450b985498cb978f1bfb96455b7b93a9098b9238bb6b920dd7c
  | 7, 36 => 0xc38bd864c3818eddc368bb42c3665b6ac356ce49c339f945c3101f35c2f3dd45c2eec356c29ab5b4c298d698c26e9b1ec23da4f7c22b236ac2290d86c203fcd6c1fdb18ec1fd94bec1ce592cc1b1df49c18ac36bc182f155c180557dc16eae9ec158b17ac14d8895c145cffbc1438dfbc11a504dc11499b9c10c93d2c10c1b3bc10adb92c10593c9c1009540c0ff57c4c0df4715c0dd1e2fc0c3705dc0a7fd53c08bbe84c08a7c9fc06ec367c069b951c062bd7dc0324461c02871dec00aaad9bfdb0e57bfdab30ebfc70d9dbfb0bb14bf8928b0bf851e63bf7924a8bf6a8947bf1f539ebf1361a9bf12365abf0cc1abbed1f422bea58f36be937088be7b7bd8
  | 7, 37 => 0xc87a937dc86aea85c861da35c860298ac85246a6c81824b5c8144c74c8122111c8084020c80802e0c8002be9c7eb7b10c7e93d08c7e4a5b2c7b58e37c75da8f3c75c52b8c758fffbc72a8082c7293beec722c4afc7049024c6fe3e7cc6d9a3e1c6c15cbbc6af14d6c69ee3fec69e7be3c673f56fc66c1ee5c65854a2c6478a4cc62abf24c61b1e54c5f87b2fc5d82793c5bbbdecc5a6a101c5825014c57fd30dc5724cb7c55adcc7c5477277c53eb494c53b428bc532c1fdc52e1fb3c4f17c22c4e571b1c4dff209c4cf2a05c4775350c476406ac43bc065c406c3f6c3f04a81c3e5b604c3dec693c3d46081c3cc0c16c3c143e6c3b875f4c3aa5cb7c39b87c4
  | 7, 38 => 0xccc52a17ccaf2f41cc99ac06cc930831cc6ea15ecc5e9a47cc42fc48cc32d0cfcc32a41fcc2a050dcc1d501fcc0b3171cb9f0c58cb957383cb914436cb7d8f0bcb7d4e04cb7c3922cb676701cb5012d4cb14503ccafc3a61cae7dc61cac188fccac05273caae28b9caa503a0ca9ce0aaca95a80cca705814ca58af00ca546425ca537f57ca1df4bbca11e51bc9fb10a3c9ec4a4ec9ea2d62c9e8e892c9c45eccc9b056b5c980ba33c9791836c966dd57c93a47e5c93615f1c932e57dc928a34fc912b581c900893ec8fd7c87c8f8b2c0c8f6461cc8e7f68ac8e2cba9c8da031cc8c8794ec8c4803ec8b2c17ac899da57c885a4f9c8833829c8821c3bc87c4895
  | 7, 39 => 0xd31e59f0d2fbb24bd2f274dfd2d4b27bd2a6e32cd2975b97d28c47b6d2598addd2479fc0d242598fd22df939d2283e1ed227a095d21d77dcd207a687d205d566d1f4f67fd1f47756d1e96afbd1d4b423d1c41535d1bac628d1967357d191ccf1d16ca0bed130e37ad11c0b79d10ff778d10eeb0ed0d31777d0cfa936d0b92cb0d087cb4dd06f0e94d01d5aded008a737d00843b7cff609b7cfed907acf73c5f6cf601d72cf0ee494cf0b150dcef74cf6cee27a34cee2179ccea83e58ce87419dce6b659dce5b4dccce5aae32ce4ad0efce07748ecdfbffc3cdefb0f9cddbad98cdd100f8cd6d5593cd5ded52cd52d7cdcd2585cccd18a10acd0c0746ccffafb3
  | 7, 40 => 0xd808765ed7f5b952d7f219efd7caf959d7ad4458d7a0e62ad7899138d73d32fed734ab98d71e836ad71460e3d6e7a459d6e2b88bd6de9e40d69eb6ddd698d3ddd6827ea1d64732f5d638ad4fd632e366d631ba0ed62f68fbd61a4d78d5eb2864d5e6dcbdd5cf0959d5cc8919d57fac65d57f7a4cd57be9eed5552c44d5348835d52c7513d5220327d51f7162d50ef428d5025119d4f171c4d4e7262dd4dfb9a3d4b508f8d4847d5bd43a869fd41890d1d4144138d40806fed3fcff7dd3f88ffed3e45aa5d3d3e2c2d3cbe778d3c51035d3ab9947d3a8e0f7d3a57e94d39eec29d39cc05ad388e184d36d52f2d36c2b26d35d4250d3571d07d338bdb8d3370e3d
  | 7, 41 => 0xdd076004dd06e3d7dcf66048dcf61870dce8df5adcc5e0e2dcbab869dc8da6cedc79da45dc6bdf6adc515254dc46d9ccdc15be7adc0b8b92dbff3966dbfb4742dba90328dba0175fdb94eee6db92fb56db35421cdb2ea4a2db27b5cbdb24685edaf1b18fdae3d806dad3c4a1dacbece6dabcacbbdaa45531da9ae02bda803c01da6a175ada61dd2cda5196cada4f6143da45c6e8da40191ed9faecd0d9fa4268d9e0ee8ed9c9159dd9c6cb2fd9bc721ed98f9349d984ba31d95bb36bd95402cdd93d87e6d9027bc7d8e17f45d8c624d8d8c3bfbfd8b7b395d8721ea9d8647d04d85670a3d8513566d848ff2fd83e9696d82ac424d80f767ed80e38fad80bf947
  | 7, 42 => 0xe38f2d78e37f5dabe37cbfd9e3764d97e371f8d8e3412cc1e3247725e3245969e31177c2e3106e12e30df211e2f59de5e2d452cfe2d0f16ee2c0314fe27552aee2708452e26d9beee25821fce244b55ee23a18e3e22ca416e221226ae1fbab7ae1fa81cde1f74cd8e1c1c407e197c5cbe14d2e2fe13c781ce0e0bbd7e0d36f7fe0b0c46fe0addcd6e057fc0ce02e78d6e01d51f1dffb16f0dfefc40fdfec8c63dfd87e95dfd0a4c9dfb96348df99d6a4df96d62fdf85cadedf138139deec8b08dee4c313ded6a0eedea768b3de8a8201de83f433de8035ecde786353de53bb01de49630fde41b497de3f5106ddfa236fddf8560cddde2f58dd95649fdd7ca3d1
  | 7, 43 => 0xe923da2be915f6bce9060583e8cb42f1e8bab8e2e8adb9a5e8a202a5e89b9af7e881f5cbe85a7ff3e847af82e843adcfe818f2fae803d04be7f8b192e7deeac6e7baf5ffe74840b9e7464db5e73c7e08e731742de7311744e72b167be7253829e714f839e6ed781be6e91886e6b6f618e6ab4e2be67043e3e645392be63e8d6de638b0efe6334511e626c786e6036716e5f93c5de5f37bbee5f2c308e5c34f03e5b41e25e59d96b3e58fee2be58377c9e56e18dee5465ba0e542f83be541dd61e5419b8be53ca5cfe505edd6e502a835e4d4507ee4c791c3e4a7316be4a63fcce4a07e89e46f7636e46b7003e4386609e42d1ab6e42ad462e3f2b4c2e3e8001f
  | 7, 44 => 0xede76e22eddbee4deda5e1e9ed7b3b92ed2d3eceed27dc13ed26731fed25ffc0ed105b43ed0525e3ecf958ccecf6989eece05157eccab992ec99ef6dec8aed36ec6e369fec55144bec489e51ec41d777ec309f4aec20b13cec1d97a3ec15bfe8ec000843ebe30bfdebd032e7ebcd9563ebc18333ebaed3bfeb9e1ad9eb9e1840eb9304d6eb84c763eb7e1f2aeb7a28aeeb776309eb68a858eb676dd0eb650627eb5bbcf8eb584f55eb406b8feb1d37caead8cca8eac36ef1eaa78c21ea5d0618ea51b237ea2c176dea18a4d3ea15c9b5e9f1eafae9e08265e9a59219e9840b59e97494e8e964c3aee962a6e3e94bd022e93d90ece93b0ce9e935373ae928e2c0
  | 7, 45 => 0xf3733036f37209e4f36f07c6f36d6c95f367d1f7f32a4c71f3201a90f311073af30b8800f308e7daf2d7cacef280ddebf27d7a01f27b317ef25261f5f21bf636f21b1b9ef205c88bf1784439f170600af153a027f136cbbdf1167821f100029ef0f73096f0e4d49bf0d31038f0c49457f0baa415f0ba83bff0b66f51f0a4ef4bf09b91cef0799319f071128bf04f03a7f04df3e5f047ce9cf041e202f02d76b9f0296f4defc36d4fefbc7647efaeb364efa2a6e3ef95be8def82c92eef7c4fd9ef57b8faef3e65bdef335fc1ef2c4c96eee8ad45eecb6a32eeb4623aeea663e9eea09446ee91d2c2ee6991afee587cc0ee12c54dee062d9aee04b134edf00c4c
  | 7, 46 => 0xf93a5051f92dd199f914bcf6f8b827e0f874971ff8723a16f8677c43f853b5c3f848f742f821a1bdf81aa65df7f28f48f7c46fa3f7c43d1bf7b1d95df7a3d856f79cbb55f78e3e05f782419cf7813a1af7717167f768559bf75ba0adf73f81a2f736787df6fb34a4f6f4ac3ff6f4507cf6f300c9f6da13f8f6a9cb55f68e4a3df660409df65218f3f642186cf635a2a4f604e2f5f5ed84a4f5ece40cf5e22dacf5dbf51af5d47131f5b4f1e4f58b4dbcf5471d38f535e655f517e2e5f4d2a7daf4c930adf4c296b8f4b893baf4b303e2f4a423e9f49f418ef48e01d5f4668ff9f44cfbc2f4211c37f41c0488f4081177f3ee0630f3caa704f3a8a818f3a1f4fe
  | 7, 47 => 0xffaa18f5ff945926ff57afedff48690dff46578cfef2921bfedd3cb7fed0aa09fe971ab2fe7e7e7afe770e46fe6d91adfe69f639fe236c5afdf0164bfdeaed64fdb3f8dffdaefc54fd9d02e8fd90ee05fd6ada13fd676c26fd3ce5b2fd139ba0fd1304b1fcfad091fcf71076fcecae0dfcc3aa8ffc8bca0cfc258652fc20dd5afbf469bdfbdae3c7fbce720afbc7ad2efbc1bc8dfbadfa39fba57992fba0a2cafb8746a9fb665942fb5bab6cfb208967facfb439fac76b08fab0dfb1fa9321d7fa6aefcffa56b6befa4e962dfa25ad8bfa197e79fa0187f4f9fa9f5cf9f779d9f9c5922bf9c44b15f9a363a4f98d80d1f964d1c6f9611aa0f9554771f93f30af
  | 7, 48 => 0xffff0634ffe565dbffdba5c4ffdb729fffc4e429ffbe385cffb3f673
  | 8, 0 => 0x147387c8144456111439cce4134220d9133606d9131d3b5412fd05a512d88d1712b5374512a036a6126f593f126ac74e122bc8a911f546a611c9fc5911b6e00f11afac1a116093e11106cdc710eee49c10bcd6ce10af5719109989db108a8de8106602d20f970d4b0ecd7e060e9187990e62c7b30db3a33c0d4c5b2b0d359d660cc838990c5bdf350bedd9ed0b8daa5b0b15b6280aeb16150a9f6c0309efeca50907828d08cb2a350820a78307f908f707f0d02407e6419707a3890607852a5a0769545207540f0806d33f7406940e5505c078cc05a02dba0544cdf604be9b5d0402104d03e572760346c6ec02ded44202c7e1c6020fff7e01c0cf2f0132a60a
  | 8, 1 => 0x2b5379482b384c952ad2a9b42a9cb8fe2a5066c52a339e292990644b292e66d9292c0d9728a5bcb427a4a9782639e6112492319723d4986c2358f6eb22e094e22238b79e2232fccd2205790021d460ea21a9023c212e1271212bd5322085ba6f204508b5200848ee1feab86f1f96edc61f505e561f28e87e1eb180c41dbf2e791da0f8bb1d22f2e51c8d2d2f1c1160c61c02e4e51ad3e37a1a52295d1a51558f1a4426601a3039c419e4b47719b15e6819959b0d196926bf194eea6e1917953718ed5c0818b98c20189246be186b8f5c1803566017c02815178028051773f9151742223f1741648716c885cc169f5cd9167ebc1d14f312d414c25be7147be17a
  | 8, 2 => 0x46cd9c504691d9b845d1eda14541e848452de031452bb7f6440fed9243cfd02243cb072843a4cbbe438a0115436b49e542ed440f42a809fe414c634940f62fdf409e34a43fd242ec3f521ef63e0800243da3a9703da141243d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cc117773c8ae61d3c79d3023c05e1c63b8834553b6b92a33aa5adab3a9cdd1a3a97ffb83889bf72386dc6753860df7e382614fb36209e1535e8537e35db239335a833393578c84e34bca48e33c0c900335a9b0e3354954532db8bcc3265f79931b30d7c315f0dca30a6803d30797d6f3069bd2d2f1583e82ee5f83b2dbb214e2d6782ad2ceb381e2c33b3742b7a0cc6
  | 8, 3 => 0x5dfdbd4f5db7a25f5c6c86d75bf8a09c5b1760205a9a33625a910ab55a4482815a24f22f595bb8d458652e3d57c4634856cff38d56a65876567057c4562852a055fdc57d555e780a552f3dc75514da2a54bb116253fc1e2653e3298153d94335533d435d5325690852d41b9452c6dafb52b2351452652dd551bfab7251a2f1b5516466395123e01950ba5f8b50a840dd509f8ca3509cfade5046c4424fed6a864fc5f4ae4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34e793bc74def43ed4dcff4e94d2e4be94cae6cf64c8d80f44c50a0f34be20cd84b8b4c2a4b0d46544a93910d4a0c99e049d837ae4937a4af48be36e948a30f48470ecdb246d95771
  | 8, 4 => 0x75b7bbb0759045d87584e273749a204b745985b37414985b739f2b3972f58c2c7278be2071cfa26f71801e4470e422b07082196870227bd66fef2b266f36b6b86f321f156ee55b736ea16f056e3ca8b56d42739e6d16df326ce0bd3b6bf2d3266be3cd786bbf6b7e6b3d020a6af4746f6aeac5db6ad542766a314b076a0e5a806999900369904ec9690b818468f8c50e6874221a685bd80f67a3692b679e3ab867360e8c6716b47367108e526640f86d65962e4f655e0be1655be55d64bb1a686438425e63ff7f4763e020e463d8096f630363cc62a89ff761b0ce8d619f6a456131850560c081b760965ffb604bbc7e60364b425fecffb25ebd6c475e4e7aea
  | 8, 5 => 0x8911bc2488f2ca4188c8f86088c3fb858875e2ba87abe57287a846248726336286bb2776867440dc861a5c8185cf5b4385b3ccb185a3bc0f859d96c685823cea857f377784d2c17584013fe783b31a7d836a9b7e83199136824f20f6824ebd7681a2fbbd816c4ed881555e538129707a8128f3f38124f5e781127705804dee4d80067e947f1e4fa97ed5e67c7e67abc27e2a903d7dd7bdf57dc3c7c37d57e2b57c40e7c27c1b05047bdc910e7b901b097b7c8fb07b592f407b4367897af98ef17ac297f57a98c0657a5ac6337a51c3047a076bf279fc07f67985c0977937382478e4f5a278d7caf178ba6f2e76e1ad9c76b73a477673e45e7663a7c6764d3db5
  | 8, 6 => 0x9f36c9de9e9b8e0a9df24a1a9de491ff9ddb52d89dd97e959dc6e8679dc0a26d9d3b975e9cf9c3bc9cee05e09c6b500d9c26fc249bed4a379bca85189ba44aeb9b87d20b9b4c7f429b0132a19a8d182a99f9d8c3999e3acc9982f7c798fd6fd798a7fe43979476b8977c745d960bbbd995f9626495b97c5095a70165958aec45956af0e495546bd0948431fc9406f9df93a06ffc93080b4c92e1305c92a93537928a0576923c767591ffdd07917f8e9791505196903af60b8f9730f68f95124e8f0252678ea1b5b78e349d828e3118c78dbf9f568d4f66ca8d29a2818ca877188c8c40a78c5ba5cf8c53b6888b9a7c8c8ac1d3288a713de38969c355895dd9a1
  | 8, 7 => 0xb9a45e1db981579cb96d0978b96ac126b9653685b93140c9b806c79fb800f691b7f96484b7acf0edb750509fb6b375dab5f481dbb5e0fc76b51da5ecb41a71fab3ef6d88b19e29acb0bd8805b0b06ff8b0316723afe37ca7af5a155faf1d0a4eaf0a244eae6ff2a8ae08364cadacd301ad1f9a1cacd99b96aba98afbaba7945fab8e1314ab7128a0ab2b8525aa70fe3da92e1f67a8fdcabba8f48ae1a8dc75baa888922ba7de7870a7787976a7420870a70cc526a6ea9da8a64e8b36a61c3eeda5ef21d7a5c5513da57263d1a54e664ba549f6c7a52b97c7a4c9dd97a451de4ea3d3d878a3bebdf8a203df1fa185d949a184c90da156df12a05927dda022680c
  | 8, 8 => 0xcf7791e2cf54f589cedaf033ceb7c1d8ce63f497ce16f6e3cddc3d11cdc54d36cd9702facca5cfb7cb884e68cb78c448cb41d630cad7f953cab0ad57ca965058ca5896e9ca32ce43ca1e5d15ca146f43c9ad816cc972257ac92fe007c9123a57c88323f1c7fd48dcc77d5d96c753aa54c74aa3c2c6579413c638f60bc5af49adc58557c3c5547d17c5164b1ec41fa15ac3827a75c2157f87c1ad5ec7c18ac36bc1522335c11b76cfc09467eac08ae272c088584ac060a091c026c9e4c02126d4c016ba9bbfeb7902bfa320febf75efa6be769f18bdb79b24bd90d5bfbd541193bd15572dbae239e0ba7a062eba53eca2ba427f45ba322c81b9fc0058b9c192a0
  | 8, 9 => 0xeb406b8feacf38b1eac36ef1ea36d74ae9877a69e95ac8b5e8a9e5dbe6c3db03e6a45857e6918e0be62388c3e5685c65e5563db7e4ee680be4e004dee45de151e3cc9162e3a3bb46e337d007e2a072a0e286305de27df1c3e1f09bdde1edd638e0b0bd65df1b03fdde2570bcddf5fcc6ddb2f137dc06615adbe0235adb7c6105db747efcdae1e332dab6ff36da5e734eda067d68da025fd3d99ad6ebd992242bd916e5cfd7cf11d9d7c3a15ed753c3f4d69e5019d5be2d13d58f793dd5053b33d48d31c6d45050ead4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d271ba71d23eabb7d118e234d111535ad0bc3a17d0926277d0145ca1
  | 8, 10 => 0xff89d50dff652815ff257e59ff123350fee73185fe5a0e72fe09dc14fdf7bd66fddc089cfcd4c3e5fc4e4806fc453af5fb8cf931fb1f7172fabb6945fab21684fa359d84f9d0f0ddf98cef47f8037aa5f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef6b22f67f6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4da989ff4c886ecf4643038f452118af43dcd05f42e45c1f3c7c4c5f29f8f19f29bf981f26d989ff2084b3af1dccc71f179c596f0715766efb5a3deef2e9b0feeca28f2eeb98278ee18b783edacebaced6973f8ed070007ed03ec8bece124ddecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebebe13684eb7d2b56eb5881ba
  | 8, 11 => 0xff9fd6b2
  | 9, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa42346309437159c8ff96af68302b3d677cbd18269904ec944efaef63d084ce73ba453601957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x101400808000002c2010280055400123000032a01024600c5460c9401003b08282c82200710c9500c54000030282a00605c84645540100390c0a0a802003158841500400ec2020b2008000046455400c0800c420a801828011805412302eca080b20a801d8104161010000082a0003181001054000e302e420a0b200801d9100161050031ac420a802000000000000003e420a8001c801d94001640500000000000000200105059003020000000000002000000000001b9082a00032000010005905302
  | 1 => 0xa021a40400414c5410c00006c8aa80180000000180e202003008a90a6000000000018414000018a03101000c545081300000008001c404000011431480800c021a031800000002812205000000000000a00001000488080062804031800019440402300003008a98a6000040016414c000080228011810011805900300003108a98a60000000164008080020880051800001540012300000aa2a20060400001054008080062a886498000000054122050020a800146000000100018814008c02a031800018532406300
  | 2 => 0x2000b2026040065105028c00000028a801010000a0381230000230408806000046149314c00000002a09101000004500220200000010244040000105038808000022840902800000081220500000070244040000140314808000c8a8091800018c45406300003008280c600000005400881400c420a801800000040041202000008000c4040065109008c0000ca20a0118000000018122050000c070246000010440048c000000082201028018031412300000000000c2040045540314c00000c82c86980001804140e300
  | 3 => 0x2a2004040060105028c0000c420a821800018043412300000008a8044040000041100808008c1aa4298000180454063000000082a084040000000048408008282c8018000181315003000020a82200600006010d028c00000020002101000c50080a3000000082804404000010d43080800629920318000000400022020000c05024600000010002881400002028010280000414062020031a82a00600000014041480800000280910100100450063020023064a0060000000000000080000210801028018042412300
  | 4 => 0x292a018a600000000604880800002088010100015038123000021a8a1926000000002038808008000c0718100000059002050000082a0840a0040114018c000000188091010000043100202000320b20a600000001501881400a2a8086980001000590130000000628044040031402048c0000ca80409181000c540006300000008a00440a0031514324c00006c90a09180000005210520500300828246000015454048c00000020a80102800004004020200034a018a600000010d0088080000004031010000045041202
  | 5 => 0x100c40a00404c5400c00008c102071800000050109205000040301c600004000e048c08006c8a80918000055150023000002a0a00c6000000114304808006498a09180000c5354123000018a80014600000010504880800629aa011800000002806205003108280c6000015454400c00000022a03102801180080630000000a020840a0036454008c00008c82c40980000c5058c930000232628046000062105038c00008c004071800001501812300000000300440400001000488140000080031028014d50105300
  | 6 => 0xa020a40a00460d5204c0000c420a09180000c50590030000230010246000006416404c00000d2284098000019058c5300002300a82460000000c54008080062a0009180001180080a300000000a80c4040046454008c00000aa000918100000050062020030a6080c6000041416410c0000c6a0a6498000118254413000002a05024600000010d400808000a98a09180001182040630000192a018a600000004002881400a2a88649800000001802205000000301440a0000114214814008000c09181001054100e300
  | 7 => 0x620044040046140314c0800c01aa4298000000150122050029aa420a6000000806048c00008c02a03182801944340230000000a010a40a0006900018c08002098a20180000d921402300002080b20a60000414c5400c00002002c209800011545006300001b2208146000041504028c00002082c20180000d805406300002028000c604000080e048c00008c98a80180000020180a300000348001c604000000a008814006a98a011800000010012205002028001c6040016500100c00000020a20102800020280e300
  | 8 => 0x200030146000031406048c000062a8082980000000080a205002000501c6000050540314c0000001826010100000434062020022a8a004600000001404881400ca10209180000c93140230000004050246000036441048c0000c6a0a8218000000000121050030282a006000031406028c00008aa00201800001905909300000008a08040a0045500100c08008c8aa8018000194314023000018aa021260000001401248140062a80649800000035500202002000301c6000046016400c08002aa00091810010045002300
  | 9 => 0x18aa22126000062105008c00000d20003180000004340e20200000629884040052140414c00006a98a09180000c502812300000348001c6000046085400c00008c280629800001a50109300000000b18a400006150d018c000000208801028018031406300000008600c40400000c440080800caa002018000101059003020002a0a0246000000114024814006c88220180000003540620500200030246000040500018c0000c029262980000d92150030000034a020a60000600d5410c00008001c09180001014000e300
  | 10 => 0x280840400464c5048c0000caa00091800001a5010d30000034800146000062105314c0000c021203180000c5450023000000c0501c600000014440080800002282490280181314023000020a820046000046081008c0000c021207180000003141220200208a020a6000060115324c00000022802901000c5510813000020a8000c6000000000008408008c98a051800000043412202000006281c40400600c5028c00002088007180001054000e300001320b20a60000324c5400c00008001409180001014000a300
  | 11 => 0x420a00000c50188000000000820810000045002200000000020a2040000095008800000002a091000000003812200000000502440000001094008000000004071000000005885200000008002440000000c901880000001aa091000000045006200000006a88040000000140488000000028031000000041504200000000b2084000000104008800000008001100000004000e200000008a1024000000000400408000028086900000000080a2000000020a0040400000004004140000000070810010105900300
  | 12 => 0xa019240000000020188000000000408828000000041105000008a98a40000000002104140000208801000000015002200000000301c4000000000434408000028a64900000001540220000000808244040000140314800000028082900000003148120000000628144000000000404408000010a011028000021412200000008082440a0000000104408000000409100000000010110500000000802040000000430408000000084882800004040e200000008000c400000010d028800000002c801000000030500200
  | 13 => 0x62a0040000000c54108000000102201000000035485200000002080440000000c1028800000021209100000004140e200000000008020a0000101028800000000062081000004000a200000008a882400000000001041400000800710000000000851050000003014400000010540080000000a880102800004504020000000a219240000000950488000000082031028000040406200000008680440000000954108000000000828828000040002200000000001420a0000104018814000000c091000000032500200
  | 14 => 0xb08040000000c10088000000192629000000045402205000000018a20400000d5410800000010280100000000000410200000a02124000000144304800000018a091000000030412200000000009220a0000015018800000021a09100000001040e200000008a10a40000000c9008800000022a0310100000454c1200000008201c40400001014008000000000028810000015412200000008280c40000000400188000000000840828000025406200000006aa0040000001152148000000000608810000010440200
  | 15 => 0x6a80c4000000040018808000002c8690000000434c9200000008a80440000001001008000000102011028000031441200000000b2024000000085038800000001407100000000584120000000408244000000115324800000020a01102800001000e2020000080824400000008100880000000280310280000000c0102000002081440a000010900881400001aa031010000005909200000008201440a00000d50488080000228649000000010402202000002080c4000000055400800000012a801000000041006202
  | 16 => 0x8a18a4000000105048800000002c829000000015012200000006a88240000001040188000000082801000000030402202000006080c4000000149314800000021203100000004100e200000004aa0040a000005440080000000008208280000104122050000084804400000001620480000000820510000000410122050000020024400000010d40080000002120710000000504c5200000006a8044000000115204800000010a80102800004540620000000828144000000085018800000019209100000001000a200
  | 17 => 0xa2202400000010d0188000000208091000000010002205000004280c40a0000101008800000002c649000000031402200000006290a400000014021480000000800910100000450c12000000082014400000014d41480000002280310100000205002050000060a00404000008101880000000aa0910100000155002020000084a0040a000008103880000001022010280000424c5200000000010020a00000410488000000208091010000040402202000002a00440400000850088000000202011028000035402202
  | 18 => 0x8a08240000000c1018808000008001101000004004020500000628804000000085048814000012a201000000015402205000004a80440a00001013148000000102031028000041002202000008a880400000010501881400001aa409000000041402200000008480c40a00001442048000000082031010000025412205000004a8824000000144434800000008207101000000000510500000a221240000000410088140000208011028000045006205000002a0244040000100008814000010a8010000000058c1200
  | 19 => 0x20a20000000003244000000000200800000000101100000000002420000000002144000000000070800000000002100000000021a20000000001044000000000030800000030412202000002a82440a0000095018814000000004882800004040a205000002a80440400000810488140000290829000000041412205000008482440a000014141080000000820910100000414c520000000a298240000001010188080000202031028000015500205000008081c4040000041400814000028a86900000004140a205
  | 20 => 0x4104000000000800800000000109100000000018a200000000020440000000000508000000000c1100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x58150500204c0401012044100080f0380c0080d0140d0300b0280902007018050100200c0200400
  | 5, 1 => 0x1c120681100c0d0301906017
  | 6, 0 => 0xc8310c02f0a82e00c2d0b02b0082a0a42800c27098250902308803084200081f0781e0081d0701b
  | 6, 1 => 0x12047098461140207c440b8430744210408084400fc020f83d0c83c0ec3a0e4380dc360d4340cc26
  | 6, 2 => 0xc805094540080214c1e00803148511400213c08138020784d0084800c1b0a84c12c371280312405
  | 6, 3 => 0x1a00818867008051944e1986519063188321846017c5e174021705b0982a0d05a1645815c0315855
  | 6, 4 => 0x1cc720a8030dc3f1c470188660086f1b8321b4691b0020780400c6b0084b164111a8690b0591184d
  | 6, 5 => 0x1382400c7e0087d1f0031ec26180341704b1e8021e4651e06f160771d803008750f0330cc740c802
  | 6, 6 => 0x88a204692244e00c2622087008860cc052142a15484008831704d20881200022006b0087f0086a
  | 6, 7 => 0x145309095250371f00224c922449000c0223c8e1dc08134081643f0084507862234032304722c2a
  | 6, 8 => 0x15c9f2787f200052744b0d8832484d2748b2709b1b09a1e45926403260030080300c8b25c0325832
  | 6, 9 => 0x8022a42a1e088148a829ca600c32008a50fc3c00805208520d8922901e28ca2284870dc8828003
  | 6, 10 => 0x987b0142a2c8b10a8b02bcae07c022b402008ac18802008ab0085226002000261147700c4b2a821
  | 6, 11 => 0x2147700cbc1fcbb2005910c261e8020980226c260fc022e8b922cb8014b7020b6020b52d0b317052
  | 6, 12 => 0x3184d014c51fc9a31002098c327833308c102026138971b026300a21b0020dc0215463008bf2f8bd
  | 6, 13 => 0x35008270d31382b15c48078bc2104b1384b34803008d1340cf338cd12c1f330cb328c93204b31c96
  | 6, 14 => 0x98593689735c0200c22364ca1884d098020147702003008ab1d802008d813402008d73585435426
  | 6, 15 => 0x986e0140207ca138c3f008020c8e2008033847a08822380aa37cde374dc1dc630a89236c0321402
  | 6, 16 => 0x44253ac3f360053a808008d716002250e9134113a07739ce60982615c02014e5020ca020e400c02
  | 6, 17 => 0x6cdd37cfc3ecfa2d8db3e4533e0620bc4d3dc033d8f53d04d3ccf2198653c4083c0ef3b8ed3b045
  | 6, 18 => 0x1346a204bf04904079034084d4045900c9d40002020a13fc17078fe0a8f319866198fd0a8bd21002
  | 6, 19 => 0x14561643742c524289b42402008d20086a145081a8210c87b09907009060fca1088053a89700905
  | 6, 20 => 0x4480200802198262f0324445d1b002020370084d4410f008032d808438fa1890d1dc54274681350c
  | 6, 21 => 0x3b11845c4d0d02a45915421141882a44c26098022890b1bc0812c970083c0c8bc0088d00c651a07d
  | 6, 22 => 0x2611d31808098a2008a200837248024700246c05468984649d18802274a20d8523182a0fc0213433
  | 6, 23 => 0x207a0901e044260082648cc614d220140344c4b485201349d47c39478050dc81008960900218856
  | 6, 24 => 0x4ad2a008223a9294a00200c9e37c262752727126008022fc320dc8508925008884910422cdf12c02
  | 6, 25 => 0x484580dd2800c551643f008e44cd32188a40913112d304bd2e020850912d0092c18803008051b024
  | 6, 26 => 0x4e0584dc262c802008654d927160690204b0087b3f4644d5282fc880088b37c6c390371986600d34
  | 6, 27 => 0x12c78044812680c00c264f4050984d00cf94f0112c8024ec454e930020020dce4269390d84b19802
  | 6, 28 => 0x51d4603402008082e545154370201e5106600935099431a8080f1420dc085054000d3f4f8020086a
  | 6, 29 => 0x1e54e0204b2749e534020144b5306652c025280519802240211884b3083707d4932c94201480089e
  | 6, 30 => 0x550021495300c03548082d95100941140585400314c02248c900c4b4714f120690083a009361e803
  | 6, 31 => 0x884098770a86200d2130d5b4400256877565580bc0230c361602255c1e278024ec965195609955
  | 6, 32 => 0x58002098020088b57d5e5744d11d285284811052558441dd48470b6008851880300d5c28802
  | 7, 0 => 0x8025996d599665b043214691d96b0fd6a00cca0e969090085a1670cc7759965020375916358961
  | 7, 1 => 0x7d75599745cd720d17100c025a4020087601570440025bc025a162014025981e021660096e47043
  | 7, 2 => 0x600535fc055f8330217902161528345f5715997c5ed7a5e04b10d61165665e5785dc025c1645d910
  | 7, 3 => 0x6398d6318b4418a0fd8907d6200c035897f189880207661d8602003615840cc6260c05608345e581
  | 7, 4 => 0x19997614085b8bc0cc02658086559464c76008621898364862008775ed916416663d8922c435b854
  | 7, 5 => 0x5958168c02188036897b089a16859c594036818967d7d6799d6719b4419a66402078030cd9807d62
  | 7, 6 => 0x6a96c009a962973079686256410c62599620fc5307c76161a80cd67589a70cda6279626940310da4
  | 7, 7 => 0xc3300802008666281f00c0800c596b1620cdaa07996188626acc3008330086228564189a35d5a0
  | 7, 8 => 0x89b10a9a3591975a09e6598e0c968440086c17c0cd10648026bc926b91066003021ad0219658802
  | 7, 9 => 0x5e09a00d9c62462651b900d81009b8624335f9786dc0261c086d9b5678030cd7f6d05960db30cdb2
  | 7, 10 => 0x5b808705c06fd6c58843009666f9106b9bd015b72fc33599bc625bb089646e96768d10528625fc62
  | 7, 11 => 0x625685e5c32d86259979091c6715c400dc36dc035a80860c55598325a1c260c33008021500307da7
  | 7, 12 => 0x5ec05288330082473dce5a1cd009cc711a10a881599cb729c900988091c85d5c7625a15a17907c97
  | 7, 13 => 0x761bb5287607c7775d8f75802754035d1b77517f008bc529d35984b1498c749b8625d118832189d0
  | 7, 14 => 0x18910701b478179679a322c08149df779626b94a775dc60ddb07c2a73d4a00dda661615b5d96d118
  | 7, 15 => 0x60c035f08b009d7625925901f5896c705c7795e45a18578de270d6d5f06200d7d7843c0080300983
  | 7, 16 => 0x7a5e863033588436d8620780512191021666dc054406279c6a0154a18977798561602a5dd627297f
  | 7, 17 => 0x21b865876685b77b9ed0cc330e43a00c4e00802008bf31962009ec00802588337adea72808188df
  | 7, 18 => 0x18966789840cd7e7bc0300d9e78573008684400314c03695c161c626d5ca189da00c050098378566
  | 7, 19 => 0x6247a75179008026d0330206a44164008020c805599f500826009f4599f36498600c337c9b77c5f0
  | 7, 20 => 0x797964802679c71893341002651995983a7edfa7e5b163c761899775c336c1f8009f7591f607c08
  | 7, 21 => 0x7fdcf1d9ce1899e00dfe5f9fd6a0056147a5f56207c33020bf7f00347003528022786a099f400803
  | 7, 22 => 0x25d655883361c0880967805b00a88100c1f2fe006bc02155b40f00315c335a00360403189db07c02
  | 7, 23 => 0x75462621db75459021890081f5b0330205502177015db0c80275c330080580dc6728055d0695fd77
  | 7, 24 => 0x639665cd7b60c624ce08442071a46259c0258402528020cca16c00225c338197f1657300e0581166
  | 7, 25 => 0x5920b10d7900979188025c60a7097907d89009ca6d19e6dc0282570091ca0217800966091c11883a
  | 7, 26 => 0x64462598025e002702037bdb46902a5a20e8340865d7f0cc765cd616d05900c02830a2188766f192
  | 7, 27 => 0x10c05701b7008e400d8665d7f845ae00865605655ec2475e10604431894a0cd7f0083361d9283d66
  | 7, 28 => 0x6c217020055c5b41897576c084416185862810625e408604050ce150cd796861484e118480507c02
  | 7, 29 => 0x5298500808009665997d0dd755cca201403161735e1ca00992861830cdb416462021620097c00862
  | 7, 30 => 0x5c80807d8707c028680361c22189c00e9b758973864431897f07dd500dc863d7a66db75998902002
  | 7, 31 => 0x59a030142664876009b784599648760e99e86c62015ab1514a5f0a26460a0cc027c83a7f16607d81
  | 7, 32 => 0x6d9c00080518a1d52979871a0160624717c00c4b728025ca0b6b80800da10fd73529975e5730e802
  | 7, 33 => 0xfdc0009614700363802014025989a5981f189ae0080315dff6dd736061e5e4985d56475d8f75c4e
  | 7, 34 => 0x6f50465d6602098604055fe2264802884338017f88008865660cd8e0cc036487b6bc088461f529b7
  | 7, 35 => 0x58c02679660200260573020c65fd815f61d1897f009af6f0330a94860002021668916265c021da23
  | 7, 36 => 0x59c9a0ce2781d75898057ec4300802649622040214c02188665cc6c10c1f189b4895924586258989
  | 7, 37 => 0x2002015651da2b58a2a7d5a15ec7f5b09e65d660e9667ec33596048a5878a0925f8080e8430f21e
  | 7, 38 => 0x209e5403a8b06212002700f7589f50083310c02189ae008857659265dd72499d088771d8331999d
  | 7, 39 => 0x114330ce1d215626280221597749810084300c0359a2d728332045800a1c60d736797f75c0252833
  | 7, 40 => 0x8086d20f8bd7d8b9660097b6bdac015ba07c33115b4188027540200965528025841f07cb2585ca
  | 7, 41 => 0xce1c0157f6bdc060c62598760086270002714031dc3a021ae8c0086218a07c620221c189ae00803
  | 7, 42 => 0x6056601443680020098300ddb1657900a1b07e1e8cdda088088c8021a80268d660081f0157f8c5e5
  | 7, 43 => 0x5883314dab5f5fa1518112c0300c336263575443748227bc1f5b08868d4a0980259043584328d054
  | 7, 44 => 0x588025f07682db5851c10146284567685b1015960099175e22632125cd66599ca69c548d9777d562
  | 7, 45 => 0x660335b4036dc085c5650cdc06856600c690cc025b002021bc6b962149660218e8e0028440210e37
  | 7, 46 => 0x6141f5e40275d66021b775d66595af009885cc024407b10d8300df5648625f405188e400c1f6b8bc
  | 7, 47 => 0x6ba2209162015aa2fcc35bd7822c036dd762600207d7f1896b07a1a591c10cc085283a00dc618a1b
  | 7, 48 => 0x7dc0644036954a6b99e5e56700d92009af00d7800c1f021f565d8a1d8025fc086480263ddb68c1f
  | 7, 49 => 0x15f56859f5a1d476191599a38ec34015668e978020598bdb18e5875fd4a009816e5657d43a07d61
  | 7, 50 => 0x5980873c5552802189a10e9658f002189de63962189625fc97358021b07600c335cd645e46c75dee
  | 7, 51 => 0x6863f00808649627d607021c659d885f002020268043368cd08f9ff5fdb78f5c100c082881f59910
  | 7, 52 => 0x5e1af594021624081d79440080e81f75d106bc6a52a1665c1f210038451077c080096218966625b7
  | 7, 53 => 0x598027f19c529a3844021a978749d0440378443a441b773981810328058e5e455594025c4055a1b4
  | 7, 54 => 0x141f0796e851dd845af260767019161862008d37cd87908039046958a385b97c6b80276daa599f7
  | 7, 55 => 0x5f0624404337d62189771a5750f183686430096d0e9c45e008588520157f5e07a5856276d705899b
  | 7, 56 => 0xc9a76c621880800e4591003909890a84e00c37528266997d70189588058e178685e3009ca61c4b
  | 7, 57 => 0x9d500a00868330201f7416122c1f0ea3a818760218a1223e5959115c0500c695f4360cdaa52991
  | 7, 58 => 0x6b99e1880276e478440300da10cc1f599615e043685d75b8086b402166466dc3a8cdb75856602045
  | 7, 59 => 0x59408091c812d6642df51d805015ff684087a1625e636925877001f07d6600d78020625c91092024
  | 7, 60 => 0x188431fd6600d7659845009755b09e78c4315d10599a3624021d88575c02091104403f2040859c59
  | 7, 61 => 0x9340800a4c441981899100c058a9c35880218858008058f41f92df35dd9185e11929a58e0430cd7c
  | 7, 62 => 0x7c5860a4e599610081f00c332899707c030207b1e83a1894a5e4338381f66d775e9af07c0309803
  | 7, 63 => 0x6243a59d1094002828337d4a200d890086293c7602177649f5188a2022007883a5a5e15cda100d9e
  | 7, 64 => 0x1480645c30200364833009dd584036d63400db76fd6c9440265c025c1ac8b9d712cbf0cc7668e41
  | 7, 65 => 0xc026a9af0f1810158859c3a5fda400c766bd7d00a11262530cdbc14d7b00db7209792f25200966
  | 7, 66 => 0xa505f002188026954a589bb5e01d6dc03194986d1775949a00dd76dd10692551d84300a547899d
  | 7, 67 => 0x1981f0d17f5c98295c0368c62849e210c0820561009879063d658c362043795778360b089a559a56
  | 7, 68 => 0x23c7700d620e9770e8335e033021977496d5f01f59808009831980259a5881e3359c3a9009e00d7b
  | 7, 69 => 0x1bc0859a4707d9122dc45f5777643a5a1ca008050091096403729b75ee0a684085f03a00d706dc81
  | 7, 70 => 0x59996008621dd9c015d200c8564403899a46014a67187969910cd85079625e638008430081f82408
  | 7, 71 => 0x58a5081d6600802020856e9df00961685c00096f009797f5e2188025fc026b9dd114020220d5943a
  | 7, 72 => 0xc9a0e987008598e9a300dc89700207e158060b96d797951060c575e566744036399f0cc0311443
  | 7, 73 => 0x88962704456dc5900a11598035f1646c89a755685f11000c1e5dda0008050e80300d78974088e166
  | 7, 74 => 0x1d8080080500962658765ed915f0624700207e510096630d699383310d9e0080307dbf6943f00802
  | 7, 75 => 0xcd666bc02684622056c0cc025a01f5884365e3c89d4a5dc246958a00e4b6de395899e9799c00a4e
  | 7, 76 => 0x529315cda570d6610c535cdbf5ec050083a2f00560d7959e60009917ed9691c5997cdf2b40867c02
  | 7, 77 => 0x5d6610082400df600c020217500cbc729ec1216110c6200a260c9c1659625b00259996599e575c76
  | 7, 78 => 0xc52661976bddb00d755e5836494a30d791897a5e8338f40310e0700c6698c33849af745b098876
  | 7, 79 => 0x68c326199d6280210d92604620cc62700620cc02015665f0025e4c383e640f2010dd897109e0cd71
  | 7, 80 => 0x16261da1f6fdfd59a667757d5ddc800c026965959d9e5fc030a9de00857188bf809c49943a67968
  | 7, 81 => 0x5a96c6dd7c020025fcdf7501f0cc7600c050087667a4a661670203a0cc031d80300d9668c8b599dd
  | 7, 82 => 0x97f5883360c02020335dc430cc026bd791883c9a40359d4a7381f5996614a685f16212e676dc1f
  | 7, 83 => 0x588767b2365cd657381f6d17d6b9895d57a825739a9625fc2a748031881f6503300c028716c7e910
  | 7, 84 => 0x10d880216d8446207c336b8620e9f38e5db150086c981120030cc765886268c02599665fa6b0cc02
  | 7, 85 => 0x5918e07c0202162678081899d856118e66c871758b17c0087a6840800d660cd7500c033282670003
  | 7, 86 => 0x226e68db461c087a0df188436b967529f65dc339a803865666066d00df500d770dc0800a111489d
  | 7, 87 => 0x985567933120030ccdf0d07607c02586386057f1881f5b04b25d66684330094a644bf2746287e1c
  | 7, 88 => 0x120035844b3580307d677b0625d5d625c761219800c7a80459015a11899e0cdff0a96215c1f5d405
  | 7, 89 => 0x997e5b0571516c3f0026cc037d510965625d40252a025fd4a94c9e00802309675f4025994a0ea3e
  | 7, 90 => 0x1d91c6a8769c1a31d99a590025980800a1b00d664426f7d8020209810c81651ca6fdd75e26d78402
  | 7, 91 => 0x5917f014036843a68dae5e5928217f00987585970c9710e97d00c02015f79c4087b964599105f465
  | 7, 92 => 0x699738099c0dd9e18884701bf8a9ca0140207c021d833021840e83a72a110c9fb441af599b567802
  | 7, 93 => 0x81d8c599836a8029ca41585105fc62584055f566009e1529cc5fd75598036d1b9529100dd700cc37
  | 7, 94 => 0x5f1b70099b6a1ff97d799b5836623f1d8620083a9cc625840261d330087a07c02644025b0430cdfa
  | 7, 95 => 0x5f54a10c020080215c05189786797985c625283a00d4a12d9c811899d04b021d86dc438b96197166
  | 7, 96 => 0x11000d73021ca59433
  | 8, 0 => 0x69462188039fc059f9a56380559a7e9fa7d9f27b9ea790ce77008339e27607e7707d620ce769d403
  | 8, 1 => 0x9e675672839dc3310c020ce7a0e9db1883a52a845f676a0d8e9d682188029e03aa067e9d679a0279
  | 8, 2 => 0x9fa7e00e82a043376c769d4021894a9de789ee779ec760cc3361e76188039da7e0ce7d9e59c9d476
  | 8, 3 => 0xa067b188036594a5986200e7b9e008188620cd621d862a180259a8507e84a156261c6267462a0433
  | 8, 4 => 0x9f67600a77a1a7b9d57b9e8435f67b5fc339d67a0cdc19e280a06798457ba127f68e84a1a7d9d802
  | 8, 5 => 0x9d96618961a167b52a759f27a1da84a12819fa7a6154a6744302008a0a800ce77a12819e4626767b
  | 8, 6 => 0x1899600a119d8629e8331898a52a7ca19c15981f846839fa7810c339ee7b7059ca1802442770ea7b
  | 8, 7 => 0x9f675a158ea0a7e5fc030cc33a0e789d67aa167a0ce8118a7b18a78021b00e98e0167da006269588
  | 8, 8 => 0x76c1f0cd4a0ce76a1443672840e8629fa7576d4a0e9a39e06218a750ce829e2819e27b63a81a0033
  | 8, 9 => 0x61462a0d665f57f0ce86a12851da759e27c0ce7b61e75a027e1d83300a800cc629fd87188339dd9c
  | 8, 10 => 0x9f27d0ce7a0091018a7c5f675020620ce85a00620ce7b18a7a9f279a0e849e16618a780ce7f9e062
  | 8, 11 => 0x10db09e2850cd9d5ec62a0c029e0339e8330cc029e06268d615ec769e681a027ba168668e80a0862
  | 8, 12 => 0x9e28459a8418a7c614439f27e0cc339ed88021969f67b18a77628439de7ca16769f56110d66a0e75
  | 8, 13 => 0x6de7a9ec1f01510a09669d402442839ee839e27d18a7844278020335997fa167f65a83a158562833
  | 8, 14 => 0x2275a16755fe826c1629e83a9fe7a02033a05b09e00262a80a15629fe7b9ec339f67d442760081f
  | 8, 15 => 0x168059862189c1a127c9f9a576e7c188629e27f0cc6207e800cc6259a8607d4a9f2859d433a1462
  | 8, 16 => 0x9d5886c1b70ce7ca0c76188620cc339ec629ee75a0c039d6789e685a143a0ce859fe86a0c629fe75
  | 8, 17 => 0x9fe85188339f97f009626dc625f6839ea789f58e9de85a09629e4765fc029da7b9e1875f57f9fe7d
  | 8, 18 => 0xa1961a14629e2829f98707d7b18a82441859de82189b7015db0ce769ed4a9fe7ba00339f675a1685
  | 8, 19 => 0x5fc621d99d9fc02a1996a0862188026218a07c629d67c59a856598810c62628629fd6210c1f1d81f
  | 8, 20 => 0x528036de85a11109f4330e97b9d5b79dc1f9d41f0cd7fa0561a0e82529a5a0a7818a8307c339e286
  | 8, 21 => 0x706840167507e8600d62a181f9ee85845629fa79188050ce79a1a1110dc100c029dd10a01109ee76
  | 8, 22 => 0x285
  | 9, 0 => 0x1883307c1f07c1f0cc1f07c1f07c621881f07c1f1886207c3307c33
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 544 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1185 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 1184 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1185 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576)))))) (range_split (range_split (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720)))) (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))))) (range_split (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 368 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (9837422407361442623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128234__k11_aux

theorem PEqualNP.Outside.V_meta_128234__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837422407361442623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837422407361442623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128234__k11_aux.upper, PEqualNP.Outside.V_meta_128234__k11_aux.lower⟩
