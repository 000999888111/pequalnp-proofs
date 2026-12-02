import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128832__k11_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaa
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x22ffffaa22ffffaa22ffffaa22ffffaa22ffffaa22ffffaa22ffffaa22ffffaa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccffff0000ffff00ccffff0000ffff00ccffff0000ffff00ccffff0000ffff00
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeffffaa22ffffaaeeffffaa22ffffaaeeffffaa22ffffaaeeffffaa22ffffaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeefefea222f2f2aeeefefea222f2f2aeeefefea222f2f2aeeefefea222f2f2a
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (24, 8), (24, 16), (24, 25)]
def r1sG : List Nat := [0, 0, 0, 24, 24, 24]
def r2sG : List Nat := [1, 8, 16, 8, 16, 25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [26491761461249]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3c0299e3da14886457e494ccb
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404070003000000c0f030000c080c0a020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x501a94e066883
  | 4, 0, 0 => 0xa03
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff81f8e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7aa2f4ae1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (2, 3), (2, 10), (2, 18), (24, 8), (26, 10), (27, 11), (24, 16), (26, 18), (27, 19), (24, 25), (27, 25)]
def r1sG : List Nat := [0, 0, 0, 2, 2, 2, 24, 26, 27, 24, 26, 27, 24, 27]
def r2sG : List Nat := [1, 8, 16, 3, 10, 18, 8, 10, 11, 16, 18, 19, 25, 25]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x73c742b026eccbf6
  | 4, 0 => 0xc1bc9e2abb0ec59dadb20476432b02923734731c21b3afde12d7b2c606d8a0f2
  | 5, 0 => 0x7ca810b76a603d985ca6efbe39a06135256ff9442543baa61a9db4f60650cdc4
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f0000f0ff0f0000d000d005050505f000f00d0d0000a0a0a0a
  | 0, 1 => 0xc0f0c0fd0d0d0df0a0f0aa000a00f0f0f00f000000c0c0f0fc0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x2836452e045f07452e345d8c4ba8045290480764
  | 5, 0, 0 => 0x52807552803552a8050280645d2805052834b528055280c5
  | 6, 0, 0 => 0x52804
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03fff03fc05bfffc0ff02900
  | 0, 1 => 0xb6fffffff02900ff03fc0b6fedb8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38b41dbf8901d21bdb1d23893909
  | 0, 1 => 0x3ef4ffee76f100ffdb00037ecdb8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee4ae814ae28ec0e9d277db19ad1e5af86753f207b8303835a4e5f67366700bb24ecb6e6244aec101fb57e090b9db8f802a78ea3
  | 5, 0 => 0xfe59022bc60a764c9dfa85c59d277db1662eab1f551e2d114dec47603e65793b05d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100822000000030800a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x44842a2688
  | 5, 0 => 0x2492492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 8), (0, 16), (2, 10), (2, 18), (24, 8), (26, 10), (24, 16), (26, 18), (26, 58), (32, 40), (32, 48), (34, 42), (34, 50), (56, 40), (56, 48), (56, 58)]
def r1sG : List Nat := [0, 0, 2, 2, 24, 26, 24, 26, 26, 32, 32, 34, 34, 56, 56, 56]
def r2sG : List Nat := [8, 16, 10, 18, 8, 10, 16, 18, 58, 40, 48, 42, 50, 40, 48, 58]
def mpG : Nat := 0xffff
def pool6G : List Nat := [28699408205832]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa962a88b8e2a2bad8d36cbbb53a141b2
  | 4, 0 => 0xd2fd553f5f4bd11c53a141b235a86cd81bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000010101010101010108080808282828280005050000050580008000000000141400001414000280028002800280404040400000000
  | 0, 1 => 0x282800000000000000000005050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2153104321332103
  | 4, 0, 0 => 0x721642916402103216042168471644
  | 5, 0, 0 => 0x72164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0019ace7ff1e0f0000e1f0e1f01800
  | 0, 1 => 0xe00001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0099ac66ff2a358900d5caab359900
  | 0, 1 => 0xd50000ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (2, 3), (2, 10), (2, 18), (24, 8), (26, 10), (27, 11), (24, 16), (26, 18), (27, 19), (24, 25), (27, 25), (26, 58), (27, 59), (32, 33), (32, 40), (32, 48), (34, 35), (34, 42), (34, 50), (56, 40), (56, 48), (56, 57), (56, 58)]
def r1sG : List Nat := [0, 0, 0, 2, 2, 2, 24, 26, 27, 24, 26, 27, 24, 27, 26, 27, 32, 32, 32, 34, 34, 34, 56, 56, 56, 56]
def r2sG : List Nat := [1, 8, 16, 3, 10, 18, 8, 10, 11, 16, 18, 19, 25, 25, 58, 59, 33, 40, 48, 35, 42, 50, 40, 48, 57, 58]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [37500300625923]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 7
  | 4 => 151
  | 5 => 1699
  | 6 => 1768
  | 7 => 324
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc6539eaa0ea9a1f774ef6c2589479ee4b9954922923718809dedb7a
  | 4, 0 => 0x4f02fd674c3eb97d49e598cc4963366847b7eca244ce01a5447fde994463c01443ce1afa41c2bce93ef799dd3ee422143be7036b3a70ebf532dcc83e31b1ffee2ee744072e26f09f2ded30542cabce4a2c6b24f52c4640dc297b1dd0284dc2ec282552ec272921ac26e6bf84256e9306253bf759226b94f91e520e3a1de77e9d1b1f200b1a7594d81a5de0581a21b95619cd27111915479716fc9595159aa6c71596be5513a77843133e261912bf23b211b9b6e01123dc240fbb6f300fae60c10f0b21330e4023bf0dfab2170dd5f6840d1170450a23792f095f771408bd772107d801c207d1bdd506a6de3405dbfaf7042512a703cefa6c037012ef0171242c
  | 4, 1 => 0xae68c0baac03b727aa3f3021a5aa7367a5809970a5416650a52a8ddda4da37ada4acb78ca1a51bffa1657394a0ade7faa08feeaea080aec09becf9979adf39399901c0c297585a329710ca239641593d95cd3e4c9306d089921b08fd9173199d9051a8488f22f4ce8d4340018cf03c6d8cee44ea8c6e09b08c26d0f88b20119987eea075865c6bd3859d9b5c833d28d377fb532577e265cc74d29ebe74c269b873acfe887316f232713e16377021271c6e7eed2f6c2fd9fc6bfade976b4821ea6784ba6366f7cfb26663dca8661e8a726220c780605885cd5fa3f9c15b478b8559d51ae859c1925458b75d2554d783e85417270953250682525aef3950ddc890
  | 4, 2 => 0xffaced57fa97fb62f129e72cecfb81e0ea01b0fce8a13840e80142f6e504b41ce325069edfb22a7bddded576dc225f92db6f2a51d4ebd37dc2bb5c27c2a60a7ebdd2da08b7daace4b6379102b3a8dd3cb2d09617b19f8bffafa28f2d
  | 5, 0 => 0x4b0453004a9b33b048bbd26048abfa6042c52610426e89e03e4b47903e46a2703df206803af9b2e03ac6062039e9d8b037e9df9037c337c0361d4d9035c5bac034db03e0346ce3b033e25560323eb3002e8f05d02e3b01e02e30c1002d19d8902a8860502a830f0029b35fd0289ffb50283aa9002769c8c0256d817024678ab022d87a0022152aa021decbe02067f3a01fb703201de75f201d33c6901cca6c301c2370c01b8d61101b603c801a8bb6e01a4c38e01a475dc0190d4980183f17701762787016eb0250143b1be0134ba91011cc0a800e472d800e1a71f00ddbd8c00dd911500d3fbf400ca3d08007c92560075cda40068fc0d005c2409005540ae
  | 5, 1 => 0xa75f3e50a5e01750a598b970a4b87ef0a113a8f09f27c2509e985ae09e513a209c6fe78099b034a096722e90954f4fd0953c85d0952b51a09485494093bc9f9092398fd0921254d08edb31d08e682e408e08d5308cbcee5089b7ace08969d4d08928fd508803ce5087073c8085febcd07e380e307ca82d307b22e0d07b1d9d907a52de40794caad07594edf0711cae906f7557b06d0792d06bcbdce06ada57b0691cb0e0631a28c061838f80602769105fdf14405f8f70505d5e0e705cf31f305cdea1b05a56d33058ebbd1058cd73d0584e82805791777057533e205746c4405672cc3054390f0053337e7051f610505143be104decbb504cb220804be3743
  | 5, 2 => 0x104d1c56103bf455101faba2101ce134101bc1de101ad2bd1011d8be100ea9dc0fe025240fca37250fb913750f8fafb70f8f8b800f8e78510f6495830f6195140f5eb5f80f50903f0f134b970f07e0770ed8d35c0ebcd8820ebc6f9d0ebaca1e0eafa8cc0e9684cd0e8fe0cc0e85414a0e7a63910e70792d0e50c9fe0e4ef9650e4a23d80e4232940e4023bf0e3598b30e13a1f40e04844d0de884a40dc40d430d98589a0d89dc340d7308630d65d42b0d53accb0d3ed9cf0d3486770d22ddbe0d1170450cf3a7570c8b1a5f0c7cf06b0c76a5140c099e3d0bed0d480bcbc2710ba645340b8589b40b335f430b184fb80ae4e8060ac6d8ce0ab54eca0a960b2e
  | 5, 3 => 0x163a4e4e1621a1db1618d65f160bc64615eb154715d9e36315d74d5e158f2413158ccc54158a0051155edb601559bc5b1555233c1551de5415137a7c14ebef0b14d3ca7e14a88068149867c1148cf2e9146fa069145e18fa145bf7351449e23614063ff713de79ce13d727cb13ce7bca13b0361a13accb5513ab9e9113a369d213904f631382dfff136a609d133ed141133d7ed6131c223012fe4e6412ee58e212d7af3412d4437712a1dc35127f4d59127f0fda125d3f72125c0ac3123ee06511fd33f411db76a311d64d6511c2b0da115a484711535f6d113d0ff1113bb6c711398b281121975110a708cc10931e26108f8e0910881a731057da1e105667a7
  | 5, 4 => 0x1b7ef29e1b663acf1b5929cd1b4c721e1b48ed551b33ff6f1b09534a1b01376b1b00d2751af6f0d41af0e8511ace9edc1a9bdd121a891d9c1a81edf41a7b8bfa1a74fa571a6851381a4c89441a350b951a258ebb19c440711991fa9d19885ce0197dc2bf197c78891976fe0d196c90f11966d6311944c47b193133071913ac1719072ec618cb3a1518a4d51318a4ae3418900382188bf909184093ee182f0066181991711817b20a180c930d17df783717dcfa9817d2049f17c2f4b817a6c15d1797d397177ca3db1752b097173dbb121734518a1732a0a9172881c61717372516f2a39416dee73516b1369e16a414771695cf91165e232c1649ebe81642b0b7
  | 5, 5 => 0x20a7babd20802b7b206fbc592056e4fe204d7d202045ebac2043e0b3203675f9200d62be1fe063321fd607a41fb0ec7b1f9d679b1f8991771f825c571f811bed1f7c762f1f7380bf1f7146521f70b2991f6e70851f3d255c1f3320b01f2ca6b41f035f481ee39ef61ec4d0a11eb2b9011e7d89471e79297f1e69fa8c1e58cd501e484af21e43c5491e1444de1df2833e1dc5dd4e1db14b9e1d8485b21d80f7b91d4664a01d42a9dd1d3b9c971d37ed9d1d07d62f1cdcd23b1ca665d21c94ef991c8e72071c8656611c78dc101c6bc0d61c500f751c1b12181c135aa41c0c96211bf534511bf1ba201bbcfaec1bb08d4c1ba9b66e1b9dadc41b8c27491b8499dc
  | 5, 6 => 0x266131ce265b8b7b264b4a772617982725f97a2525f5606625f2c7f825e2537525c9986325b9189b25a4d701257299972546b33225171ce925070e8c24e69ed124d4cd3224b6f7b42485959e2484e055248084372474e0cc245bef5f244301ed24249cc923dfd90e23d6216923cc712323b5a271239e3e39239b6b9c2393b1c3238bbbb72386603a2373db4a23470c9523295f02231f31c923126af822f0b75822ef847022df6d0a22c5bc80229e8d10229b3303224dbff6223b99d421f3212121eec7982198a624218baebf2183021921759f3f2167ee58213b86d0213a91c321366c502124789020f430e920f014fd20d6d10520d0a74420b91dc320b70258
  | 5, 7 => 0x2d5979602d16c5de2d0770602cb75b5e2cae3bc72ca3561a2c56467f2c50faa52c40b07d2c30095b2c22159b2c0066b42bf0a3ca2be319172be2a6a72baf94242ba38fd92b9e1de82b9208a32b716e822b4e59ac2b3525ad2b2e64642b0f28102ab3c2492a65964b2a5342e02a3f186a2a3b7e5c2a16f55029fae8ec29e6a2eb29de22a229c8efe62989c3d3295eb26e295dd06329397d4e2919950028e563de28d6de5828d33ea628980d032890743e287a4c7f286615072848963a282552ec2816ca5328106f4727fb8be727f5a29627cb3d1f27c85f5e27c2e7ae27bd6ae227ac953d279389fe27882bf827078f3826d6c45426cfdb7a26b6073526a44a24
  | 5, 8 => 0x337ccc343342595b332f909c32fefb6732db5526329ea3ba329a194d3289aeac3287db84327f0f39324caa0b31d94a1c31aecae131accc8331ab5e9331a904b431a654ed3198c73f3198516331978e253141fb7d31419b34313eed8d313c7d6030e4a94b30e0ad8830d817cc30d5a5da30bed20930aeb610309044b1308c12cc3078637d3070c640300095a42fe301092fdd7f862fce99c62faed09e2fa5e7fe2f9daaa82f63f9972f4bfa6b2f4672a22f40bc7e2f3ad6862f3352172ee66a542e9ece632e94c2c12e8442f92e6f07792e625e3d2e2e873d2e0875162df829ae2df15d0f2deb1d482de5e4012ddbd3502db045642da63c2a2d97973a2d6864d0
  | 5, 9 => 0x38e3119638d804ab38d62b0838c4772138a7a217389e236c386d336538529d453840cc563801b58837ceafe837cbabe237b46d5a37b0ea0237ad941337a15d54376aab53376aa84e371d0ec83716d28d370d3e6b36fb45f636f91b6336ca452a36c4d40736bb738c36b3d12536af272c36af24ef36a0f49d367845ec3670acf6366abb83365e46ad364c35b736337e6536132d4d35e65d4935deb5c835cab08435c9f92d35c05cc035ade3d3359f50a7359c1e353585b5d635824c643570ecdc355ba8ea350a011134f9873834e941d134d65ad534caea433465cea03447380c34287e90341262ac33e3461433b276bc3388e585338667e63383e69833826891
  | 5, 10 => 0x3fd40ad63f804f093f5e4c813f5cb2343ef60b493ee372703ebcffdd3e89322b3e85c3523e569a393e4bd2e83e327ebf3e21c4d93e20e1a23e10334d3dffdcc13de87d193de538a13db469f43d9a4c5f3d95ca133d721ea33d4c546c3d451d753d29114a3d05ed033d03b2563cff59883cdbe2163cd522323cd3e1c83c86ebf83c369e5d3beafa083be8ac493bd3a42f3bb1f1713b472c2f3b3ef86c3b269e9a3b0f79493b00c73c3af7ad173ae450fb3ad351333a65dafb3a5e06463a42effa3a1af6f33a18ebe73a16487b39fd004439f15cd939e4c94639b79f1b398f1fde39783c063963958939582ede3955d4cf3948ed3039402d8f393a406139102dd0
  | 5, 11 => 0x45c8615145c1539e45b1550d45ad1bb54599899c457249114570d1144547291e451478da4503c4c644edec8444e7f74144c2eeaf44c05ead44a699854452e93d444e337c443f4fdc44348f18441347e143fd090f43ef48f343c210d943b5a62343acc657439abd72434b8c3d434941a8431dc855430c813e42f174ce42de2fe342da8caa42d055c0429f308b424ecaf2423b1808421f50a94208fe5641ef531641ee9f8341e6944741d32cd641cb6a5241ca935741be98ae41bb4726419ab4e4418a694b417a0a7b4169b2654157ace741484ee34112e6d04109381540fa423340e685d440c882e0407e9ad24065d0fd401e82e23ff0c5143fe168383fda9474
  | 5, 12 => 0x4d37f91a4d26d0684d25e52f4d1559874cd31aa24cbd9c194cb5d44e4c9636644c8617f24c6481ac4c4729504c431fec4c3f06ad4c295e264c290d004c1ed6544bf5f6744bd5a9b44bd16da74ba6e96e4b8db8e94b2248fd4b20288f4aed68e94ae9e3b64add08a04ab2b2574a775af84a65bdde4a16cf8b4a0a1d7c49f2aa0549e458e849c3b41949c3002d49a5063a4951fe4d48efa26148e4ce7e489b8a3f4820ce944811169847ff844047c4aae247b08c9547a0a96c478d7caa478d52d2478c2451474daec7473648b947290ef046c8a9bf46be778a46b04a2746ace576462b0cc04603dcaa45fc7c9c45fb3c3245f5eced45efb1ea45ed424d45d323e4
  | 5, 13 => 0x53f6214953eeda6753ee418a53b5abab53abd47653a70fcb5384002a5372377b535af14d5316c86c530f9df852d8058d529812dd527fd00c52695a92524c728d523baa21523aca6e5232751b5222fbd152185fee520c28e851ed40ca51c53f32517fb382514d2563514075b9511f377c50e9ae2450cb33b750c66b8e50c6208650c3a83c50bda5d450a7ffbc509cf95750750931505ce7005051252b504fcd40503e60714ffc82784fe881cf4fdafac54fd434804fd137024fc205f04f8dacf84f6891984f44b4d74ed4aaeb4e8c7ef44e7b2c624e0676c34de777ad4dda3fa34dcd30bf4dc3bb664db9c5db4daca9ec4d8dfed94d76b6cc4d7084d54d5bb963
  | 5, 14 => 0x5b298d225b235d675b1ce6df5ad6a5c75a9cbad25a97e3505a7dbb6f5a702cdb5a37ac155a31600759b8d9bc59ad869d596bc500596b98365965719c594ce589593cf8ba592a98a05929426458fb18b958d8a82158b0fdf45889691b584fc02f583e419c583e0f415828efbf5826170e581062005809ee3b57ef137257cb46ff57b8a0d657b05253579ca3ab5799997157967806576117ff57207a63571783e25706d7695700be8756f7a6f056cdcc2d56c4d6eb56aaf4b95666f4cf5665d66b5656058a56484f1c55f8426955e24d0a55d965cc55ad725c559eb255559afeef55790c59556963df550d379f54e5c99f54c7f5cc541e93ef5406b37b5402878b
  | 5, 15 => 0x64e0d9d964cf317d64c6e708648b4c56645f58e6642379666418721f6415879863f8fb7863bf3dba63b920056392bff4638b8540637c6047632b7520630cbafd62feefed629685a4623c6fe562125fd2620f0a61620c273262061be561ebc02e61c90b6b61761244611e712c610fc96b60f73a3460ec7e5360e60e3160dffb4060635a61603b1d04602d6fa16005b8f45fd24f235faee6125f121b885e4a76ba5e3be7975e3264c75dfac0e55d7327015d44ec0d5d41d18f5d3d8bb25d11f0855d08a05e5cda406d5cb357035caf780f5c56d3e85c4e092e5c466e815c3d44a85c36384b5be0c5f75bd6041b5bcbbedd5b9b47b85b3941ee5b37fe7c5b2f2c37
  | 5, 16 => 0x6d1e49126d18db316d14cbcb6c8b8b0c6c8353766c569df76c402de36c2770c66c109cf56bf27f0b6bda807a6bca5b886b7f15536b61b0026b50105b6b44986e6b2cbf156b2c596e6aff6fc76adf9cd16ad0217f6ac34ab06a3a658e69b6458f69b45c1c693c00146938bb2c6934e29d69327a9569217db5690d9dbe68ff387c68f412f168bda3ab6889753a683ee7b167fe672b67ea2fb367e18dbe67ae932b679ad9c2677dd29a6779bd426771bacb676b9509675c4f636752949c6736696e672e8aa767242d9c672246296711e49e6705693466a4c42866a1592a6698394665d6d279655238056547bd46653e87fd653e6c61652d0f7664eaf14464ea15c0
  | 5, 17 => 0x76643b5c763c263576371c86760e41d3760986da75fd951375dc2ef675b4817d75b13a3975a2fc2275876f9375870e78755cb416754ecb30750b556874f50788744d598274492a0a743577ca742abd8b7426ca3173ed96b673eaa51a73cb52b873bd2f4473967d5872e9678572d9750c72be4d9c7252d6cd724da6df723f3feb72368a4d7215204b71b43ec4719be0877182bace715fb28771554d66714b7107711ce1eb70fc1da070d2a9bb709da6b87026393570172d4e700476ba7001eef06ffd8b8c6fcc1e926fa842676ee814436eb113e46eb0898f6e92497c6e6b5eb36e5f75cf6e1931696dffe3dd6da2931b6d8bbf4a6d741d6c6d6a43be6d3e36d1
  | 5, 18 => 0x807b15fc806dca1080651803806384468034f4228033b3b88028f2ec7f3527567f0389607efb10827eef70e27ecfb3d57ebd20e07e93c87d7e8d9a4a7e840e807e708efe7e47c79a7e38d40c7e0d12d27d90fd6f7d69534d7d468a0c7d1e670b7d1b1dd97cae370b7ca5d9647c0a6c647be45fa17be02e417bd2d6977bbd79717bad97e17b6f14b47b5d50fe7b4b992f7b4148d67b3ac2817b360c1d7b31c9737b1680d87a467e217a3e47e07a32274f7a04e47d79b8b08579a0cf09798d0db57951dac47926499078e5d85d78dc498a78595928785287c8784d009678321f2f77e201d877408bd37712d64476fbee3276c9ed8576ba60a5768b6e74766a00e5
  | 5, 19 => 0x8924607c88c937d888905f3a888b1e9b884a2b1f8833c58e8822e9028813fb1a880f75cd87f21dcb87c7a54d8797bee78786b86b87602e76875cf06687517981874c8aac8705eb0a86dd2c9f86d4cca386d0dcc186bdc1c486bb37c486baf5a286708b848665ec1186056d8f8571fe5d856c2f54854c7bfd85356fb98521e9b584bef4a4848f534684751bea84353f75840221c983c7a2fc83a3eb7c83a05455837ed9a583083b578306772982ef159e82d6837082c82973827a7407827744ff826212d7826184f38241ea228221d4d0821e38ae81c2b02881bf32b481bad9c5818d1902817a63ad816aaef3814890ae81008b3a80ff5e4180e17695808efe1a
  | 5, 20 => 0x96a2a8f896544285960cfc1595f8e3f395d62fee95a1d3ec95941bdf95239e919522cd019515554f94895a89944eb40d93c5dafa93bc22ed938bad3e934fb56f930d708292bbfdb2924c94719235e87591c691f591568eb2915465c99129e4c8911e2e7590ecc9db909c94c5906dc8d09035f857900c04218fe5e9e28fdde6958f48232e8f460b008f0677458e7119d58e2b18058e2a6fcc8dfe91d18da78e058d6e22198d51f0058d3cb1a78d2abc4c8d1959378d13529f8caaeb148c998ae98c4acb788be1a4f98bd1112a8bb398938ba3a38e8b758a728b41d7328b2d55468abd7f1f8a3756d48a27218589c6b35389a7702b898a895a896a88e789297d8b
  | 5, 21 => 0xa1a6ab1aa182cadba17a15f5a1357652a0ec8c94a0b86825a0a3c4f2a0394a55a0336e8c9fdca0799fc416e89f539aee9ef7ca549ed0c08e9ea01d939e9636349e6ea6f29e679a959e4853a39e3d16699e0cdb479e0561a69dd980d69d7f13f79d760e779d6e766f9d6af1a69d57557d9d3b6c2c9caf8c629c5039819c4ffaf39c4236bd9bff6c1e9b8842ac9b5649049b50cc859b2426be9b175fed9abc19289aa1880b9a49bc859a24c4a79a220d2b999831e59969faa9994425329937257c9904281d98fb4f35989470fb98939fdb988731319861513a983b04bb982a84f397bc313697b1d481979e50dd9794f96b97910dbb978fbe72973974ba971309b0
  | 5, 22 => 0xaf9d34fcaf9b47faaf8742b6af580d52af2af8d7aed5453fae9ccdb8ae7168c6ae00d8b0adcb99c6adbd153dadb07144adac9575ad705dfdad4afd06acab49c5ac22aeebabfbad5aabc3dfb0ab11d1adab032fffaac07aa3aa2ec0a2aa1eac2caa0b1735a9d1948ea8e5f60fa86dc6daa80e3664a6fa3606a6914255a68fbc98a61910d2a6053a8da5ef38aea5ea235ba5ea075ea5d107fea5a78a07a55a62a2a502640ba4fe9e20a4d97e46a4b99620a4a43f5ca44c0686a445e67fa4288791a423a29ca3f8e02ca3ef336aa3e37392a3d67593a3aa2aada3a79412a3979ed3a3724111a3285f09a28a7356a2635c43a25e7fe6a244a026a2131840a200ee40
  | 5, 23 => 0xba3f2682ba1efcfdba01a7ccb9c9d5b4b9adde5fb9a2ff5cb98c2b68b93c00e6b92f0b5cb92d84efb919af55b9151a11b888739cb86e537bb8696e9ab866e309b85f676cb81dd636b7f060b8b7dd73d4b790aa5bb74c826bb73fd33cb71f3943b6cbc3f9b65ae3c5b5b319e2b5a2e3b5b58da186b582e8d9b524c170b50b8a3fb4f8852bb4eb3a1ab4e7bf46b4e684cbb48f7014b478a29eb40d5cedb3b99276b374314db3585bb5b3171d8eb29d9755b2641c0bb216fa07b1b3fbdab1a7def9b1870f5ab1806c2cb1589e90b11e0c13b1172c36b102650bb0bd3798b0a27b4ab06f5dacb021c164b0219070b009fa3cb007e7aeafe39044afd58e33afc1c9ed
  | 5, 24 => 0xce7121c3cdb06bcbcd31c73acd2e47aaccc2056dcbd538a2cb5f473bcafcc21ecaefc53ccab52c43ca9a05a8ca7709e2ca3f0c08c9d93c9fc9cfadb1c95e20cec79815c6c73eb928c73cb1b3c5f5df4ac5f119c8c5d060e0c5ccc3cdc541ff97c4a93abdc448e21ac3dbbdc4c39f98adc36acd79c2d672b8c2ca59c6c2774654c227c708c202499dc1eb8486c1d68de0c1a2535ac198a5fcc178caa6c1752461c14803eec1468849c12987ecc10177a3c0f65fd4c08c5fb4c0832e53c0789e8ac043c92abfd565f8bfb7ce64bef79fb0bedf26eebe4430a4bd59d1adbd233f84bd00a0f9bcd1ede7bc18358dbbe1cc32bb3a3aedbb2c46b1bb21b259ba8e3207
  | 5, 25 => 0xe783748ce614233fe504b41ce4e1b5f1e4b4d0fee43b68c9e42dfa14e3d3f1f2e379078ee345a2eae1e776efe1e75909e1b76c24e1932973e15ca684e144113de12688e3df5b7c83ded368b3de368b7edddf258fdddb2f48ddaa3b3add8ad386dce7b494dc2a630edc06d9bbdb9dce94daac9788da228fa8d9041b05d88b0fb5d7d37490d7ae85fdd6ed09afd6e30c6dd6d46d57d62cbd13d545d54fd5284cf5d51efff1d508e999d4d36dbfd4ce3801d3cfcdc0d378fa9ed35fcae1d2b98445d2b89929d260bf04d1e2bb8bd1d8b68cd19d5a62d1403b85d0cd42a2d0a04940d091eeedd030f2c0cff3da43cf6a048ecf5c8aa5cf0c8049cf08a798cf00ca50
  | 5, 26 => 0xff997f6bfadb5e11fa3a7a6ff9e239ebf92aeed9f6da2c01f51e84baf4ec1a8af37e1a6cf344cdcbf31a890ef1fb3a09f0b290bcf049d89def713645ee95ecdeee68386cee472439edca522eeb8261b2ead877c0ead3845dea6088e5ea5a07f6ea174fb5e9e38f64e9cafa1ae94dd4bbe9423472e86f7e0de82edeede7d07fa3e7a4c106e7962a82e78487d5
  | 6, 0 => 0x576d4360551f826053ff4f80531e5590525443b051b009304d9b08304ca23c104ad65a304ac3d3b049382a80469431a046910f60463fce504618c3e04427d9e0431f3fe042c5261042a2e470406912303f3e90603af9b2e038e1cb103889f9a038420d20342942a03373e230327629f0323eb3002fced7702ba013b02a602f6028d8a6c026b4288022b678d021a32fa021a0830021146ca020f275b01e216a801bdf15501b603c80190d498019047bd01719af3015c6f6101258e33011cc0a8011a03a60108742c00f8550000f6b6ce00e2729000d3cb8b00cc9930008d3f38005eb936005be59c0050006a003e7e2b002ce2f0002ca7c6002c021800105047
  | 6, 1 => 0xa629b5b0a598b970a4f965b0a4280d30a3946ef0a190d710a1102850a0ed7b909f4e94409efc0b909ec318709d1822e09ab973909a2140a099b034a099203e90991da160970e87a0963e0b9095d185009596e0a092cab4c0927652309254cfc09248db10921c3860905332708fc024808ee5f5608edb31d08ae050f08aa847408a031c80893433908921235088b34f50874ceed085febcd078e20130787323b07714db407700e3a0768e4c1075af4400715808006e7db2b06e2dcbd06ada57b06a72c5f067edab1067af48406799a1206537814064bcb4c0623e2d30617b51905e37e8a05d4d86f05c7104f05b4052905b3508b05aa3ee105a38438058c3e32
  | 6, 2 => 0x108ce02b106864cc10573e69104e4223102d35e810262df80fa46e150fa24eee0f73ab030f6a5aeb0f4f57250f46b6b60f3f0f830f3661320f3583790ed1994b0ebc3a320ea8fe420e817fa00e5af45c0e572a460e1569fa0dfd82790dd465590dcc620c0dc4a76a0d9ff5990d955c290d8c975d0d8b574f0d874cda0d6fd6e10d59defd0d595f530d594e680d53accb0d36c4cc0d3486770d2deb8d0cd6b6c20cacc9c70caa99c80c9c55340c54c0050c3d23900c38be990c1521d90c11a2fc0c0072cd0bfe31b40b8286f50b7fe02e0b731f980b7065a90b70506b0b0ae2730b02ef710ac185ac0abdb1d80a9fcaa10a9fb0060a98214d0a7c10cf0a66e94c
  | 6, 3 => 0x15c3af9e158ccc5415718516156358d615622bcc1542091b153c7c43151563eb1508aa2314d5c95d14a0b15a1499c52c148b72fc147d4920146df2b714691c281468edc4146641a11454d5a2143331d413f84ed513efdd5113e56bcc13e1e8cd13b469a713a73293139792b913904f63137a57861370a182135fd4eb133e03fc12f44c1b12de679412d91a3312d8e15b128d66fb128acd4e1280130f126c4ef7123a5779122c8d91122b63fa12184d6e120a102a120399f311e1d20a11d2e96911d1dede11cc8e3711cb140611bafee811b84ae511b51add11b456711187e5f4110ba9e7110a92fe10e3ee1610c22294109f5ec7109eff3910975659109019ad
  | 6, 4 => 0x1b65cde41b3105591b2037941b0fe71d1ae259521ad4fb301abd542f1a97ee6d1a94ef311a8e1e561a7671381a74fa571a5821c71a3eb4f81a35ec6d1a3590251a20a81e1a1803f91a10f39f19fe43a119e1154619de084b19979c3a1991fa9d19793bc0197221b91970b35e196db557196c395f194266c41912fc0118fa7ae318f4729e18da422018d0f23418a3deac189b056d188d04ab18877cd318734788186ea13b18674ff318406f58182f5a9a1796af07177f588e17796c9017694329174500a11732a0a917327fd51725a0f3171fab5b16e36efb16da5d0816d72aeb16bcb693169bc052167b2a3616531dc215e9369315dfc6a115df77e215c7fb38
  | 6, 5 => 0x204cfb5d20272de81ff21fe41fee193f1fd607a41fc69b7f1f980f241f9526911f7ad0cf1f6dcaef1f5925471f4f0e911f4e1a511f3c3fea1f32e3c21f2623591f18947a1ecceecb1ec56d8a1eb61a391eb258871e8d83131e7bd5871e6adb631e43c5491e3e24361e2d61cf1e1a18021e1924971e102cb01de947ad1de7205b1dd968d71db907fc1dab1b571da6a1521da005c41d839de91d70b7a61d5f1f0b1d5c6bec1d3543331d3324671cf4ffd41cf39efd1cd9d41d1ccaa7091c49b9a61c2b91e01c27af9b1c1b12181c047c1d1bfb56be1bfaf8f51be62d301be09cc01bd3441c1bb6957f1baf44f01ba1a5581b9345891b7d5d551b71f2981b6fe828
  | 6, 6 => 0x264af73325d214ba25c9986325c1622b25b1078525a2aa0525838863253c66e62538c7512529cf2d251f9baa2518b74924d9f81624d9533f24c7c3de24b27a5e24ac9c12248bbf1a2489b0ef247e8c3623d4f99b23c5c68023bb445923ad8938238d974c23899f80237d17842371092e2348de19233cc94c23279e4a2306e36c22fb046522fac6a922bd7f9b22abc0242292bad322860cda2229f4022228958c222715d5221bee122201fd7021be149321b9cf3121b99f9d21b53aa621a7f8cc21994e852197c5a42188cebd2182a4fe217aca152175934c2142632e2100409920e32a5020aee9652092ca61208ed9f4207e6375206c2ea5206a01f720675816
  | 6, 7 => 0x2dd170b82db3ff012db3f0242d6957442d315d8f2cf5e89d2cafcf8f2ca21d002c8b492f2c5a14072c4ef8b42c4877812c3afcf82c37f7b92bba153d2bac147b2ba2c2622b7939922b1012cb2add0e2e2adb6a2a2a98c4e92a63c2a82a34818f2a01fdb829e8ef6729e43b7329e28a0229de22a229d5fdac29cf693b29b694e729914a162972b2de296887742967aa10294835e029329a2828ef226428e86c7328e0a8cd28bde8e728aef61a2872754f281d0f6f2804d6c027d4069d27bd6ae227b6d38627b50cc02799897c2795dc142791ed1b27882bf8275a426a273e44c22720a72427078f3826e975e726e39bb326af687a2664c1e6265a7ed12658a77f
  | 6, 8 => 0x345c3c44343a77823409ff2033f8519433c8943e3396f5bd338667e63341fc55332a7f1f330c6d7e32ff06fb32f551bc32ed33b332e6bf9c32db59a432cd4b1432c689f832a64c3c329adeda3298cca33287db84321e36be31f9e0a231b9265c31a80ded31978e253177acd9316aaebe3161ae49314bb024311f4971311e216530d817cc30a0816f3095d46e307b20c2306a62c130682679304eb647304711f630208c4630146a7a2fd9cc532fb0cf312fa5fca32f8ded842f86dec12f85c3f92eeea4972eea31642ee66a542ea7cc4c2e5522512e4d6e412e3ee6f02e38a7df2e32161b2e2d45f02e26d17a2e2551c32e1e37da2e0152802dfe9ca52dd20bbb
  | 6, 9 => 0x389c7a31387cd72b3858689d38547c95384e491d3848d83a38480a0c383633a738128837380b2c39380242eb37fc093737f8630f37f0234337ed876937cbabe237aaffe9379eb84037917ad3378eeb79378b29c1375b8e353743a08b373a90a0372d0942372a7c5d36ec77c336d23b2136ca673136ca452a36a999033689283f368057fd3678605a36592b57362305b23614870d3602dd7635f56ada35c9f92d35c9776a35b2248f35a79b7a359822ed3556152b354fe8a03545f5b93543178c353c831b353afde2351b2080351221f1350faa34350a18a034ed2cde34d5a15434b5503c34b54fc0348eaec13483af6e3471eb10346ee1de346d148134631e0d
  | 6, 10 => 0x3f1f0c613ee7af673eaf16353ea163cb3e93119b3e773f083e48b9c53e3a64f43e2f8cac3e21b5f13e207f3a3e10334d3df77bf03deb5fbf3dd787ed3dd129503dd0e4a23db7d4b93d95ca133d9484743d8a7e9e3d7baec13d721ea33d6a11b53d63839a3d620e683d442c463d223f5f3d0c14313d0790503cce54dc3cabeb223ca537a53c86ebf83c3c3ff43c2bb8c83c0cc0d13bb004033ba4856d3b6856243b303f923b1348863b117e983adf63a63aa69dd83a8fb9123a5e06463a5cae2b3a3fa0523a3a9d8c3a2d7f2a3a0c6b733a083b273a03936439ef37f339cf659639ce784a399931be396e6c60390e198139020acb38e071fb38b09ce138a7345e
  | 6, 11 => 0x45dc1ecb45d3458c45d1d68045c71c4145bdf29045acba3245a217f245866252458493dc45800305457d11b14560307a453da5054510f1e944e939b744e325f0448e1bc9447bfe15443cfb7b43f898cc43bb62fd43b523ec43a34d87439c781343986bba43306c31432d9bad4318b88d42ef550542c99c0642c69a7542bbe03642ab7d4b42726185426726bc42296535421f50a94207c53c41ca935741454b464141537a413cadbc413abf09412cf1fc411f3e6f40fa423340f7eb3740dc655b40cba124409fc07f40944442406ca63e401d7b454016a7b3401483203fdbfbbe3fccda6c3f95b07a3f68b5743f60ea063f477bff3f4142c23f36f9fb3f35ba02
  | 6, 12 => 0x4ca6f86a4c77c2034c6505174c6215484c0a56644bfabfc04bc13e3c4bb0be744b99bbef4b8db8e94b6c2bdc4b6194314b4921824b3860784b2ab4b24b2417874b11a8f64b06b5ff4afc4dae4afacaf74ab779ef4aa72b784a8c26414a7c03c74a7174544a48afcf4a0f37594a03bfc54a002b7b49eb5deb49dac67449d2a0f2497787094975147f494facb1493e937a4920331948f1e29248ccc04748a3479348836e3c486d7fa74850cc0c484a02d047f8e99947e8918347c3ced54791c5ee478c2451478385df477723644767d2aa4766bdaa4737014e47290ef04728c387471dcf6b47182b9746f883ba46d06b6c46bb4d4f46a7b41e469a2b4b464470a6
  | 6, 13 => 0x52dc227452d4f05d52cd234452c5e8f252c357c252b701de5298bb945295dd67524a6ceb522921f85228672f5211935e51a864c751a1281b518fca97518ed15351814ea05154eee2514e6cb3514b8e635139b881512fcc7150e5c95750d77a1950d4a3db50c12a9d50bda5d450b8416650b30dda505e5bb850501df15024e47b50218ce6500e9b294ffc27244fe2a7b94fd137024fb99eeb4fb416ae4f88e7804f674d0d4f57ba8f4f4e51d14f0c0ed24eee29bd4eed7ac54ed4aaeb4ed087344ea4d7ab4e9da5cb4e914f8e4e5a5d934e5159fa4e2d804f4de777ad4ddc983a4dd4ba5a4dcde69d4d9877ed4d87a8464d0b67864cf9e0f64cf7230f4ca9105a
  | 6, 14 => 0x5a3a40425a2ff33f5a2e28bc5a2c0c4c5a0b895159ae457c598455f659485b1d5901dd6b58fb18b958f87f2158f1d00358edd83758ec006b5830b9c95828efbf5825d67958040f3c57d809c157d22adb5764dbae5720b681571dd854571c02cd570fab4e5700be8756fd873c56f541075699bb65567653e1567467445619b89155f8426955ef288255e3112755e29c2c55ce3aae55ab2e785587bbaa551ad0d85513424154fbc0e454c9ae3054a95fae549b8cb3548b65f45477bade5459e4095459a8be54582400542e10695420ea9a5417dc1c5410c6c253fee2e753ea28a153a246ff5378ccf7536abf92536a89085366037953547831533450c653159f31
  | 6, 15 => 0x60c3122b60a91d9260784b956070df0a606827d560568cc1603ee37b603b1d045f3ab2cd5f2a33055f256a725f16e8875ee4a8225ed9e9945ed288e25ec4dce25e9419555e868cde5e61af6f5e4ca52a5e4c13535e4579465e40a2b75e3a34e55e0d4bc15dffea495db2fbd25d9084245d8e94895d769ec05d4caa995d4b50b65d49ab5d5d43b6095d3a2bfd5d36ef385d2b39105d158a8b5d08a05e5ce2df205cd34ba35ca27d795c9ca98a5c8e6bc35c6442a35c5a95315c20f58b5c0de4495bc015fe5bbd37d15ba21d045b9f2cc45b5a05995b4fc1995b361aaa5b315dc35b25c0045b244a235b08402e5add44795a93251b5a82bf615a7ab85e5a3da4e7
  | 6, 16 => 0x67e25fea67cece7667beedf5678e0f6b6779bd42677984d9676e39606733f8b3672b5cf0671edd42670c46a466e366c766e107e366c7da5a66c028b966ae24116687703a667211096671aa26667079e866440768661f6d8b65db0a0d65cf652365b559b46578a3316561aa91653e207664f16fd664d0aa3e649e736e649acfac6478f732641bd55864049ee363f8fb7863a80f08639dd3a963831814637375ca63508bcf63338ed9631c144263141d7a6303636d62af5bb5629685a462834ec4627c153d6274c33a6235ebcb6233790d62014e9461e355b961deba6f61afb57761acb03861a18f4e6186d271616127b161423f3f6135b50161267c54610fc96b
  | 6, 17 => 0x711ce1eb71053fa570f75e9b7068ac50705c42e47042ecb5702702117001eef06fe3040d6f8a44076f80445a6f6511a16f336e046edf89186eca8d4e6e9e543e6e8a921d6e5a87dc6e552a7a6e5160eb6e36e6ec6e2441e56e2091fd6dbcc28b6dad69c56daaec266d9b8c206d4d81156d09ed1e6cef62786c8b8b0c6c81ec406c2770c66c1637726bfdce5c6beacc266b5d46356b44db476b37b3286b10d6b46adaada16aaf4e376a974ce56a09859569e39a5d69dd77c469d19ade69c3c03669933dbb698d5e196967ddc86956d52f69174037691564c268d5cf9968b6b4d4689735c8687b766a6872a0216820f5b267fe672b67fe63d067fb85a367f9f153
  | 6, 18 => 0x798dabdd7960aa2479202cf978fa19dd78f38eb778dc498a78c1b7f37897dff57894ec547861fc3278268564782094dd781bcb2577e5eaf677d5853c77c5aea8779b9407778f46e5778d04e47788b5fc774fc68e774610bb7721d0ad76e7a1e576cd6f2c76c942d876b1c905767f60a276409e12761d4bd87603baad760343f475bc231b754ecb307546719274f5078874ba76cc7493c4e074683ac374581702744272707417ac3073f9c19173cb52b873afe8eb73967d587381a0e0737da55a7361641573356207731b1069731b0dba73163cf4730a82927256b484721d1e8d72143ea771f96528718f2c8e7176df1f715fb2877153d6b571214bbd711efa19
  | 6, 19 => 0x83522d7f82e5501482d4b5768288048e8286692b82703dbf82314d89818d1902817c9828816aaef38148eb5681310fa18130fb408123a16c810d456080fcdfa680eb0b8d800aaa397fe956937fe38c407fb20c447f7d78bc7f7370107f67f87c7f482ee87f4346147f361b947f26117e7ee0f7c17ea7427c7e3555f97e204eca7e1865617ddc4e047da9529c7d5f998f7d5d4a317d1e670b7ca497fb7c61dcbb7c5cbc717c2d82967c1c17347bf4df697ba149027b6f14b47b47bfe97b360c1d7b32f6e17b14a1d27aac80d07a9e16917a9628b97a9619937a7dfeeb7a59ca247a511c177a22a14f7a1a64ce79f7abfd79e9f5a779e0556e79bd051079ad5b0c
  | 6, 20 => 0x8ba6464e8b939b4f8b8e71108b7707c08b7357d88b4eaf9d8b42871b8b382a688b1e06998b134c5a8ad960548aad39468aa4b7b38a65208b8a4aca2c8a250ff68a1b1f3f89bac38e89a9368c8995157d899352058980ea2f8970b1b1895ee12088fba1b588f95fb488c4ecd588b8b0e888a5a3e6889b0a43885d75fe885564c387af16c68747e9818715e09a86dc249a86d0ad06869a76c4867df8a4867c16e28679221586289574861f313d85f7a37c855edd95854e09e98538fc6285356fb984e5d0f284c0d86c84af8ebd84a4d47e8493ac18843c374b842b8cb98403fc7a83ef8a1083cadfd183c570fb83c36a8883c33fc383a55955837b52b48373639f
  | 6, 21 => 0x967a6002961dee9596129cd795fa649f95f9bb0a95f88d8495a917429588391f9586a2119581d93c9560084d955f124595412c0e9522cd01951aa72494c8d87f94b96a75949e622a949ab242944cfcf79431754c93b9875c93b9453a93a9ea45939838559338f292930efad8926630e5915465c99141bdd1912fa9d7912db88d907b02ff906dc8d0904291b49034cc2f902165729003becd8fe3a7278fc0c2568fb963ce8fa97a5f8f8041d08f4fefde8f3675dc8f1303488ee83b4b8ee38c028ee2ce048ed4635b8ec652608d84a4218d7c57eb8d4b93328d3b2d788cea9a2d8cd30a358caaeb148ca9a5d68c741fe48c11c50a8c08ceab8bf3e4378bcfd2a2
  | 6, 22 => 0xa160931aa15f84a5a15e443ba0dcaffca0d90014a09dd9d8a089bbd3a06415eca06355aca038fe88a0171103a0134f4ba007efb1a007cc22a00511849ff879cb9f459b2b9f2db08d9edaea959e9636349e92f0169e6bbdf79e6ab1549e4eccc49e3d16699e3a08509e0e02b69dff4cd39dc93afd9dbefabf9d8377219d12b64b9ce67fb99ccc103a9caf53bc9c86b5a89c6d09759c6832e69c07a00e9bba58149ba783739ade20459a82062c9a15de499a01d61b99cf3629999831e59947a5449919da8e98d355de98d0d4c998af1c099891de1c981977ae97cf90bd97cb907497b2bbe897ab463e9792f4ad97583902973cbb829713667296e071b896c48145
  | 6, 23 => 0xaea77062ae877c75ae341e43ae2a69f2ae139ac8ad6f30f1ad566d0dad34ee19aca263beac4619f4ac034d72abf6d5b3ab750991ab59c343ab2c082aab085ebdab032fffaa86f91fa988b4c7a9648ae5a9450f0ca93cbea0a92d25afa8fd3c71a8c6c178a8bef18ba841be57a82c262fa7f77d8ea7d30bd6a7cfa189a7c23722a7754e8aa6f5d577a6ec8036a6c5ebfca62c788da60b8ae6a5ffab93a5fa49c8a5a2bcdaa59f1bd5a595bdbba58d6115a50f229ba50b9da4a4d9ca20a499d453a4562007a3aad30ea3a79412a39c8ccba31a6295a2fd977ca2a985a3a2a44eeaa2701e28a26effaea2608007a238b271a2080f4ca1baec9aa18e14c9a162d51b
  | 6, 24 => 0xbc0d885bbbe5f767bbd9db36bbbd772fbb687a4dbb27bcd6bb1c00d8baef0d8dbac71d3cbaab25e7ba851f3dba6a0e5dba02d736ba021997b90e3b41b8ef085eb8eda840b8c1ccaab8bb1d8cb87176ffb848e7a1b7dd73d4b7567ef3b7128b93b6c6d4c5b6b0616ab690e62fb685ad97b63bd8edb627fae1b5ed1a3ab5931e7cb5612223b51e564fb50b8a3fb4aafeddb48f7014b485fc6db455a33db3b99276b3aed837b374314db334bc0cb32f5102b306f656b28be54fb255e618b228f2f9b1ee1d11b1d7d23bb19fc2d2b1538099b11ed7f8b1107a65b0cb2f62b08a9207b05f4622b03816b6afef603dafa55fd2af9b47faaf8742b6af6eb04eaed32463
  | 6, 25 => 0xccbca7cdcc122b8acc11b004cbc8bb1acb74516acb6ba8d4cb5c2bd0ca319b63c9f28bffc9ace7e6c96b58a4c90077ffc83ba284c7a703aec72311b3c71c8f29c6d5942dc6cfde41c68a05b6c5f72b73c5551f13c544b959c4faccecc4e4d199c4bd01d4c47b5521c4435b42c435ce79c418b1d7c3e14e01c3c051f7c3afd22fc3880513c3768eaac3297401c329394fc295ed84c186e731c18091e4c14110b2c10f05c6c0b515ecc0a49624c041011fc020b920c00f0ebcbfea4fc5bfc260efbfb7ce64beca3321be3faa1cbdfde881bdfaae7bbdd25947bdbcb1ebbdaedf40bd51d3babd1a847bbd053476bcfd113ebce1ce48bcdf13babc430349bc1dcfc6
  | 6, 26 => 0xe52f0c76e4a748b1e45dd46ae459a6e4e45355bde44fa5d5e44969a5e4285a08e353b3c8e351afc9e2c3367fe24158c5e23f0f11e1e776efe1692dd2e06a90b4e01174bcdfd0b03bdf353dd1de3ff0f1dd40f50adcd72b71dbdbf823da669169d9ba8e7bd97e5a13d8e63bddd8bb4028d89be6b8d841d368d7b047e4d60de367d5cb7f89d548bf18d50c53cbd48cb3fbd485b136d45d1269d4199aa0d3f53553d32b1073d3094c4fd2d45d5ed2d3d01bd259bfa5d23d830dd23cf821d1e7c81bd1c4e463d15427a7d0b1d339d086af27d0836d86d08216ddd05607b8d03aee04cf6a048ecf68bd01cf67c1d3cf1cec0fcef097cece8f24bfcd861014cd400c41
  | 6, 27 => 0xff1d491ffd4b57dbfc6555fdfb7a81b3fa283661f8d91680f88a5cd8f7d77389f77cca8af714c507f55e3373f4525c30f42597fdf3fcbd4af2b8d6b8f29e7071f1afd844f02695f6eedc27feee20e864ed4fb472ecf14077eceec67bec7801a0eb8bf81feb7e8e9ceb574f7eeaddddefead8d5efea53881ce8ea3984e7a4c106e711370ae6ffadc1e6f53be6e6215e4fe5d0dfdfe59ab04fe5520ea9e54c94d0
  | 7, 0 => 0x203987721f67255c1f65d2121ec0079b1ceee1c51c69f4651c2b91e01c2883c71bc5544f1bad76361a901e091a8e1e561a20a81e19c45e541912fc0117d2f667175753111598ad3115862d3b1464c7e8134e83c4128d66fb11ac5fa511785a74109f5ec70fef5db80fb6f6d10eb3e30d0e72666b0e6d1e690e5af45c0e5744740e310d2b0e2ff8a70deeed580d6ebd470cc750e90cb688a20bbf8ee70b865eda0a625f7c0994c1c5093102920921fd800921c386090c821006e7db2b06a72c5f068985ba058c315d0564f2f40489176f03b10fe60323eb30030c6ee302ba013b029e0a340259b6e902394038021a083001dfea1000c68e68008d3f3800591830
  | 7, 1 => 0x413a1e744117d9d83f6af7753f6479383ea163cb3e93119b3e7591563e70bac73de9876c3d45a29b3cfbeaba3ce606333be970a93bbbf5103aeb8cb53aa69dd83a9ef4f8397b49a23956f5c4385ec8e5380242eb378eeb793483af6e344b04db33a9b2a932f551bc32e1ee1c31a80ded308138b12fab22d72f4793972efef5dc2e9b21472dd9fd012d67b4132c72e1272c4877812c18e5692b7939922b1012cb2afe556d2adb6a2a29dfe903299f5f70289ce540277fe52827797ab82683c86d25f3c55f2476f5f62474b238246fdba9245bffc023f69cd22395a0e32344c37d2313ceb722b211b621af24e52169762d21649f9e2094c3432092ca61207b194c
  | 7, 2 => 0x670c46a465de997d64a55690641c84cb64195bca640d73a763760aff61acb03860ad68995edd3ff35e119dbf5dd032dd5cb73f135bafac8c5b9f2cc45b25c0045a4eb0955a1c091959f7ac155935bcbc58f87f2158f63c6558f1d00357d9aa5a57aeab8f56fd873c56c48a8d55c1b3dc53f08e0653c2227e5366037952e18de051be7225519c681a518fca9750b6e673505612b14faa48a44e066d0d4d0b67864c9a59724bc13e3c4bbcd9454b3751b44abbda994ab1230d4a19b3304a002b7b49dda64348534c1b47f8e99947e1077647abd11a46fc9e734602f55d45d96f514543429c451122b944c40fa444a0950f43fa8ddf42ab7d4b42a2a40c42380691
  | 7, 3 => 0x93b22b15929fdabb92590b0991e1053f91784a87912c7f739113e5438fe0d38a8f8041d08cfcd7c28cf801338b8e71108a8ad0ab8a001e7389645a89895ee12088fba1b58850daf38747e9818715e09a868989578616d1628420fad981729c497eb2c7de7d6da2187d3bef657c3005ce7bd9fea57a007ffe795292f678cfe2db7797f180778f46e577597b31774fc68e77130625757f62b2752bb6267493c4e07407ca1a730a8292727426a7721ce74f6fe1fc7f6fb458d16ded187e6decaa006dc3019c6dbcc28b6daaec266d7f33c86d558b646d3819ad6d380ad06bac95bf6b848a006aa2178c6a0f8e0769e39a5d69872959691564c268b6b4d4672497d5
  | 7, 4 => 0xf123dd7eec490353eaddddefeab2f7e7e3c07e07e1f31a5ae021f484df9b2bafde07883cdc502ae6dc3b20a1dc3084fbdc186f85d9992e40d9921e6cd8cbbff0d736d694d6dc53aed5cd67f6d50c53cbd3d117a3d0b1d339d01a3397cf7e460ecdeaa29bc9e93b37c5564e21c3c051f7c2ff6d60c0b515ecbbe5f767bb78fa15ba1a343fb9cc79abb99e7f7ab81bfaa1b32afe92b1857134b15ef0a0ac2d6267ab45afc2a967b509a7d41196a7bde4b2a7a5105ea6b20936a60b8ae6a5a38837a566c7cea477e773a332f468a30732c0a30556d4a25b8bc3a1738f4da162d51ba10c80aea01711039d149ed099c1bf93990e5297987c99cd9762fbd796e8f65a
  | 7, 5 => 0xfdd207b7fb854e1df87a1212f42f1989
  | 8, 0 => 0xdf9b2bafcf7e460ebc640ccdbc5f363ea967b5099d544d89987c99cd9545ce889374a8b29113e5438c1e741e7d6da2187a230fa4771306257407ca1a6ecbae435bafac8c43cbfcf33d562263104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000c0000000c000000a0f0f0a0a0f0f0af0f0f0f000f0f0fc0f0f000c0f0f00c0f0f00000f0f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | 0, 1 => 0xe0e0a0a0e0e0a0ad000d000d000d00f0f0f00000f0f00c0f0f0f0c0f0f0ff0f0f0f000f0f00f0f00000f0f0000d0d05050d0d0505c0f000f000f000f
  | 0, 2 => 0xc000c000c000c00f0f0f000000000000f0f00000f0f00c0c000c0c0c000cc0f0c0f000f000fc080c080c080c08f000f0000000000a050a050a050a05
  | 0, 3 => 0xc0f00000c0f0000f0f0a0a0f0f0a0a500050005000500f000f0f00000f0fc000f0f0c000f0ff0a0f0a00000f0af000f000f000f00a0a0f0f0a0a0f0f
  | 0, 4 => 0xf0f000000000000f000f0f0f000f0fa0a0f0a0a0a0f0ac0c0f0f0c0c0f0fc010c010c010c0130f0000030f0000f0f0f0f00000f0ff0f000f000f000f
  | 0, 5 => 0xf00000000000000c0c00000c0c0000a0f0a0a0a0f0a0ad0d00000d0d0000101050501010505c0c0000000000000000f0f00000f0fe0a0e0a0e0a0e0a
  | 0, 6 => 0xa0a05050a0a0505a0f000f0a0f000fc0c0d0d00000505f0000000f00000030f0f00030f0f00a00000a0a00000af0f0f0f0000000ff00000f0f00000f
  | 0, 7 => 0xf0f0000000f0000c0f0c0f0c0f0c0ff0f0f0f01010101909090909090909f0f0f0f03030303f0a0f0a0f0a0f0ae000e000e000e00f0f0f0f00000505
  | 0, 8 => 0x505050505050505f0f0f000f0f0f00c0f0f0f000f0f0fc000f0f00000f0ff0f0a0f000f000fe0c0e0c02000200c0f0f0c0c0f0f0cf0f000f0f0f000f
  | 0, 9 => 0xc0c0c0c000000002020f0f02020f0ff0f0f0f000f000f303030303030303c030c030c030c0300f000f000f000ff000f0000000f00e0e0e0e02020202
  | 0, 10 => 0xc000f0000000f00d050d050d050d05f0f00000101000000000000f0f0f0f00f0f0f000f0f0fd0d0d050d0d0d05c0c0f0f00000f0fc0c0c000c0c0c00
  | 0, 11 => 0xf000f0001000100a0f0a0f0a0f0a0fc0f080f000f000fc0c08080c0c0808105010501050105f0a0f0a00000000c0f0c0c0c0f0c0cc0c050500000505
  | 0, 12 => 0xf0000050f00000500000000c0c0c0cd0500000d050000f0a0f0a000a000ac0f000f0c0f000fe0e000002020000a0f00050a0f0005f0f0f0f000f0000
  | 0, 13 => 0xf0f0f0f00000f00e0e0e0e02020000c000f000c000f00f0f000a0f0f000ac0d0c0d0c0d0c0d00000000f000f008080c0c08080c0cc0c0c0f0c0c0c0f
  | 0, 14 => 0x8080f0f08080f0f303000003030000f0f0f0f00000303c0c03030c0c0303f000f0a00000a0ac0c05050c0c0505f000f0003000300f0a0f0a0f000f0a
  | 0, 15 => 0xf00000f0000000ff00000f0000000000f0f0a000f0f0ac00000c0c00000cc00000f0c00000fc0c0c0000000000c080f0f0c080f0fc050c050c050c05
  | 1, 0 => 0xa0a00000a0a0000f0a000000000000000000f0000000fa0a000a0a0a000aa0000000a00000000000000f0f0000f000f0f0000000010101010d0d0d0d
  | 1, 1 => 0x3030f0f03030f0ff0f0f0a0f0f0f0ae0e0e0e0e0e0e0ec0c0c0c0c0f0c0ff000f000a000a00000050500000505e0000000e000000f0f0a0a00000000
  | 1, 2 => 0xc0c00000d0d00003000f0003000f00c0c0c0c0c0c0000c000c0c0c000c0cc000c0c00000000c0d0c0f0c0d0c0ff0f02020f0f020200000000f0f0f00
  | 1, 3 => 0xa000a000a000a00c0c0f0f00000000000010100000101f0f0f0f0300030030302020303020230f030f030f030ff0f0f0f00000500005000500050005
  | 1, 4 => 0xc000c0000000000f0a0f000f0a0f00c0c0c0c0c000c00303030003030300a0a0a0a0a000a00f0a0a0a00000000f0f02000f0f0200300030003000300
  | 1, 5 => 0xf0f0f0f03030000f0000000300000000000000f0f0a0ac0f000f0000000000000000f0f0a00f0f0e0e0000000000f0000000f0000f0f0f0f000a000a
  | 1, 6 => 0xf0f0f0f00050005c0c0c0c00000c0c80a080a080a080a300030303000303c0c0c0c0c080c08f020f020f020f02f0e0f0c0f0e0f0cf0f0f0f00000f0c
  | 1, 7 => 0xf0f0f0f01010f0fe0e0e0e00000000e0e00000e0e0000505000005050000808080808080808101010101010101c000f030c000f03f0f0f0f01050105
  | 1, 8 => 0xc0c0f0e0c0c0f0e0000c0c00000c0cf0e0f0e0f0e0f0e302020203020202f000c0000000000f0f000f0000000f0000f0000000f00f0f0f0f0c0c0f0f
  | 1, 9 => 0xe000a000e000a0050005050500050500000000f0a0f0a30f000f030f000fc0c0f0c00000f00f0c0f0c00000000f0f0e000f0f0e00f000f0500000505
  | 1, 10 => 0xf0f0c0c00000000f000f0a0f000f0ae0c0a000e0c0a00c0c0c0c0c000c0c3020302030203020000a0a00000a0a00000000f0f0c0cf0e0f0a0f0e0f0a
  | 1, 11 => 0xc0d0f0f0c0d0f0fc000c000d050d05c0808080c080808a000f000a000f003030a0a03030a0ac000e0a0c000e0a303030303030000a000a0a0a000a0a
  | 1, 12 => 0xc000c080c000c08e0e0e0e0c0c0e0ec0c0a0a0c0c0a0af0f000f00000000a0a0a0a0a0a000ac0c0e0e0c0c0e0ec0c0e0e00000000c0c0c0c0c000000
  | 1, 13 => 0x30f0303030f030300f000c000f000cf0f0f0f000c000c00000000c0f0c0fc0c0c0c0800080000f000f0c0f0c0ff0f0f0f00000c0c80f080f080f080f
  | 1, 14 => 0xc0c0c0c0c0c0c00f030f0003030000c0c0d0d0c0c0d0df0f00000f000000f000f000300000020f020f020f020ff0c0f0c0f0c0f0cc0c08000c0c0800
  | 1, 15 => 0xf0f0f0f000f000af0f050500000505300000003000000c00000000000000101000001010000f0f0f0f00030003f0f00000f0f0f0000000000f000000
  | 2, 0 => 0xf0f0f0f0f0f0000303020003030200c0c0c0c08080c0c00000000f0c0000e0c0e0c0e0c0e0cf0c0c0c00000000f0f0f0f03030300e0e0e0a0e0e0e0a
  | 2, 1 => 0x505000505050005f0f0c000f0f0c00a0a0a0a0a0a0000000030300000303a0a080a0a0a080ac0f0c0f080a080af0f0c0c0f0f0c0ca080a080a080a08
  | 2, 2 => 0xf0f0a0a00000a0a303070703030707c0008000c000800f0a0a0a0f0a0a0a0000f0f0c0c0f0ff0f0f0f0000030f00e000e000e000ee0e000000000000
  | 2, 3 => 0xf0f0a000f0f0a0000000000e0e0e0ec0f080f0c0f080f00000000f0f000f00f000a000f000ae0e0f0f0e0e0f0ff0f000003030000f000f0000000300
  | 2, 4 => 0xc0c0f0f303030302020000f0f0f0f02020202f0f0f0f01010505e0f0e0f0e0f0e0f00000000f000f0fd0d0c0c0d0d0c0cf0f0f0f0f0f000f
  | 2, 5 => 0xa000f050a000f0500f000f0f0f000fc0c0c0c0d0d0d0da000f0f0a000f0ff000f0002000200c0f0c0f00000000c0c0f0f08080f0ff0a0f0000000000
  | 2, 6 => 0xf0c0f0f0f0c0f0fa0b0a0a0a0b0a0af0f0f0f00000a0af0f0f0f00070007f000a000f000a00f0f0f0c00000000c0c0c0c0d0c0d0c8080a0a08080a0a
  | 2, 7 => 0xc000c000c000f00303000003000000f0f0a0000000000e0a0f0a0e0a0f0a504050405040504e0e0e0e0e0e0000c0c0f0c0c0c0f0cc0c0c0c08080808
  | 2, 8 => 0xf000c000f000c00e0e0c0c0e0e0c0c303030302020202f0f0c0f000f000ff0f08080f0f08083020f0a03020f0a00000000f0f0e0ec0f0c0f0c0f0000
  | 2, 9 => 0x300020003000200c0c0c0c000c000cb0a0b0a0b0a0b0a200020002000200c0c0e0e00000a0af0f0a0a03030202c0e0c0e0c0e0c0ef0f0f0c0f0f0f0c
  | 2, 10 => 0xa0f0f000a0f0ff000f0000000a00f0f0f0a00000000c0e0c0c0c0e0c0cf0f05000f0f0500c0f0c0e0c0f0c0e303030f0303030fe0a0a0a0e0a0a0a
  | 2, 11 => 0x100010001000100c0d00000c0d0000f0f0f0f03000000505050005050500f0f010101010101f0f0c0c000f000cf000f0300000303f0f0c0f00000000
  | 2, 12 => 0xa0a0a0a000a000a307030703070307c0c0c0c08080000303030303000300303000303030003f0f0f0f000e000ef0f0f00000f0000f0c000000000000
  | 2, 13 => 0xc0c080c0c0c080ce0f0e0f00000000c000c000c000f0ff0f03000f0f0300e0f0a0a0e0f0a0ac0f0c0f0c0f0c0cf0f000a00000000f0f0f0f0a0f0a0f
  | 2, 14 => 0x202020202020202a0a0f0f00000f0f303010103030101c0d0c0d000500055050f0505050f05f0f0f0f0c0c0c0cc000f0000000000c0c04000c0c0400
  | 2, 15 => 0xe0a00000e0a0000c0f0c0f0c0f000ff0f0f0f0101030300c000c000c000cc0d0c0d00000000f000a0000000000f0f0f0f0001000100000000d0d0d0d
  | 3, 0 => 0xf000f0a00000000f0f0f0f0c0f0c0fc0f0c0f0c0e0c0e10f010f010f010ff0f0f0f000f030fd0d0c0c0000000000a000a000a000ac0f0c000c0f0c00
  | 3, 1 => 0xd0d0d0d0d0d0d0d00000000f0f0505003000300030003c0a0c0a0c0a0c0af0f0f0f03020302e0e0e0e000e000ef0f000000050000f0c00000f0c0000
  | 3, 2 => 0xa0a0b0b0a0a0b0b0000f0f0f000f0fc0f0f0f00000000f0f0a0a000f000ac0c0c0c0c0c0808f0f0f0f00030000c0c0c0c00000808f0c0f0c03000300
  | 3, 3 => 0xa0a0a000a0a0a00f0f0a0a0f0f000ac0c0c0c0c0c000c0000f0f00000f00f0a0f0f00000f0fe0f0e0f000f000fa0a0a0a00000a0a0000d0d00000d0d
  | 3, 4 => 0xf0a0f000f0a0f00000000f0a0000c0c00080c0c000830f0300030f0300a0f00000a0f0000c0d0c0c0c0d0c0cc0f000000000000c0d00050c0d0005
  | 3, 5 => 0xf0f0f0f0005000fc0c0c0c000c0000c0c080800000000c0f080a0c0f080ac0c0c080c0c0c08f0c0f000f0c0f00f0f0f080f0f0f08c0c0f0f08080a0a
  | 3, 6 => 0xf0f0f0f00050f0fc0f0c0c00000000f0f0f0f0f000f0ff0f0f0f03030202e0c0e0c00000000f0f0f0f0a0a0a0ac0c0f0c0000000050f0505050f0505
  | 3, 7 => 0xf050f0000000000c0c0c0c0c0c0f0ff030f000f030f00f030f0300030003f050f000f050f00f0f0f0f00000e0ec000c000c0f0c0fc0f0c0f00030003
  | 3, 8 => 0xc0f0c0f0c0f0f0f00f0005000f0005a080a0a0a080a0ac0e00000c0e0000e0e0c0c00000000d0c0d0c0d0c0d0cc0c0c0c080c080cc0c0c0f0000000f
  | 3, 9 => 0xc0f0c0f0d0f0d0fc0c0c0d0c0c0c0df0f0f0f0003000fc0c0c0c0c0c0f0c303030203030302f0a0f0a03020302f0c0f0f00000000f0c0f0c00000f0c
  | 3, 10 => 0xa0a0a0a0a000a0a303030303030300f0f0f0f030f0000f0f0f0f00000f0af0f0f0003030300a0a0a0a0f0f0a0a00000000a0a0000005000f0005000f
  | 3, 11 => 0xe000c000e000c00c0c0f000c0c0f003000f0f03000f0fc0800000c080000f0f0f0f0100010000000000f0c0c0cf0f0f0f0200020000f000f000a000a
  | 3, 12 => 0xc0c000f0c0c000ff0f0f0000000f00f0f000003000000d0d0d0d0101010100000000f0f0f0ab0b0a0a0b0b0a0ac080c0800000000f0f0a0a0f0f0a00
  | 3, 13 => 0xf0c0f0ca0a0a0f0a0a0a0fa080a000a080a00000000500000005c0c0f0f0c000f0f00000000f0a0a0af0f0f0f00030303e0e0f0f00000000
  | 3, 14 => 0xf0f0f0f0a0a0f0f30303030300000000000000f0f0f0cf0a0f080f0a0f08c0c0f0f0c0c0f0ce0e0e0e00000e0ef0f0c0f0f0f0c0fc080f0a0c080f0a
  | 3, 15 => 0xf0f0f0f00000003c0c0c0c0c0d0c0dc0c0f0f0c0c0e0e303030303030202f0f000a000a000af0f0f0f00000005f0a0f0f00000000f0f0e0e0f0f0e0e
  | 4, 0 => 0xf0f0f0f0005050500000000e0c0e0c00000000e000e003030b0b03030b0bc0c0c0c0c0f0f0f303000002020000f0f0f0f00000a00f0f0f0f0f000f00
  | 4, 1 => 0xc0c0c0f00000000f0c0c0c0f0c0c0cc0d0d0d0c0d0d0da0a0a0a0a0a0f0ac0f0c0f080f080fc0c0c0c0c0c0c0f30f0f0f030f0f0fc0c0c0c0d0d0f0f
  | 4, 2 => 0xf0f0f0f0f0f0a0af0f0f0f0f0a0a0af0f0f0f0f0c0f0c00a0000000a0000f0f0f0f0f0f0f00f0f0f0f0a0a0000000000005050505f0f01010f0f0101
  | 4, 3 => 0xe0e0e000e0e0e00000000000000f0f003030300030303f0e0f0e00000000f0f00000a0a0000003000f0003000ff0f0f0f0f000000505040405050404
  | 4, 4 => 0xf0f00000f0f0505c0c000008080000f0a00000f0a0000000000000000303f000f000f000000f0a0e0a0f0a0e0af0e0f000f0e0f00f0c0f0c0a080a08
  | 4, 5 => 0x50f0000050ff0f0f0f0e0e0000f0f0c0c0f0c0c0c000000005000500f0f0f0f05050000f080f080f080f081010f0f01010f0ff000f050f000f05
  | 4, 6 => 0xa0a0a0a0a0a0f0ff0f04040f0f040400f000f000f0000f0a0f0a0f0a0a0aa0a08080a0a0808f0f0f0f0f0a0f0a0000000000f000ff0f0f0f0e0e0e0e
  | 4, 7 => 0xf0a0f0a0f0a00000000000000f0000505050505000500f0c0e0c0f0c0e0ce0e0e0e0e000e00f000f000f0f0f0040404040404040400000000000000f
  | 4, 8 => 0x505003000000030000f0f0f0f0a000a00f0000000a000000f0f0f0f0f0c0000f0f0f0f0f0f0f0af0f00000f0f000ff0f00030f0f0003
  | 4, 9 => 0xe0a0c000e0a0c00f0808080f080808c080c000c080c00f0f0f0f0e0c0e0cf0f0c0c0e0e0c0cf0f0a0f0f0f0a0ff0f0e0a0f0f0e0af0f0f0f0f0f0a00
  | 4, 10 => 0xf000f000f000a0080c080c080c080cf0f00000f0c0000f0c0f0c0f0c0000000070700000707c000c000c000000500000005000000000000300000003
  | 4, 11 => 0x50f050fa0a0e0e0a0a0e0ef0f0e0c0f0f0e0cf0e0e0e0f0e0e0ef0f0f0f0f000a0000f030f000f030fc0c0c0c0f0c0f0c005000000050000
  | 4, 12 => 0xf0800000f080000f000e000f000e00f000f000e000e00f0f0f0f0f0c0c0cf0f0f0f0f0e0f0ef0f0f000f0a0f000050f0f00050f0f00f000f050f050f
  | 4, 13 => 0xf0c0a080f0c0a08f0f0f0f0f0f0f0cf0f0f0e0f0f0f0e00000000101010100000000a000a00f0a0f0f0f0a0f0f0000000000f0f0fa0f0f0f0a0f0f0f
  | 4, 14 => 0xf0f0f0f0f0f0c0c005050500050505103010301030103f0f000c0f0f000c0000f0f000f0f0f0000f0f00000a0af0f0f000a0a0a00f0f00000a000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40040530340c000c0b00405302809020c0701805301003000c02004003
  | 4, 0, 0 => 0x84260042540701909000401c0a08c004084190002240841906c0040800a07c00401c1e0181d40701906c00402c010001540681900418401c0a05c1040580100015402808050004028130480040281100410401c0a03c0e4
  | 4, 0, 1 => 0xe01900437401c1e05c364064350b800401c3400033401c0101415401c300043240c43000400401c1903c2c40c02f004004078080b80040800a0042d401c190b02b4064090a829402813050004084190a01b402827004104
  | 4, 0, 2 => 0x1c0a12c474110170004a40fc490040040642411000401c3400c0040281305c474028191204741184500400401c010001540641b11000410c0a0f80040281910800401c410001541003f0f80040f40a0643c40ec0a0e8394
  | 4, 0, 3 => 0x980115c0041541903c2e40285613c4a4154190b82b401c0a0b81040c00100054401c0101453401c4b000294028191484f404c1700029406448000294064511400040644f0004e401c0a0f04a41341e00436401c300004c4
  | 4, 0, 4 => 0x28640045e41341e18c0040281918800401c0a05c6140c00113c004028080b8474180400042d40285f05c0041341e0b85e40285d1700040bc0100015401c190b05b40285a00410401c010402940800a164004064580b8004
  | 4, 0, 5 => 0x4000545440645100069401c301a0004064010dc54401c670040040283a0e466401c001301540841903c24401c191945b401c3014000401c0300053401c190dc4c401c3005c0040283a0644840280807c00404430004004
  | 4, 0, 6 => 0x1c30018004028191b800401c4005c2d401c0c000154028080044740281318c004084261b40040280913c4a4070240004a40841b0004a401c6c05c5e40644906c0040100100015401c0a1ac104028630006a401c19170374
  | 4, 0, 7 => 0x44010001540800a0f84741d4191d00041346c0045e401c300044740044f0001541cc1900418401c1903c724004440004a4028710e400401c1e0185e4084700041840640113c3741bc1906c00401c1f1b400403434004004
  | 4, 0, 8 => 0x1c3000400401c341ec004034010005340104603000401c06000154028191487a401c190a065405830004004084191e4004028090a84a401c0a1e05e401c500001541340a18c4740645100077401c1700015407019000764
  | 4, 0, 9 => 0x1c34004054028190008041fc340040040c07e00400401c010007d401c0111c15401c301f0004
  | 5, 0, 0 => 0xc40a0640111d4270640121c8a501c1e0648900540a0641111c76501c460d05000141e220190b8875028860640111d4070c00100085501c0a06417211460028190042d5078190bc0120d4190b82a06000506449004180014210781905c00506400130292094810642e000295
  | 5, 0, 1 => 0x2640a064010014210781900418502817000981514070281925c00501c0a0009612944d028192540050649424c000a54070281924800501c910004c12940a0640013090501c0a0644723d407238341400050642e0a8002294070e88d05c29501c0a0648c00144d0288b004005
  | 5, 0, 2 => 0x1c0a0e82e28d4a20640100029501c0a0d0010954210281900400501ca10640028140a0e82e27c5450649e004470a54070642e0009d5084010600012949c0640013029501c0a0644726d44d028002684a509c190b8470a540a09c590004a501c19158010a54070286311c4a5
  | 5, 0, 3 => 0x281905c002b540a064632b000502819004002ad40711800130535028190f84f00147506400130295220190004c0a54aa028010004a510027004002a54a8028010004a50641729c470a54270900012829501c0a298a500145100400128295028190440c00143b02819000a45
  | 5, 0, 4 => 0x840a0642800540702819000b4509c19140000a54070280611c4a52bc0a00400129407028a50001d50281907c00151407028192cc47501cb2004000a5407028b105c0052c019004000a54070283a01847502849004001294af064001d8295028192b80013144605834018005
  | 5, 0, 5 => 0x1c680004a0a54160d001000855028a6004001a940706406000bc501c0a2ecba1294070042d12829501c0a064b9001438028190040052e00a06401001407028390f8005238270d0010014b7028190044751341e0640121d419004b611c2950841903c2e0a540a0644f000b55
  | 5, 0, 6 => 0x1c190a0120a540a0e82f0049f5134010004a0a54c2028190040050281c0642400149c0281911ca0501c260b8003054c0028192d8005168190004c0a544d0e8010002952fc0a0640100144d02801178005078192f8bd00544d0286400400508419004472f14210281906c005
  | 5, 0, 7 => 0x1c0a064c700146f0781900400502819004471a94070288d1704a50841905c1800140a0e8860049f5084190900031940a09c190048450281913c6d001407028190042552200a0645c11d407028c50489f5028010001d1a940702819000c450281930c0111d4b8028190a0015
  | 5, 0, 8 => 0x210641b0010190909e11c295028190004c33540a0644905c0050ec0a11c4c12940a0fc1900447501c0a06400331407028280f84a5064cb004000a5431028190b800532819004470a54a80281905c0050645105c000a54070283a27c8f501cc90642e00140a32019004005
  | 5, 0, 9 => 0x28190202e0014210283a05c0050001c064240010210281935000501c0a2c80034d40706424060d25064010002934540706447280295078190042a21d41913c001d829502827064471d9407028d033c2e5028190443e001407028013384a50840a064240014070645c11c295
  | 5, 0, 10 => 0x58190004c0a5419090470a45452dc0a0e80127d407028d60b800501c190b82b0a54d70642400029501c0a1b4001294070e80128c2950840a05c0012942135801000295028190042d1514070283a2cc9f501c1e064d50b940a0e8390044f50e80127c291514070283a1b4005
  | 5, 0, 11 => 0x840a0644713144d0288d2ec4a501c0a0e801371421064a50002950840a1c00100140707819000db52dc0a0642e001407064da00029501c1905c5b0a54070281911cd9501c0a1642d1294070283a2949f501c1e064871d940702819250d85028191a000151400028190244f4
  | 5, 0, 12 => 0x7819004472094070280138c4a51340a16400129419388e100029501c0a064e011d40a0647111c4c5118160d00111d4071b0190f80050281904c0111d407100010b4a9501c0a064df00141e0648713054501c0a064de0014010a80012829501c19374000a544d06417000295
  | 5, 0, 13 => 0x1c0a0641b0014001304a0a45450283a0049f1a944d10001000a95064e2000291514070643407c005134240004a0a540a064111b400501cd639c000a5421064e600029501c0a064e5001407000761282953900a0044712941e0644f0b89f5028120004a15140a0644f000a45
  | 5, 0, 14 => 0x3b40a0643e00140a0f800128ec50287306401001407028eb0004a501c190242e0a540a004003a84a52200a0640026d4e9064240002951bc190041800144d02801000e851340a0e80121d407064140002950ec19004470a54190045700029501c0a06424095407118341a0005
  | 5, 0, 15 => 0x1c0a0642806d407028193dc475028f6064001d940a064f513c005084f4064010014460d0501e8005118191440100140a064f30040050642f004000a54070282600425501c0a004003c9407028f112c00501c0a3c000129407028003bc4a501c0a0f8003b944d11834004005
  | 5, 1, 0 => 0x283a044390054070642e06047501c1e0b89f1294fe0281900400501c0a000a412940702819000fd511834018fc0014070642e000fb50c419004000a5407064d813029506411000760a54fa028190f80053e419004003e1486064010002951b0190044f001407078192f44c5
  | 5, 1, 1 => 0x1c0a0e90305d4400fc1900400501c190b84722946f028010004a51340a0645c00140a408190044750282413c0012940a0e8001306a501c1e0640621d4070640026c2954040a064001314070650014029501c460d1000054ff028010004a501c630004a0a54460040014c545
  | 5, 1, 2 => 0x1cd6004000a5420028f10040050283f0004c12950701c1906c005028550640100140a00447128665028270643e001407028390049850642e0a8470a54070281900106506449004470a542102819414005028190040041144d028190048451340a064002814460d001000905
  | 5, 1, 3 => 0x2dc19004000a540a06411000a450284f11c4c129446058340b80050281904c2e00144d424190b800501c060004a0a5407028f50004a520419004d80a54070286b05c00501c192cc000a54070283a0e417501c3a018000a540a06401000ec501c0a0e81742140702806178005
  | 5, 1, 4 => 0x3900a0b8001294460d0010a80050281904c002ed407078194344c501c0a234b51294070282e11c4a50ec0a2340012941e0642e00082501c190b847431407028190f90b501c0a06428091407078192549f50840111c4a0a5407028194280050ec1e0281923541e064110b89f5
  | 5, 1, 5 => 0x27019000a00a5407028191ac00501c0a064010dd4070781921d16501c0a0651511d4071191401800501c190f8470a540a0640013113510c0a064010015120281905c00502819004440014070283e001115078192f5100054070280143c4a5010460040014d42143819004005
  | 5, 1, 6 => 0x28130004c12940002819158a741b0190440100140a13c17000985028194600100141e0645100400502819044f500140a09c191b40050ec1e064871314880645c000295064c3004000a5407064e600029501c460d0001d9421028192500053b40a0e80100151702819004005
  | 5, 1, 7 => 0x3e80a004001294070291d0004a50640100029471407100010011b5028810640111d4070651a03c2e50280111c4a20940a0e84f0b89f51bc0a0641700140a4641900076506401000291a940a050001285450642f090000a544d1180a0f80050281918c001514460d000130545
  | 5, 1, 8 => 0x7019004003054070281948cb551800a0640111d419004000a5225070190004c0a540a044240004a501c194842e0015200fc1900400547c190b800151407028472684a5028190044747940a0647123400501c0a0645c2e94070e8190b8bc501c1e064954354070283a11c9a5
  | 5, 1, 9 => 0x1c0a065290014191242e00029500007064010dd00709801360c154a019004000a54070646d11c2950841905c470a540a0651000447509c19000760a5419004000a527501c0a00400055407028190012650001900444001125028190007654900a0642e0ad43b0004c128295
  | 5, 1, 10 => 0x4c8460d001001407028194c400501cd6090000a5419278004c02950281111c4c1294200280111c4a501c0a064014bd41e168190b8005028010012e1294070652d000295028270e8390054880280111c4a508419004004b140a0652b0004c501d1f0640f0b940a0652a004475
  | 5, 1, 11 => 0x1c1e0642e179407028190053650280129c47129407078f105c87501c460300014d4070280142c4a501c0a0e80621d535028190004c5084190004c0a54210b8001282951340a0f817001407239330b800501c19000d90a55240281903c2e54d00a06401001407119330b8005
  | 5, 1, 12 => 0x1c1e0653a0054fa0281905c005390010004a0a5407028194e44750840a0653800140402819018005078270642e27d4070281f0004a50281905c472094072383401800501c0111c4a0a54071183401800501c19380000a54191c40013029506413004000a5407029371b4005
  | 5, 1, 13 => 0x1c3400400215407028c505d08501c0a0e89527d41e064bd0045450283a0442e27d40a064bd00066501d1f0640023d4191440106000547d3d0642e0014d70283e0004a50281105c002614070653c1b42950285a004471294070281711d3b501c0a0508412940001c01000154
  | 5, 1, 14 => 0xe80113c9f0a5407064f7000295078191708715140a09c193d400501c0a0b89f2614880281905c4750981914401001416078190b8005028a605ca70014880642e0008a50282e0004a209407028194fc00501c0a064004f9421064950002950640136029151419090000a46a5
  | 5, 1, 15 => 0x64be090000a54460d02f05c0051bc19004470a540a0646813c0050281729c000754190904f11c295028191140100141e0640121c66501c190944c0a540a0640100141501c0a0045e46d4073588d00429501ca605c000a5407029400004a5028190044f0b546c09c19004005
  | 5, 2, 0 => 0x1d4851c2e001420028190004c50800a0b80012940a065460006654940a06400515475028190004c540819004000a54750642e0010c50ec460d00013140705c000742950781913c871314880282e0004a55100a0640100140a09c240004a5085430640100140702819001425
  | 5, 2, 1 => 0x1c0a0654d5314070285911c4a502819004b611d40a1681905c4750840a0640f0b9460028001304a50284f0480012941952c010002955280a06400131407064f511c29501c19524000a54160280111c4a500400128291994b0028190040050782e0004a1514af02819000765
  | 5, 2, 2 => 0x1c0a548001294070904712829501c1e03c2e1294070b80012829501c0a06447545407078192f45c54d4010004a0a54015380012829501c460d150005407028190014f501c0a0042d12944f0004c1282950282711c4c12940a0054e178005064e213c000a540a0643e0a8005
  | 5, 2, 3 => 0x6556004000a5407065150002950f92a0004a0a5555078190b800501c1e21c4c12943b02819000ba501c0a5500012940a1682e0004a51340a0e8010014070280116c4a5100e4004002a54071000111ca95118340bc50001407028680004a51340a0640138d40754c34004005
  | 5, 2, 4 => 0x840a0640023d40a064110042d51180113c0014d40a464190044750282705c0026143a0440127c2950295906401001404028190044755600a0f80012940723834004475028501e800129407078140004a501c19140470a54071183400447501c1e0646300140700400129575
  | 5, 2, 5 => 0x1c0a064521414070d0010015c556c0a064010014070e80026829501c0a17800269407029000044a502819044680014190442411c29520419004000a54010004a0a48250281932c0100144d028280044a5028270e82e27d407388001282955680a0640100143d02819004475
  | 5, 2, 6 => 0x1c1e0645c43542107819004475028010004a24146f0642e000295078190448713140a0642427847501c0a0a01757d407078190180050283a05ca727d4070049f26029501c0a0655e0014160281905c47501c1906c003054070009a1282955740a06400131419004000a51e5
  | 5, 2, 7 => 0x1c19001630a541e0640129c87502811048001294d7028190900054d41905c000a5421028d600400506510004000a54e40281900484501c0a064170b54070e81727c2955880a004001294070281911ca055840a00400129560064010002950285a0049f26141913c001a4295
  | 5, 2, 8 => 0x1c0a0656a00146c5a4010004a501c0a064da0014110004c128295080010004a0a55680281900567506411388000a54070281911d66501c190b8872294200280117800502819090471514160282e0004a5220010004a0a5407029650004a52700a064005914194a801000295
  | 5, 2, 9 => 0x1c8e4cc0121d44d028190b847501c400b8002a54070296f0004a502819004472b541602819140475118340040019940a5b83e0004a50fc3400400129407028195b400501d6c064001d9407028195ac3e50281711c4a15140a0e81711c5451340a06417001407028190a0565
  | 5, 2, 10 => 0x64245c4000a54190b8472f054502819004570014070281903047501c460d02e0014070653900029501c0a0647200140a064e2000545064170002920944d028240004a50284f05000129407028195c04750840a064e600140a0646313c0051183413c00131407028001d84a5
  | 5, 2, 11 => 0x28195d00100143d028190b800501c0a00573129419004250a45451340a0645000143e0004a0a4545078190b82a27d51f0644f0b80050281905c00241404028190b8005028ca0e80127d4070640059029501c8e0d02e0014460440100053501c260040030557201c0a0e8395
  | 5, 2, 12 => 0x1c0a0e887269421078190b800508419000a00a54071181700053502827064010b54210640106047509c3a0049f0a54310281900400501c0a064d81314210645c00029508419005760014070281911c9651340a11c4c1294600281916400501c19001750a548106424000295
  | 5, 2, 13 => 0x1c0a340cf0055790281900400501c460d0002694aa028190044750841900447229407028190009b509c19090470a540a00400128cd501c0a0642e2114191440111c2950581e0640121d40a0640013178501c0a18c001294460d00100082501c0a0654d5dd407064060008a5
  | 5, 2, 14 => 0x1c0a5f8001294070283e05c4750644f001300a544d0283a2340150283e0004a1a94af02819004475028190004c3e157d0281900400501c0a0f8475f140a0646b5ec005078270648713141938401000295028191400024141e0657a0b800501c0a01847075532028010004a5
  | 5, 2, 15 => 0x1c1911cbc23d40a0642e000ad50840a0044712940a0fc3e0004a54940a0004c12940a0658200447501d090641f001446220340040050282704800129438078190b800501c0a1784c6054070296b0044a5058010004a0a5407029800004a501c1e0657f05d407234bb128295
  | 5, 3, 0 => 0x1c0a0643e11d4190044f36029508419004002f14070640f0042950ec0a0e80127d4070640054429501c0a0e80161158302819004005028110500012940a064002808250281904463001446044340004c509c19388000a54071185000053501c590004a0a548e22034004005
  | 5, 3, 1 => 0x1c19024010a5404064010002955541e0640121d40a0642f0900050641b00029151587064010002950781913c5c21d407028005144a501c2609000305407028010945353900a0643e00140a0642f000fd547c190442e0015860294e0004a501c0a6140012944d0281907c005
  | 5, 3, 2 => 0x64510b8000a54070e8013602951d5090642e001407078bd0044a50283f064010014210642e0600050282f05c0012943d0640100029501c0a0011612940a0f8130004a50283a0bc1700140a064010011c546419004000a54076201909000501c460c0010014070287805c005
  | 5, 3, 3 => 0x6819004000a5407028191b447506451000bb0a54070c03400400549419004000a540a0642f11c4c501c240b80012940a0e82e0a89f50784f0b80012953d0640100029562c0a06400131407004d812829501c1e065030b94a8028190b80050298a0040012940a62419004005
  | 5, 3, 4 => 0x1c0a0643c2e940a0643e000665064240002915140a0649e0013050640100029639407078190e42e501c0a0652d0014070785c21c4a501c0a12c006354070298c0004a501c1e0642e42140a06459000545028191242e00140a4a8002804a502819000d315140706401210295
  | 5, 3, 5 => 0x5819140000a540a064130040051340a064010b54070283a0f89f506411004d80a54a8028001304a501c460d08d2ed4170004a0a454501c40164002a54070281963c2b501c3a0d0012f1407028a50009850e0190b800229421028190004c50281717800151419090b6000295
  | 5, 3, 6 => 0xf40a0648d2ed40a09c1918c00541c3f06401001419005910002955740a0640028141e06411170875064471302915141e0281913d7754040a0640029148e05834004005028190f94e0014810649400029501c1911c760a540402849004005028190484715140a64019000a05
  | 5, 3, 7 => 0x6500a0640100151f09c190b800502819090001a940a004002606a501c1905cd80a5407065930002956480a06401001407064300040050e00a064001314070640c00029501c1e064bd05d4070281903d8f501c0a0653c1b54070283a5fc175028270500012940a13c005dc4a5
  | 5, 3, 8 => 0x281903195001407028190944c501c0a298170014070640025829501c1e2540012941e0442e0004a501c0a0644729144d0004c12829501c1e0d00117940a05c001286a51340a17800131407238340048752dc0a0646b001421028192540051340a0e81200140a06401360545
  | 5, 3, 9 => 0x283a13c1711d524028190042b51340a4e0001294460d02f0180052a019004000a540a064be0900050841900418665407028780009850281911c4c1a94070642e060005028190900049d40706400131985084191b4000a540a0642413c47501c190b99700140a00400129965
  | 5, 3, 10 => 0x239550d00100140a000a012854501c3e0017c0a5419124010002950841900400671555118340040050285c0004a15159b064010002950299a004001294210781900487501c190b80022940a13c1711c4a52700a0643e00140a0045e60454501c1907c0014d4aa06401000295
  | 5, 3, 11 => 0x6401060002094070283a05c1d511834004003e140a0e80153800501c0a0a01707540a064e213c0050ec0a0648d11d4340bc0100085501d9e004001294070e8190b818501c0a6740012940a0654b0040052bc19004000a5407028193d447501c2625000305488028190f8005
  | 5, 3, 12 => 0x1c190f8000a54070281968000509c19004d80a54190044f0942951340a064001d94460d01700054501c341b4000a54070283a05d9f50f84f0004a0a543b02819000d350c4340040021540a0643e29c0050840a0653900140a0e81721c5450644f0b8472f14600283e0004a5
  | 5, 3, 13 => 0x1c0a694001294070283a0009a501c2e11cbc12940702819001a45028190442411d44d0280f0b84a53e80a0640111d41e09c1917087501c1e0f8871294070648d1702950285a0643e0014070780168c4a50ec19090000a54ed0281900447501c0a065a200140a0643e684005
  | 5, 3, 14 => 0x1c190041866542106417000295028193cc00131407028194e42551340a6a82e00140702800130f2501da90d00100141e09c2e0004a51340a05000129407065a80002951bc0a0642e0014600281900400501c0a0040069d40a06401001a65118341400015140a0e81105c475
  | 5, 3, 15 => 0x1340a06406001407078196ac8750580a0643e0014070649511cbc5064110b8472f14210642e11c295118340bc0111d41913c001dc2950800a0040012940a0641138800501c6c0642e001475028010004a50800a0e8010014af0642400029511834004fc00141e0648d004825
  | 5, 4, 0 => 0x8419140000a546f0640109429501cd60004c0a54070283a05d0d52dc0a0641200141913c1b00029501c0a0e85027d4380640121c8a506411004250a54210281903c015028016b80012941e0645c6b4875084240004a0a544d0280023c4a501c0a6b00012942612401000295
  | 5, 4, 1 => 0x2819005ad11d40a0642e11c8256c819005990a540a0e85a0e40150285a00400129407028170013b5065b1004000a5407028016c04a50ec0a000a012941e220190b89f501c0a065390014073c41711c295028192344800141e0642f0180056bc0a0640100140a06400130ec5
  | 5, 4, 2 => 0x1c3a06c000a5488028193d4005028191644f00141e06401000f850840a0645c00140a0644f000d356d00a064010014070a00112829501c192342e229407064f000029501c19000ef0a540a064630a8005029b3004001294fa028190b800501c1905c250a540002819120004
  | 5, 4, 3 => 0x28270e81711d40a165b60004a50284f05c5e00146f0640100029506400130291a9407028c50e4bb5070190d0010014190904f000295028270642411d4070283a05cbc501c460180014d4000281305c0041340a0f8471294200281905c00501c0a03c3e1295b512401000295
  | 5, 4, 4 => 0x2827064e20014190441b00029501c1e05c87129407064f500029501c010005321540a065b800400501c261b4000a540001c0a12c0041340a2980100140a0644f04847501c0a0306d00144f05c001282950282705c47129421424190b80056dc0a064010014070283a004105
  | 5, 4, 5 => 0x1c6c0640117942706401094295029bc064010014270f80012829501c0a0f88412944d02819004475028190044f36144d0782e0004a501c240004a0a54076ec340044756e80a064010014270642e11cbc501c0a065b9001407028191a047501c0a1ac9f2614070642e11c295
  | 5, 4, 6 => 0x281970001001407238346ac00501c471304a0a5419004470a4825028190445900140a6fc19004475028190440034d4040281900400501c460d1ab0014072383400400501c400641f00141602819000a453b419004000a5407029be0004a5028191407a11d407029bd000fd5
  | 5, 4, 7 => 0x29c30040012940a0441717800501c0a4e04712940a23400128665028197084f11d40a064510b80050284f17000129407118340a00151340a7040012940a0bc060004a5028190044724141e028192346650280113c5e6054190442400029501c1911c9a0a543d02819004005
  | 5, 4, 8 => 0x1c0a0642e0b540a00400128f850782e0a80012940a0642400054501c460044714d4070642471429501c17000980a54210641b05c00501c0a7100012940a064110484750ec0a0654d00140a064003f4545044170004a0a5555028010004a501c340004c2154070642e0acfb5
  | 5, 4, 9 => 0x281907da100144d028190b800501c0a05c5e2614070e81706029501c0a0640f09140711834000fd502819004002b5421028190f800501c0a065c7001407004007182953580100029151419004a711c2950283a1682e27d5350642e0002951183413c1700140702834000965
  | 5, 4, 10 => 0x64016b4000a55c9064010002951183413c5000140a0646b00054572019004000a54190b8002f05451340a524001294070281903000501c460d02400141911017000295028490d0010014270641b0002950282e11c4a15140a0644f000e850292a07c001294a80283e0004a5
  | 5, 4, 11 => 0x1c0a2980600144d0283e17800502827064590014070281411c4a501c0a0646311d4071183411c4c5028270640034d44d0283a0004c5028111700012940a190010004a5028500004a15140a3281909000501c0a0640072d40a728190040050283a1900100140a04401179815
  | 5, 4, 12 => 0x134400283e0014072500012829501c0a0489f26140a0bc0111c4a50f40a064471314880642e00029508419004002294070281717981509c19090000a5407078010d84a506451004000a55320281900447501c190d01b001421078190900050281c0040012940a06417000f85
  | 5, 4, 13 => 0x1c190042d0a5421064001d829501c0a065cc0014070781901883501c0a0e89f1d94210e81900418501c0a05c872614071b0012104a5028270641211d42705c001282950788806487131407028172104a502819000a03b14460443405c0050282705c5e00148106400130295
  | 5, 4, 14 => 0xec0a064240014070281911d45501c0a065ce0015cd0281900400511834018001514d700400128295028632b00012940a09c19004d85168190b8000a54070640116c29501c010604a34943a1680127c2950ec0a064003f5407064002f08f50840a0040012940723834234015
  | 5, 4, 15 => 0xec0a0643900140702817001d0501c0a29447129407048001282950281c0641700141e0642e0006a501c0a0e8a511d4b70280111c4a51341e004871294070281973c005118340047a0014190b82a11cbc50281f0004a151446044341400050ec0a0650300140111c4a0a4545
  | 5, 5, 0 => 0x3a4010004a0a55d40281900400501c19158170a54074e0001282952bc0a064003f549c02819000765028271700012940702819004ce501c260004c30541904401060d2574c0a0640100140a06401749d150d0010008515140a0642f05c4750283a0049f33540a064001d8825
  | 5, 5, 1 => 0x840a0642805d421028240004a5118270d01700141e0642e21c5450840a0642e11d44d02819234bb501c0a000cc129431028190004c501c1905c18349416028191a0005058190b8000a54071180100015508419018000a540a0644909000501c0a0646d00140a064002e8665
  | 5, 5, 2 => 0x1c0a0640075944635c3400400502819004003a940a171ad0004a501c0a6ac001294462883400400501c0a0e839005407028d60004c57540a0640008944d064240002952bc0a06447131407064001d829501c34004000554b80281905c00501c1e0b84712940a2f80111c4a5
  | 5, 5, 3 => 0x8419005d70a54070781921c8f50283a0b8001a94070283a00022506401000293354070281b0004a5118160040014d44d0280f0044a501c0a064002914072383404800501c460d01200140a0644f000fd501c0f0b84a0a54075203414000501c0a05c360014460d00111c545
  | 5, 5, 4 => 0xc4010004a0a54070781977000576c0a0640100140a06401001da5064240a8000a55d902819000a050283f0640013140a0fc2e0004a501c0a2c800281407118344e00050bc010004a0a540a064472805453580113c000a544d02801001d8501c1e0648726d51906400130295
  | 5, 5, 5 => 0x284f14000129407119470b800501c1e07c0012944d028012104a501c91064002814073c46d000295084f105c000a541913c2e000bc51340a17000129407078190b90d501c0a001dd12944d0280117981508419004470a541e0640127c82501c0a000fd12940a13c2e11c4a5
  | 5, 5, 6 => 0x1c0a0651d0014071183437400501c340042d129407028471304a501ca50004a0a541e2201917087509801000c1151407028a517800502819044003f5446058340004c50281904c001315b4028190009b50653900029151407064010dc8a5028001d84a15140702819000db5
  | 5, 5, 7 => 0x78880b80012946c044010004a50e801000291a940a049e10004a501de00642e0014d6044010002951bc0a064240014af0281923400501c0a0e9df005400028080b800401c460d00f0b941c0642e00029507819004871a94070640045829501c0a065de0014fa02819004005
  | 5, 5, 8 => 0x1183413c060014070280f18c4a501cd605c000a54190442e000bc5029e506400281407029232d44a5084190b8000a543f004001282951340a0648c00140a065e400400501c0a2544712942002819004475028110b84712940a06401001e3502819004004b94af02819788005
  | 5, 5, 9 => 0x2bc190004c0a543b0281911ca0501c460d1001414070281979c00539019004000a540a0047a0004a501cd6004180a54be004001282950c4460d0010014070282805c9850281f13c001294071b0170004a50044f11c4a0a55e602819004005028d60040015148e0d02f004005
  | 5, 5, 10 => 0x1c1e0642e7b54070283a2500050781913c2e21d40a06406000f851340a0f80012943b028001d84a501c34004007b14070642e09429501c460d0a50014070281950000501c0a0f82d129407028197ac00502819004007a94340044f0008557a40a064010014197a001000295
  | 5, 5, 11 => 0x28191c4001d9407028191a000501c19090470a540a0e81729c47506401538000a54070640f170295028270b8471294070d0017b80050281107c00129411004471282951800a0640013140a0642f0300051800a0b8001294070289f130985118110d006001407078190b82b5
  | 5, 5, 12 => 0x283a1681711d4191b571000295118342f8010014190f92a00029501c1e0647200140705c4712829501c0a065be11d4460d00113c47501df107c001294270642e000bc50443400400215407028197c000502819004477bd44f000bb12829501c0a48c17001544028010004a5
  | 5, 5, 13 => 0x1c194f0240a541e064110b88750281913c472814071183438000501c190009a0a540a0648d11c665028190bc0611d4070004c12829501c19388000a54070d017000855028197c80100140a0f82a0004a501c1e0651521d558028190f80053a4190041800140a09c500004a5
  | 5, 5, 14 => 0x7028190f100a064ae00400501c34140002154071180100053502819004473e140a3280111c4a506424000291994071191400483501c0a0648d0f14070283a33c01501c8e0d00167d407065f3000295028197084f00140a064241440055540a0640111d40a06401000905
  | 5, 5, 15 => 0x282707c0012940702819001f65028010004a3454460443400447501c460d0f700140a13c001d84a5078190b8002b54070285c11c4a501c1903c2e06141e0645c000825180010004a0a540a0656e0f800502819004007d54070783a01800501c8e0040014d407029f405c005
  | 5, 6, 0 => 0x1c8e0d0001314070640023c8a501c460d0001314070283a0052c57e419004000a541906ca700029502819140471514077e02e0004a501c460d01711d4190f8000a4545119020d0010014460d04f000bb57dc19005990a54260044f000c154a8010004a0a54194e44f000295
  | 5, 6, 1 => 0x1c0a065fe001460028590004a5028190f8001a9407028197f40050f40a0640013140711834140475028490040014d40702819001fc522019090000a55fb028010004a5078270642e21d4072383400483501c0a004a326140a0049f2605457e80a06401001404028190004c5
  | 5, 6, 2 => 0x2dc0a00400129407004002a4c1580049004000a545a0642400029501c17178000a540a020010004a57fc0a0640100141729c0012829501c1e064e00014070283a05cba501c19164000a54070640034c29518040004002a5407028195ac015028110007612940a218010004a5
  | 5, 6, 3 => 0x1c19002040a5421028190904750283f0e8010014200283e00400505819090000a5404004001282954040a064010014880285c0004a501c0a066030014e90640111c29513407028630014070d06800085501c0a0640080941e328190048750280111c1d1a960106401000295
  | 5, 6, 4 => 0x840a06400269407028191d00050840a0004c12940a064010020650840a064e20014460d01729c005028190040081540a0645c6b447509c2600400305407028196ac47509c194e4000a54070782e0004a501c0a51c002814310281914000502827000761294b70281905c005
  | 5, 6, 5 => 0x10460d0010014070281911cfd52a81e0640121d4070281982000574c0a0640013140a0659a0040050ec010004a0a54070300012829581c0a064010014070040014c1551340a18c010014071183400151501c0a7040012944d0b800128295238340040015144d028010b44a5
  | 5, 6, 6 => 0x1c460d00c001407029150004a5118160d050001407118340020950280113c9f2614070d0060008550841906c000a54070b8001290c50281903000151407078190f88750800a0f800129407064002d02950281913c5011d4191c40100029501c0a0645616d407078190b8185
  | 5, 6, 7 => 0x1c460d00611d4211c001000295000070c0010010071183454006501c6d0004a0a540a064011e847508419350000a540a0641114047501c0a0660a001535028190900050800a064010014040281903000501c194842e11d431028191a0005028190480033543b11834004005
  | 5, 6, 8 => 0x1c26004250a543d028192ecba501c0a0649411d40a065396c400501c340044721540a0649e1b400501c0a3141711d55d0281900400501c0a0640183140a05c001288251182f0040014d4071002600400501c0a0e86b27d407064280042950101e0640100140702a0b0004a5
  | 5, 6, 9 => 0x580a0644713140711834000a4501c34004475714071400012829502819000a4151407064bd000765028270049f26143b0281911cba55740a064003f548e0d00113c005118340bc00131407028190f884501c46838060014880281911c4c501c0a0660d00140a28819004475
  | 5, 6, 10 => 0xa0646883c00501c0a064dd11d40a0640c13c005
  | 6, 0, 0 => 0x1c0a0641200029601c190d0060002966184d028010004a6000270641700029501c0a0653800211601c19004000a485601c0a004500004a601c0a0643405c00613407028190f800601e10028190040060000706494000295028274501900400601c19004004b02961180a09c3400400601c46028190a01760000a0642f004475
  | 6, 0, 1 => 0x1c0a3c42e0004a684c070640100029601c0a064280044a601c0a064340b847601c4602819140006848070640100029601c3400400128a9601c0a0e81904887601c0a0e8190a0016000070281911c8f500007028192300050840a0648d00400601d09004001282965c807118340040061340a0040021c4a60000711834140005
  | 6, 0, 2 => 0x28190044f0600060000a0643e13c0050000a064710040050281913c2e0004760000706401060d25000a8028010004a51340a0040012829601c0a0040012a14601c0a0004c5dc4a64804d028010004a601c0a064340a017601c0a064bd004476000210281900400501c1e0281913177601c19004000a4c1601c8e02819140006
  | 6, 0, 3 => 0x1c0a298190b800601c0a0640100218600019004470a454501c0a620190b800601c0a064341400060000a0b82a0004a53a40a0640100029685c070281964c0068580702819004006000d70640100029501daa0642e00029601c0a064001d8a0641c2102819004006028190044f000986854070281900447601c0a06538000296
  | 6, 0, 4 => 0x1d48028190040060000702819294475028260640113c00600007064120002952bc070281900076686407028190004c641c07078010004a60281913c170004a60282706401000d2602819004002e854601c0a3c4170009f601c400281905000601c0a0643e0018160283a0644f05c00642419044010002960004609c34004005
  | 6, 0, 5 => 0x1c1e0281900418601c0a064001305360580a0640100085601c0a0642e0019f601c1e028190b84760004d0280117800501c0a2343e0004a6028190b80021c54601c0a0642e0001d608419004001302960283a044010004a601c1e028193d40062380a09c1900400601c1e0281905c00601c0a0e80127c4c60003802819004005
  | 6, 0, 6 => 0x1c1e028190a017600007028170018d501c0a07c010004a602819004001a8f8601c0a0040012898601c0a838190b800601c0a004180004a601c4602801000a9601c0a0e819090006000070283e0004a53c4190044f00029601c0a0b80011c4a6028273c4190044760004d0040012829501c460d001018006028190044f0010c6
  | 6, 0, 7 => 0x1df1028190f80060000a0640111c6a501c0a004001288a601c0a0e834234016000e90640100029501c0a0a0170004a6028270643e0004a601d4306401000296134070283a004006028190b8000a454601c0a0640f0b88760000a09c19000a0501c0a0e82805c0060000706538000295000070281900425501c0a064240004a6
  | 6, 0, 8 => 0x28190040027c6660f40a06401000ba66c807028190f800601c1e0281914000601c0a06401000ee601c0a098010004a601c0a065df00400601c1e3c41900487601c0a0e826004006028190044f00181601c19004005dc29601c0a0642e0021a601c0a0e8170004a61340a0643e00400601c460640111c29641c070283e0004a6
  | 6, 0, 9 => 0x1c0a0649500047601c0a0640111d3b602819044010600060000a064110f800501c0a064bd0b80060002102819090005028190442e00047601c0a065230f800601c0a0f800128a9601c0a064471304a60288d0044f0004a601c0a0640f0b829601c0a0e81911c4c602819234be0044760780a0648d0044f601c0a86c010004a6
  | 6, 0, 10 => 0x1c0a3141900508601c26004000a4c1602819044010008a601c0a31419004006800070640013029602a1c0e81900400601c0a3c54700400600007078190b84750000a064be004475028190bc0100087601c0a004001290c60281913c0027c4c641c070781905c006028190440100098601c190d00111c29601c4642434004006
  | 6, 0, 11 => 0x2bc0a0640100076601c0a06424000c6601c0a064010021d601c1e064010b8876028190bc0100029607888028190044768004d028010004a602826064110040060640113c0011c29601c0a0640021c8f6000190b8000a45450281951cc300400602819044170004a601c0a064017880060283a064127840060283a0641105c006
  | 6, 0, 12 => 0x2819044010010c601c0a06521004476134070281905c0060280113c00128a9601c0a064170008a601d0902819000a06000070640f0b829501c0a0e8190b89f608419004b600029601c1e0288d0044a601ca60640100029601c0a0641700098601c0a0e81923401601d880640100029601c190041711c29601c0a06417060006
  | 6, 0, 13 => 0x6401000870a454601c190040007429601c0a0981905c00601c0a0661f00400601c0a06401000a9601c0a0009f1304a6028190040027c82601c0a065460b800611816028190044763c4190440100029601c0a064f50008a601c0a0640111e1e6118190d02f00400601c1e0281927c4c6424270640100029601c0a0640023c296
  | 6, 0, 14 => 0xa0642e0006a501df1028010004a6000070281900022501c0a064a500087601c190040067c29601c010005312829601c190b8000a4d2601c1e0640111c29601c0a88019004006028270e8010004a601c0a06401001116000070281906c00501c0a86c1905c00601c0a064010608a601c0a0642e0010d601c010b800128296
  | 6, 0, 15 => 0x2811234010004a6000190bc01000295800070283a004a3601cf1064170002965c807028190f800601c0a0e8197700060780a0641123401601c0a3580100029601c0a064170010c641c070640111cbc601c46028191a000601e0e0640100029601c460642e00029601c0a8841900400601c01000bb12829601c0100047128296
  | 6, 1, 0 => 0x84c0702a230040060000702819000fd5000070640023c2950000a0644f0b847501c0a064170018160780a064016b400601c0a48c010004a61180a064501e8006028190440027c4c601c0a064a500029685c0786c1900400601c0a0040059c4a6134460281900400601c6c028010004a601c0a888190040060000706424000c65
  | 6, 1, 1 => 0x1340a0643400400601c460281940001601c0a0640117047601c192f401000296064110040011c29601c0a0e88d05c00602819004a70009f601c1e02819234176000070281711c1d50c4070281900400601c0a0642e000bc685c07028010004a601c190d02e00029601c0a0648d09000601c0a0045e11c4a601c0a4dc19004006
  | 6, 1, 2 => 0x70283a05c00501c0a065c20040061180a0640100090601d0e0643405c006100e4028010004a6854070640100029602827064010600060000a09c190f800501c0a3143a05c00601c0a0640111ca061340a0643e0004a601c400280111c4a6028270642e00047601c0a064010015f6000070281909000501c0a234170004a6
  | 6, 1, 3 => 0x41c070283a05c006028190d0063f000601c0a0652d002116028270e81905c0060281100400128a965a04d0281900400601c0a0648b0004c601c0a0648d11c4c60281905ca700047600007028170004a502819004000a46a6000073580100029541c07028190900060000a064001d854501c0a0e83404800607888028190b8006
  | 6, 1, 4 => 0x70281911c4c501c0a0642e0021e6000070282e11c4a51340a0640105c00600007064a500029501c0a06400130d3601c0a86c19898006028270981900400641c07028170004a60580a064010019f6028190040014c54601c0a8941900447601c0a0640100224602827064170004a61340a064010017c6078190d02f004006
  | 6, 1, 5 => 0x1c195180100029601c0a0042d0004a601c0a064010022968640711834004006000070642e000bc51180a064010a800641c070281911c4c601c1909000130296028c58701900400601c0a8a019004006028190044f11c29601c3a0640127c2962dc070281900400601e2702819004006000070283a0a017511816028190b8006
  | 6, 1, 6 => 0x1c194e40100029601c190040043429635c0a0e8190040068ac070281900447601c19004470a48a601c0a0640f0044766c807028190b847609cf10640100029600007028191ac00501c0a3c419000a0601c0a004001d84a601c0a8a83400400601c0a05c00128a9602827064010010c6028192f8010002960283a168190049f6
  | 6, 1, 7 => 0xa064110b8475028270640100181601c0a0648d2f4bb601c460d00100053600019004000a46a5028190044712854685c070281905c0060001e220190b800501c460281900076601e2d028190040060283a0640111c5461341e0281900400601c0a064010022c601c460d0010b800635c0a064010004a600007028500004a5
  | 6, 1, 8 => 0x1c0a0645e0004c601c0a064cf00400601c0a0b85e0004a60580a064010009f60780a09c1923401601d09028190f800601c0a2340112981601c0a064120004a60840a06401000c160100a0640100053601c0a0e819048006028190d0010a80061180a0640013054601c460d001000bb60840a0640013029601c460d001000476
  | 6, 1, 9 => 0x28270640027c4c601c0a0fc190040068b807028190040060283a168190004c6000190044f11c29501c0a0643400076601c0a065470004c601c0a0044712829601c190004c128296028ca0640100047602827234010004a641c070281925447601c0a4501901800601c3a064001302960648d2f80100029601c4602834018006
  | 6, 1, 10 => 0x1c0a0640011ca0601c0a6a819004476084191240100029601c0a0d00100085601c190900027c29601c0a064010009b601c0a0e8194e000601c19004002f029601c40028190004c6028190d00013054601c400282e0004a601c0a18c010004a6000192f80100029501c0a0e8190a0126028190044f000ba61340a0e8010004a6
  | 6, 1, 11 => 0x1c46064010005364c84602819004006000210640013029501c0a0642e0002b601c0a894190b8006078880640100029601c0a064a5002316000070283a27c4c501c0a0642e001ed601c0a6f4190004c60780a0640127c5468c007028010004a60281913c2e00087609c190040011c29601c0a064010022f601c0a0ea250049f6
  | 6, 1, 12 => 0x118160640100029601c0a0004c2804a601c190b81800029601c1e02819004ba601c0a0642e002336000070044712829501c0a06401094c1608407028190004c60282700400128a9600007118340180050780a064010a80068c8070283a05c00601d090642e00047601c0a0d001000c16028190440111c296520d702819004006
  | 6, 1, 13 => 0x1c0a0641711c29601c0a0642805c5b60283a0642e00054600007028c505c00501c1e028190b887601c0a0643e00447601c0a065330b800601c0a0640013211601c1e0281900076601c0a066230044760003b028190007650281913c002ec29601c0a004002e84a601c460281901800601c0a3148d05c006000070281f0004a5
  | 6, 1, 14 => 0x1df80281900447601d09028010004a601c0a064340180061340a064170004a601c0a064010008560ec0a064010004760000a0640013082501c0a064010012c601c0a0640c0005366c8070640111c2960780a0640013054601c260642e000296000070d001000855028190b80012854601c0a0b80021c4a6028340bc010004a6
  | 6, 1, 15 => 0x800070283a0044760000a0641729c475028192340111c546864070781900400602819519c300400601c01178001282960009c028190004c50001913c2e0002950000a09c190b847501c0a8d0190040060281904401000ba601c0a0640013029601c0a0640f0b84a601c0a0b800128296000190440111c295000070283a234175
  | 6, 2, 0 => 0xec46028190004c601c4000400128296000af0281900076500007078190b887501c0a064140004a601c190045c000296800070280111c4a601c0a4501900447601d0e0283a05c00601c0a0649500087601c460283400447601c46064340004c60642427801000296028190442e00087601c0a3c4190f80060001913c002ec295
  | 6, 2, 1 => 0x7028010b44a52200a0653300400601c0a0649500029606424004000a4546028810640100029601c191240100029601e36028190044760640113c0021c29601c0a0640100235601c192340013029601c0a3141904800601c1e064010005360283a0642f00400601c0a0652d0040061340a0640100181601c0a06417000ba6
  | 6, 2, 2 => 0x1c1e064340049f601d53028190040060840700400128296028270640111c2960004d0283a00400501c0a0e8192341260ec0a064340004c601c0a0640023c4a60000706400130295000070b8001282950840a064010004c601c1e028190180061340a234010004a601c0a0e8190008f6028190d02f05c00601e2506401000296
  | 6, 2, 3 => 0x1c194cc0100029641c4d028010004a601c1903c010002966c8070642e0002965c8070640111c29601c0a004478e44a6000071183400447501c0a0643e0b800601c0a0640100238601c0a064018dc00601c19004008cc2960004d028010004a541c070640013029601c0a064010009d601c0a065be0021e601c0a066230b8006
  | 6, 2, 4 => 0x1c01000871282960000a3281900447502a3a0640100082601c0a3c43900400601c8e0281900447601c0a0e8192cc00601c0a064345400160e819004000a4546028190045e00054601c1e0640121c29601c0a2983400400601c460281900447601c0a0643e000bb601d09028190b847601c0a0643e00047601c0a0042d128a96
  | 6, 2, 5 => 0x1340a00400128a9601c0a0663b0040060001e220190048751340a0640100167601c0a0e81929400601c46028f105c00600007064950002950008106401000295000190442e00029501df8028190b8006800070281905c4762dc0a0e8190040066c84d0281900400601c19004000a59c60281951c01000546064010004a0a4546
  | 6, 2, 6 => 0x1d486201900400601c0a2980105c0060000a0644f00076501c0a0643400447601c1e064340004c601c0a064010015c601c1e0281900116641c070649500029601c0a0654d0004c6000070281917047501c0a064285fc01601c0a06424000c1601c0a0980100085600007078190180051000a0640100054601c0a0d0010001d6
  | 6, 2, 7 => 0x1c0a0640111e3d618007028190040060000a0e80127c5450ec1e028190004c6800070282e0004a601c1e0643400483601c0a450190b800601c46028340b800601c0a0653900029601c0a0643e11c4a601c0a3c4010004a601c0a8f019004006000270640111c2950000a06401000d150840a064010009f6000070281911ca05
  | 6, 2, 8 => 0x28270642e00087601c0a064010023e66c807029380004a601c0a0640111d7c601daa0640100029608407064170002960283a064010006a601c190042e0008a600007424190b847501c0a004170001d6064110040021c29601c0a3c43405c006028190044f00053600007028190b82b501c0a09801000c1601c190042e060006
  | 6, 2, 9 => 0x1c1905c0021c29600007028001d84a51180a064010006665c8070288d0004a60283f064010004a686407028010004a65c8070780a0648d60281905ca700087601c0a064001323160840a064012d800601c0a064001318d6028192f83900400601c0a620190040060000a0042a0004a50004d0281905c00502819004001286a6
  | 6, 2, 10 => 0x281905ca70002960003b0281900447500007118340b800501c460283a0049f60000a0004c12854508419004000a4d26000070653900029501c1e0e8190b80067e088028190040060283a064be0040068c8070281904800601e400281900400602819005d2000826028192780100029601c0a8fc190040060283a0640113c476
  | 6, 2, 11 => 0x1c8e028190b80066c8070281900076601c190f80100029601c0a8381900400601c46028190b800600007028190242e501e410281900400601c1988c0100029601d1f028190004c6084460640100029601c8e0283a0049f60000709801000c1501c0a0040014c4a601c0a0f80027c4a601c1e0642e0004a61180a0644f0004c6
  | 6, 2, 12 => 0x800070781900487601c0a0e8340049f690c07028190040068c807028194e000602819004b600029601c0a0e8190041d601c0a064010021a601d090640111c29601d09065470b8006908070281900400601c1e028f105c00601c0a0640f004876028190d00100066601c400281900484601c0a064011404765c84d02819004006
  | 6, 2, 13 => 0x1c0a064bd0040060780a0640113c9f60001927801000295028190440100053600007028190009b5000270642e00029500007028630004a501c4610019004006118190d0010005460281904c010004a601c460d001000876084190d00100029601df806401000296000310281900400501c0a3c4190b8476028190d04f0004c6
  | 6, 2, 14 => 0x1c260640136029691407028190004c608419004170002961bc0706401000296800070040012829601d140640100029601c460d00100029601c46028190009a601c0a004001291b60648d004000a45468000702801178006864070281905c006028ca0640100087601c0a0664400400601c46028001304a61180a06401000826
  | 6, 2, 15 => 0x1c0a0e8192f40160283a0641100447601c0a0d0001304a6028190d0010008260840a064010021e609c190040021c2960780a0640100066601c0a06400130fd63e80a3c41900400601c0a0640021ca0600019004b600029501c0a064170005361340a004001286a600007028060004a580007028190016460780a0645c000546
  | 6, 3, 0 => 0x7028190f8475920070281900400601c0a065030004c601c1e0280127c4a601c0a064240004c60780a0644f0004c6000070640f0042950281913c2e0004a601c0a06401002476028190909e0002961180a064110004c623888028190040060283a0644f0b800601c0a064340009a601c0a064010024661188802819004006
  | 6, 3, 1 => 0x1c0a0641711c4a602819090000a45462200a0643400400601c0a064390004c601c0a0653900400601c0a064004204c6134070281900447601e4a028010004a601c0a0642805c47601df802819234bb601e490281905c00602819234010006a601c1e028190b800601c0a0640028029601c0a0640111c98601c0a06401060476
  | 6, 3, 2 => 0x1c0a0e819518016028192340113c4766c8070281900145601e49028190a0176000ca06401000295078190d00100054601c8e0640100029601c0a86c1900447601c0a0645000047601e4b0281900400601c0a064470744c602819044340004c601c460640100029601d090642e00029601c0a0981900447601c0a065490004a6
  | 6, 3, 3 => 0x70645c000295000190909e00029501cf10640111c2960f4070281900400601c0a0640111d0c60003b028001304a501c0a0e8190004c601c0a0e82e0004a60780a064110049f60000a0fc190040050ec0a06401000876118160283400400613509028190040060100702819004006424d7028010004a68000706417000296
  | 6, 3, 4 => 0x800070283a00487641c07078190b80060840a0644900400601c190906d00029601c0a0640f33c2e6028190040063454600007028194b400501c0a064240009f60ec0a06401000296064240044f000296930070281900400601c190f80012829601c190d00100029601c0a0643e1780060000a09c19000765028c5064be004006
  | 6, 3, 5 => 0x1c0a22c010004a601c0a0e81925400601c0a2340111c4a60283a064110b800600021028190004c5800071183400400601c0a0e88b00400601c19004005f029601c190004c0a4c1601c0a05c0027c4a60000702819000d9501c0a4501900487601c40028190f80060283a0648d2f801600019090000a454501c1e0281905c9f6
  | 6, 3, 6 => 0x1e0640100082501c190040037029601c4602819234bb647c0a06401000546028190b82a000876084190041800029601c0a0e819004bc60000a064710004c501c0a0e80127c98600046058340040050000a0641300400501c0a0664f05c00601c0a938190040060780a064110004c6028190442e0004a601c0a29819934006
  | 6, 3, 7 => 0x13407028190b800641c070280111c4a601c0a0654d000a068c8070281929400601c24004001282965c80702819000ba60281951c0113c0060640113c0012829623816028190040060780a0640129c0060e8190044f000296028270e81900447601c190042e11c29601c0a0642e060006000070280111c4a51800a064010004a6
  | 6, 3, 8 => 0x1c0a06434234bb60780a16819004006028190448d004476028ca064010018d6028194cd7a00400601c46064240002968000702819000a0601c0a098190b8006028190b82a000296084260640100029601c19090000a4d2601c0a3d01929400601c1e0640100029601d48028190004c60003b0640100029501c0a0f8002804a6
  | 6, 3, 9 => 0x7028a605c00501c460980100029601c8e028190048761180a004001285460840a004001282960000a0e80113c9f501c8e0293300400601c0a00447128a9661807028190f800601c46029330040060580a0643400400601c1906c1700029601c1e0640121c4a601c0a86c190b800601c0a0640168c00641c0706401000bc6
  | 6, 3, 10 => 0x28190909e00400608407064010600060780a09c190049f61340a3c41900400601c0a0648d05c47601c0a0e94700400601c3a0040012829601c190d02400029613407028001304a6000070642e06000501c0a0045e0004a6064110900100029685c070281900447601c1e028190045e601cf10642e00029601c0a0642e0010c6
  | 6, 3, 11 => 0x239550281900400601c0a0640100250601c0a0e8011784a601c190901700029601c0a2342e0004a6554460281900400601c1e028192342e60000a00400128665000190b82a0002950001912401000295000070281905c47501c40028010004a6028340040012854647d3d0281900400601c0a0642e001816000070642e0008a5
  | 6, 3, 12 => 0x2819045470040060641100400128296028190d02f018006000070282e0004a501c0a0640111e5160e8190440100029601c0a064010002b601c194e4000a4c1601c0a894190040060581e0281900400601c0a314190004c60000a13c001304a50281940c0100054602819090010005462200a064010008a641c070281905c476
  | 6, 3, 13 => 0x283a0641729c00601c0a0646d0002962bc0a064001307660840a0641700029602819004470745461340a064010b8006000070643e00029501c190b80011c2960c40a0640100085608407028010004a60780a09c190004c6028270642e0004a601c0a0004c129816028190e401000546028270e8190b80060281900400420546
  | 6, 3, 14 => 0x118190d00113c00601c3a0641700029601c010004a0a4c6601c0a0040012a11601c0a066239480061340a06401000bb61340a064010004768ac07028190040061d40a064010010c601c190a01700029601c0a6a83400400600007028191404756c8210640100029601c1e0642400029601c0a0e8192344c61180a06417000546
  | 6, 3, 15 => 0x70280127c98585c07028190b80060000a064010011e501c0a9501900400601c0a06401002536028190d01700054601c3a06401060296000070283a0009a501c0a06400130a9601c0a0b800128a96028190d001000f8661807028010004a602819234010011e601c4602a230040060000a0e8110049f501c0a0640c004006
  | 6, 4, 0 => 0x1c0a004003a04a601c0a0e80121c4a60780a0644f1700066c807028001304a6028ca064010010861180a064500005461340a0640111c4a601c0a0640f0044a601c0a0040012829601c0a9541900400601c19004000a50c648007028010004a601c0a0e81903c016078880281923401601c0a06400280fd60006002819004005
  | 6, 4, 1 => 0x1c0a0f8002d44a601c0a06401001d860000a044001304a500020028010004a501c8e0e83400400601c19004006042968c0070281900447684c070281929400600088028010004a509c190900100029601c460e8340040065541e0281900400601da90281900400601c0a004009584a600021064170002950640100029304546
  | 6, 4, 2 => 0x1c0a0640111cba601c0a0643e0018d601c190009f1302965200a0640100054601c0a0ea2505c00601c0a06447130a06028190042a0004760000a004a70004a501c0a0641700211601c8d0040012829641c0707819004876028ca064010004a601c1e0648d004296028ca0e81900400601c0a066570040061800a06401000a96
  | 6, 4, 3 => 0x1c0a064012104a601c0a064002804a61340a0040027c4a609c3a0640100029600007028194e400502819964010006a65c82106401000296028190d0013f000601c1e0285c0004a601c1909018000296000070040012829501c0a064010025865c8070283a0049f6028190904f00029601c0a0e81917000601c0a06401179816
  | 6, 4, 4 => 0x1c0a064010025a601c0a0640121c8a601c260642400029601c0a0642805c87601c0a3d0190004c601c0a06417000296028190004713054601c0a0643e00400601c0a0640121c98601c0a0e8190489f68c807028190004c6028190d02f0044760000a168010004a5028270654700400609c1900400128296078190d00113c006
  | 6, 4, 5 => 0x190904f00029585c070640100029601c4002801000a9601c0a064630b80060780a0641117000601c0a0645000087601c0a0040014cc160000a09c3a0049f501c0a0004c1d84a601d481183400400601c010004a2a429601c0a0045e000a9601d090281900447601c0a0e81905c87601d090642e0004a63000706424000296
  | 6, 4, 6 => 0x1c0a0642e000a36000070288d2ec4a500007028190042b501c0a064011b400601c8e02834004006028c506401000546028190b80027c54601c0a4501900400601c0a0645000029601c460283400400686407028190180060ec0a0e81900400601d0e0281905c47601c1e0d0010004a60006f0640100029501c1e0e834004006
  | 6, 4, 7 => 0x709000128295084070640111c29601d48424190b80060283a0648d00454601c0a064060004760000a09c001304a501c0a0e801002316000070642e11c29501c0a0640600053601c4606434140006028010004a60454601c0a0640f2f42e602a0e0642f00400696c070281900400600016028010004a547c0a0640113c006
  | 6, 4, 8 => 0xf40a0648d0040061180a0044f0004a601c0a004008e44a60283a0642e0a800684c07028193dc006000071183400400502819004002a45462a00a064010004a601c19004001d829601c0a6ec190044760841e0281900400601c460d08d0040060004d0281900447501c0a894197700060781904434004006000070642805c295
  | 6, 4, 9 => 0x1c0a0648d000a06000190442400029501c8e028196ac0060003d0281900400501c46028196ac00601c8e0281900400601c0a9701900400601c1e0643405c00601c0a0f8170004a6028c5328190040061182706434004006000040281900400501c0a0f8001297c6000072383400400508509064010002966c80706424000296
  | 6, 4, 10 => 0x780a09c1917000601c0a0643e0004a601c1e0283e0004a601c0a064001308560000702819000a050ec0a0640011c4c601c0a0e8190f800601c1e064010b89f61340a0640117800601c0a06401000a4601c46028190a00160000a06424278005028340044f0004a601e5d0281900400601c0a0640027c8f63e80702819004006
  | 6, 4, 11 => 0x64010009f0a4546028190044f00108684c07028190004c60000a064010a84755a007028190040060000a0642400054513440028190040066c807028194e047641c0702819000a0601c0a064241b400601d09028001304a601c0a064010023d64240a064010008260281940c0113c006028190900113c00647c0a06411004006
  | 6, 4, 12 => 0x1c190065e000296084070642e00029601c26064940002961180a0644f05c00601c0a064f50040065c80702819234476028190044f11c1d601c0a0648900400601c91028190004c601c1e06401000c66864070281900447601c190040028c2960000a0e817000545028190bc0100083601c0a064340a0016028190e40113c006
  | 6, 4, 13 => 0x1c46028190900063002102819004006028190d04f05c00607827064340040065c80706424000296000070281903000501c0a8941904800601c0a0640111c5361180a044010004a6028270642400029600007028b20004c50000a0644713054501c190d00111cbc60004d028190b800591407028193ac0060000a06401000ad5
  | 6, 4, 14 => 0x1c0a0d001000986084f1064010002960e00a064010008a601c0a004471304a601c8e0283a05c00601c0a3c43a0049f601c0a004470744a6028110d0010004a601c0a4501923401601c0a06434000fd61180a0644f14000601c460283a05c006800070283a234016028190040027c6a601c0a0e83900400601c1e028196ac006
  | 6, 4, 15 => 0x1c0a0648d2ecba601c010004a0a48560281904439004006028190440100108601d0e06417000296134070283e0004a601c0a0e83405c00600027064240002951340a064010002960001914401000295914070281905c0064804d0281900400601c460281911c4c601c0a0643409000602819045030040060281904424004006
  | 6, 5, 0 => 0x7028192ecba501c0a0e8010b89f601c0a3c4001304a6028f106401000826028190040011c66601c0a0643411c4c601c46028500004a647c0a09c1900400601c0a6f41900076601c1900418000c661180a0641105c006000070283e05c0055200a0640113c006028190440111c1d60000702819018475000af02819004005
  | 6, 5, 1 => 0x2a0e4081900400601c0a0640100098601c0a0640106000601c0a0641711c1d6028190443405c0064d4070640100029608419004002ec29601c0a0640165c006084190040011c2960281913c0011c4c601c8e0281923401601c0a0640100260601c0a064010025f6084190042e00029601c0a06539000c1600021028010004a5
  | 6, 5, 2 => 0x1c0a0e8190b847630007028190040060281900087130546424d70281900447601c0a064000744c601c0a0640100261601d090642400029601c0a0981900400601c0a064170004a601c1e028170004a61180a064011e800601d48028010004a601c0a0640021c7661180a09c010004a61180a0641114000641c07028190f8006
  | 6, 5, 3 => 0x28270d0010004a601c0a3401900400601c0a064010010c6028c50640113c0060281913c2e0009f601c0a838190004c64240a0040012854601c0a0e8190a017601c0a000471304a6028190040011c826028190d00600054601c0a0640067c4c602819004002145460003b0281911c4c51bc19004000a4c1601d6c02819004006
  | 6, 5, 4 => 0x41c07064010008a6800070283a048006028270640100108601c0a00400128ee601c0a31439004006028270650300400602827064240040065200a064110040060280113c0012981600007028191b40051340a0f8010004a601df10283e0004a6028190004c0a4546029142881900400601c0a0640011c9a601c0a064002814c6
  | 6, 5, 5 => 0x84c071183400400600007064001d829501c0a004472f04a601c1e3d01900400601d480281905c0061180a09c1905c006028270640111c1d601c0a0e88d0e40166d40702819004006028190044f000a9601c0a234010004a6028190440011c4c601e6202819004006028270643900400601c0a48c3e0004a601c460d001000856
  | 6, 5, 6 => 0x1d4802819140006028c506411004006028190442e0009f61180a0640111c54601c0a0e801000a969900702819004006118d70281900400601c0a0e81927c4c601c0a0640600029698c0702819004006028270643405c00601c0a0e817000986000070283a0e401501c0a0646800400601c0a0640600087601c190900111c296
  | 6, 5, 7 => 0x28f106401001ef6028192f51000400601c8e02819048006028110040012981601cf10642400029601c0a0654700447601c0a0040012911601c3a0640111c29601c460281904800601c0a064004344c601c010004c128296028a20643400400600007078190b89f50000702819000a4501c193880100029601c0a06523004006
  | 6, 5, 8 => 0x1c0a4501937400601c0a0648d0049860281904401000a9601c46028194e000601c0a064340480060ec0a0640021c4c6100e402819004006028f1004001285460000a0640111c66501c0a0641711cbc607888028190049f6028190d00111c5460000a0e84f05c00501c0a066650040060640113c0027c29635c0a06434004006
  | 6, 5, 9 => 0x5a04d028010004a601c19004470a4c660281900400074546084190040066429601c19090002ec29601c190900011c29601c0a06417000a9601c0a064344e000601c0a064010b400601c0a064010025160ec0a064001302960580a064010004760003b0281923400501c0a064950010d6000210640111c2950000a0644f11c4c5
  | 6, 5, 10 => 0x1c0a064010b44a601c0a3c41700087601c1e06434018006000fa028190040056c8070283a05c00611816028190004c602a0e06401000546029140642f00400600007028471304a5028010004712854601c0a3d03a00400601c0a06666004006028190040067c546028f1328010004a61340a004001297c601c0a06400281776
  | 6, 5, 11 => 0x1341e028010004a601c0a0646300400601c460d0010004c60282731419004006028270642e0009f66c8070281911c4c60283a168190b80060000a0e81105c005028ca6201900400601c0a99c1900400601c0a0640111c29601c1e0640013029601c0a065470b8006064110040027c29601c190b80012829601c0a064280045b6
  | 6, 5, 12 => 0x800070283a29400601c0a178001304a6000210642e000295000460d02f004005000070283a0b89f501c0a0640100269601c468383400400601c0a0e8120004a601c0a064343740060000a0641111c4c501c0a064019a0006028270040012981601c460d0010019f6000880281900447501c0a004140004a61340a064010004a6
  | 6, 5, 13 => 0x5c8070281940c006000073c41700029501c46028194005060283a0640127c54601c0a0642400076601c0a06401000ba60c4460281900400601c0a0640f0049f60281905c0011c54601c40028001304a601c1e0281917047601c0a9a8190040060282706401000a9601c466201900400601c0a0640f2f40161180a0642f004006
  | 6, 5, 14 => 0x4d0283e0004a501c0a0e819000766028ca064010009f60281913c001302960840a064010008265c807028190e400680007028a6004006028190042a0004a601c0a0641200098601c19004004c02960000a0642e000825028190d04f018006028190044f00085601c0a894190004c602819004000a46660780a0642e000546
  | 6, 5, 15 => 0x1c0a86c194e0006000070e80127c29501c190004c0a50c684807028010004a601c0a0643429400601c1e0640117087601c460d00100083600016028190044750000a09c3a05c00509c190040027c29601c46064340b80060e85a0640100029601c1951c0100029601c1e0643400447601c0a06401001ec601c4602819294006
  | 6, 6, 0 => 0x2819004a70008762200a064010002961180a0640113c4760281904434018006028190440100085601c1e0042e0004a641c070642e00029601c1e028190009b601c0a3c4170018d601c0a064630004a60283a06401000cd601c1e028190008f600007028191a0005000070642411c29501c0a064017b800601c0a00400128c16
  | 6, 6, 1 => 0x28190d0be004006028f10044f0004a60000a06401000905028190d00113c476000070640026829501d090283a05c00601c0a06417000856000070004c12829500019004000a482500007064e200029501c0a06447130ba607819004000a454602819004001aa6b602819044001302961180a064be00400641c4d02819004006
  | 6, 6, 2 => 0x1c0a064500008560000a0641711c5451000a0040012854652132028190040060780a064010006a60000711801000535078880281917000601c1900400360296028011780012854601c8e028190059f601d090281911c4c60285a0640100029601c0a06417000c1601d43028010004a684c070281905c006848070281905c006
  | 6, 6, 3 => 0x1d1f028190b800601c0a0640100053601c0a0643e0009f602a0e0640113c0060000a0b80012854501c0a45019004836028190044f0019f602a25064010005461180a0641100447601c46028193dc00684c070281914000601c0a450190004c6800070283a0004c6028190044f0001d601c0a0642e00231601c0a06434380006
  | 6, 6, 4 => 0x7118340004c5028270640013029601c0a3c41700108601c460281905c47601e6d02819004006028190443400447601c0a0657f05c00601c0a064010026c60580a06401000296078880643400400601c0a064d500400601c0a298010004a601c0a0648d2ec2961180a0644f000bb601c0a0e80105c4767dc0706401000296
  | 6, 6, 5 => 0x125028190004c501c0a06400130a4602819044010001d69b8070281900400601c460281914047601c0a064010011b601e49028190a001601c8e028190004c601c0a3c43a05c00601c46028190004c601c460282e0004a601df807819004876029020643400400601c0a06400130d26028190d04f000bb601c190042e11cbc6
  | 6, 6, 6 => 0x10004a0a454501c0a0642e001086000070281900145585407028010004a601c0a065030b800601c0a064240b800601c0a9bc1900400602a0e0641100400601c0a2f4010004a601c19004000a631602819044010019f601c1e028192f40160283a0640113c9f68c80702819004a3601c0a064340004c601c0a0d02e0004a6
  | 6, 6, 7 => 0x1c1e100010004a601c0a064500019f601c4600400128296000070781917087501c0a0646800085601c010004a0a4d2601c19004000a6726000070640136029501c0a518010004a64240a0640111c54601c1e0281951801601e710281900400601c0a9c019004006000070283a29400501d480281900447601c0a064390b8006
  | 6, 6, 8 => 0x1c46450340040060840a0640100087601c190900100029601c0a0640100273601c4002834004006078190044f00029601c0a314f105c0060000a0644f001775000070782e0004a50281c0640100029602827064010001d601c340040012829601c1e8941900400601c0a0d00117800602914064010005460283a064110049f6
  | 6, 6, 9 => 0x1c4602819001516028190d01729c00601c3a0640100029601c19004180a4d2601c190a0010002962380a064010005460280113c5e0004a601c0a06400130986028190040034854601c0a0640111ca9601c1905c000a4d26000460d0010005456c807028194b40061180a0641729c00601c190040042029601c0a065be004006
  | 6, 6, 10 => 0x6c8070282e0004a611816028191400061000a044010004a68000702819230006028110045e0004a601c0a064240013060100a0643400400601c0a0045c0004a601c0a0f800128296028270e8190049f601c0a314190b80060000a13c2e0004a501c8e1183400400602a250640113c00601e74028010004a61000a0044f0004a6
  | 6, 6, 11 => 0x1c0a0643403000602819045330040065201602819004006028192f801000ba601cc50640100029601c190b80027c29601c0a064010027560000113c0012829541c07028950004a6064110041800029601c460d0011400060ec460281900400601c0a06434002096000200281900400502a250641100400601c0a06401000e86
  | 6, 6, 12 => 0x1c0a064340184766c8070040012829601c0a0640111c85601c1e06434004006029140640113c00601c0a88c010004a601c0a06434540066000070642800429502819004002605464240a0640113c47601c0a3d0190b800601c0a6a8010004a6800070283e0004a609819044010002968c8070283a0049f60ec0a06434004006
  | 6, 6, 13 => 0x6c807118340040060000a06401000f855c80700400128296028190d02f0004c600007028194e04750000a0648d00066501c0a06400130ba601c0a838190180062380a0640113c006000460d00113c0050000a0e81729c0050000a09c2e0004a50001100400128295028190bc0100047684c0702819004476028190bc01000536
  | 6, 6, 14 => 0x1c0a8381900447601c0a064060008364240a09c19004476864070281938000601c4602819000a4601c0a06401000fd601c0a0640100276601c0a0640111d5c6
  | 7, 0, 0 => 0x4602827064010018077e109028190040075c807028190d001001e1701c1e028190040070001e0281904401001800000210281900400501c0a064010004a2a5c0001c19004000a4c1600007028f10640013197201c460281900400701c0a0e81900412001c0001c46028191400066c8070780a06401001d0701c0a064010004a700007028190d01700190701c0a0e819004007
  | 7, 0, 1 => 0x702819004472f18000000a0044f0004a501c0a064010004c0a5c0001c0a0648d00400601c0a3141923401001c07028190d0010180075c8070780a06401001c07028190040021c4c70004d01c0a004001298000282706434004006001090281900400151a1380007028190040070000001c0a0f80012940001c0a0640011c4c6000070780a0641700180001d4802819004006
  | 7, 0, 2 => 0x2811004001294000000a0644f05c005001b201c0a00400129807028190040027c29700007064010004c0a580001c0a06401000a960000001c0a064280054074240a06434004007000070283a0648d0058000780a09c1900400600007028010004a60590701c0a0648d0040076c80702a1b06401001c07119090281900400700007028c50640100180001c0a0642e0009f6
  | 7, 0, 3 => 0x1c46028190042e001c009dc07028190040060017201c0a004001298000000a0641105c005001b201c0a0641700180001c0a3d0190040060000001c0a06447131400028190040011c5460023201c0a06401001800028f13281900400685db201c0a06401001c0000007028170004a50000001c0a0e81700140001c190040027c2960000001c0a064240014074241e02819004007
  | 7, 0, 4 => 0x1d090281900400431c0001c0a8a81900400601c0a06434004002edc07028190d00100047701c1e028f106401001c07028190d001000537000000282700400129407028190d0010b8007000074380a06401001800800070281929400686407028190d001001c071180a06401000bb701c46028190040011de158000702819004007000070283a06412001a0001c0a064010009f7
  | 7, 0, 5 => 0x7029aa0642e0019b201d090281900400701c0a0e81900400131c0084c070281900400600007028190004c0a58008480702819004006000074240a0040012980001c0a0643401800600000028270641700140001c0a064010008560000702819000871318070780a064010b8007000070281903c2e00180702819004170004778c1b201c0a06401001c004240a0640113c006
  | 7, 0, 6 => 0x7028190041711d800028190044f00047600000028190b80015140080007028190004c600007028f10040012980001c0a06434004476000071180a0640111d807028190040027c4a70000001c0a065380014000004d028010004a5000074240a0641700180000007064001302950000001c0a064120014004240a0641100400600000028190044715140001c1e064010b8006
  | 7, 0, 7 => 0x1c0a0640023d40702819234bd00400700007028f10641700180002819004000a45460000702a0e0640100180001c46028190b80060000702801000bb12980001c0a0040011c4a6000070780a0640111d80001c0a0042e0004a60000a064010008715180001c0a064010001d6001090282706401001800000070281903c2e500007028a60640100180001c0a62019004006
  | 7, 0, 8 => 0x2819004001a94070281900417000877000070780a0642e00180001c0a0654600400601c0a06434004000a5c0001c0a0e8190049f60000001c0a064a500140001c0a0641700047601c0a064340040021dd0701c0a064010009f70000006401000291514071180a0640100029701c0a0640100029349c0001c0a064bd0040060000a064110040011d8071180a06401000877
  | 7, 0, 9 => 0x460580a0640100180001c0a064010021e60000001c0a0044712960001c460281900400701d09028f106401001c00078880281900400601c1e02819004000a5c0001c190d00100029600000028190044f11d40001c0a0e8190004c60000a0648d2f8010018070283a8941900400701c0a0640105c000a5d7201c0a0640100047741c070281900400435c0001c4606401000296
  | 7, 0, 10 => 0xa0640113c0021d80001c0a0648d0004c601c0a09819004000a5c07028190f8010004a70000001c0a0641711d40001c0a06401000a06000071000a004001298000000a0644f000bb501c0a06401060000a5c0001c0a0045e0004a601d09028190040011dc000000a06411004475001b201c0a0640111da0001c0a064340040070000707819004000a590701c0a064010021e7
  | 7, 0, 11 => 0x1c010004a0a5400028190440100029601c8e0283a06401001c00000070781900487501c460283a06401001db201c0a064010002970000a064110040021d80001c0a004001282966c8070281900400845c000283a06401000546000070281903c010018005c807028190044760000a0640113c000a580000007028190004c50000001c0a0b80012940001c0a89419004006
  | 7, 0, 12 => 0x20001c0a0040012980001c0a45019004006000071180a0d0010018070780a0e8190040070020001c0a0e8010018000000a0641729c0050000a0648d0040015180752046028190040075c807028190040021dc0702819004170004a701c0a064010004a5f1c0001d090281900447641c070281988c01001c0001c0a0641700029600007028190f8010018070283a06434004007
  | 7, 0, 13 => 0x1d09028190040021dc0001c0a0643e0004a601c0a0e81900400261c000000702819000a0500007028190d001001807028190d08d0040070020001c0a0641700180001c8e02819004006000071180a06401001800000071183400400501c460281923401001c00028270640100029601d090281951c01001c0002827064010008765c80702819004000a5c070780a064010004a7
  | 7, 0, 14 => 0x70281905c00129800134070281900400600007028190040026180001c0a0640106000601c0a3c419004000a5e0001d090281900400701c0a3c4190040021dc0001c0a0640013177641c070780a06401001c0001c1e02819004006000000ec0a064010014000283a0640113c00601c1e0281923401001c074240a064010002970000001d090642e00144d01c0a064010004a7
  | 7, 0, 15 => 0xa0641123401001a0001c0a3c4190040070010701c0a004001299b201c0a0648d00400784c071180a06401001c0001c190042e0002960000001c0a004001294071180a06401000857000070288d0040012980702819004002ec29701c0a06401000470a5c0001c0a064010010c60000a0648d0044f00180001c0a86c1900400601c0a064010b80021dc0001c0a09819004006
  | 7, 1, 0 => 0x1c0a0643400400131c070281923401000ba701c0a3c41900400421c008c0070281900400601c46028190040067dc071180a064010004c78c0070281923401001c001340a064010004a601d484240a06401001c0001c0a0640111c2960000001c0a0645000140041c070281905c00680007028190040011dc00000070281905c00585d0701c0a06401001c0001c0a0648d05c006
  | 7, 1, 1 => 0x17201c0a0648d001a7701d09028190040070021901c0a064010018006c807028194e00060000706401000870a580001c0a0640111e39601c0a064340040020dc00800070281900447601c0a0e8190042e001c0001d090281900400601d090281923401001c0001c0a0642e0008760000a064340bc0100180702a0e064340040070000702819004002e980001c0a06400130a06
  | 7, 1, 2 => 0x281900400199400028190d00100054601c0a450190d001001c0001c3a0640100029600046028190040015180001c190900100029601c0a064010004a0a5c00000070281900447500007028192340111d8000003b028190004c5000070780a0640127d80001c0a064340004c60000001c0a0640600140001c46028190004c600007028190040014d8000000a06400130545
  | 7, 1, 3 => 0x46028190044f0018000000702819234bb500007078190d001001807028190040011c4c701c460281900450001c000000a064110004c5001b201c0a0640013180001c0a0640100029601c0a0648d004000a5c0001c19004000a4c66000070281900400845a0001c0a064010004a701c46028190d001001c07238460281900400701df80780a06401001c000000a0644f0004c5
  | 7, 1, 4 => 0x702819004471319b201c0a064340040076c8071180a06401001c00028190d00113c006
  | 8, 0, 0 => 0x70281905c0050000a064110040056c8070281900400600007028010004a50000a0640113c00501c1e0281900400601c0a0640105c00601c0a0643400400601c46028190040060000a0640100054500007028190004c501c0a064010009f601c0a064010004c641c0702819004006000070281900400501c0a0648d004006
  | 8, 0, 1 => 0x1c0a06401000296000070281900447501c0a06401000bb601c0a0640100047601d09028190040065c80702819004006
  | 9, 0, 0 => 0x702819004005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000000ed80002a403ff003f003b6000000000e3b6e000a900
  | 0, 1 => 0x3b603c0ffc0f0000003fedbfffc0003c0ffc0ffffffc3f003f
  | 0, 2 => 0x3b603c00000000000038edb80fc00fc00ed80f0000003fa93f
  | 0, 3 => 0x3b603c0ffc0f015b03ff003f0ffb6ffc00000f03ff003fa93f
  | 0, 4 => 0xf000003ffffff002a4003fedbf01fb61fc01240ffc00ffff003f
  | 0, 5 => 0xf00000000ed80002a403c0ffc0ffc49fc0000000fc00fc00ed80
  | 0, 6 => 0xfea4fc3fa93f0fc00ffc0ffc0f00490000a900ffc00ffffffff
  | 0, 7 => 0xf0000003fedbfffc491fc7bb47ffc491fc0ffc0003b603ff003f
  | 0, 8 => 0xffd5bffc0ffc00fc00fc3f003fffc00fc3800000e3b6e3ffffff
  | 0, 9 => 0xe000003f003fffc00ffc7124701fb61c3f003ff000000380000
  | 0, 10 => 0x3fffffff00490000ffff0fc00ffffffff0fc00fc00ed80
  | 0, 11 => 0xf0049003fa93f0fc00fc00ed80ffc49ffc000000e3b6e03f003f
  | 0, 12 => 0xffffffc00edb8f03ff03c000000ffb6fc0000000fea4ffff0000
  | 0, 13 => 0xffc0000380000003b603c0ffc00ffb6fc00ffc00e2a4e03fedbf
  | 0, 14 => 0xfea4ffc01240ffc001c07ed87f0000003fedbff004903c0ffc0
  | 0, 15 => 0xffc00ffff0000000000038edb80ffb6fc0000000ffb6fc3fedbf
  | 1, 0 => 0x2a403c000000fc00fc00a900002a40000ffc0ffc0003c7ffff
  | 1, 1 => 0xffc49ffc0ffc00e3b6e038edbff02a4003f003f003b603c00000
  | 1, 2 => 0x3ff03c012400e3b60038edb80e000003fedbff03ff0000ffc0
  | 1, 3 => 0x2a4003f000001c001fff1240f004903ff127fffc00003f003f
  | 1, 4 => 0x3c0ffc00e3b603c01240002a403c00000f03ff03c01240
  | 1, 5 => 0xffc4903c01240003ff003f0000003ff03f800000000003ff0000
  | 1, 6 => 0xffc00fc380038002a403c712470e3b603c0ffc0fe3ffe3ff0038
  | 1, 7 => 0xffc49fc380000003b603c056c0002a403c7124701fb61fff127f
  | 1, 8 => 0xe3b6e0380038fe3ffe3c01240f000003ff003f0000003ffedbf
  | 1, 9 => 0x3b603ff56ff003ff03ff127f0e00003f80000f03ff03ff003f
  | 1, 10 => 0xfe00003c0ffc0003b60038edb8f004900000000003ffe3c0ffc0
  | 1, 11 => 0xffb6fc00ffff003b60000a900f00490000ed80f1c490000a900
  | 1, 12 => 0x3b60038edb8003b603ff0000002a40038edb80e0000038ed80
  | 1, 13 => 0xf1c491c380038ffc00e000edbf0e2a4003fedbfffc00e03fa93f
  | 1, 14 => 0xe3b603c012400ffb6ffc0ffc0f0049003f003ffe3ffe000ed80
  | 1, 15 => 0xffc0003ff003ff004900000000f004903ff0007f03ff0000ffc0
  | 2, 0 => 0xfffff03c012400e2a4e000ffc00e3b6e3f80000ffc490000ed80
  | 2, 1 => 0xffd5bffc0ffc0002a400070007002a4003fa900fe3ffe000a900
  | 2, 2 => 0xf000003ff127f003b603c0ffc00ffb6ffff003f0e000e0000000
  | 2, 3 => 0xf03ff0000edb80ffb6fc00ffff00000003fedbff004903c00000
  | 2, 4 => 0x3b6ffc70000ffc0003ff127f0ffb6fc00fffffe3ffe3ffffff
  | 2, 5 => 0xfea4fc3fffff0e3fffc3fa93ff0000003f00000fea4ffc00000
  | 2, 6 => 0xffffffc00a900ffc0003ff003ff03ff03f800000e3ffe000a900
  | 2, 7 => 0x3b603c01240f00000000ed80fe15be038ed800e3b6e038a900
  | 2, 8 => 0xf03ff0038edb8f1c0003ff003ff03ff03c01240003ffe03fed80
  | 2, 9 => 0xf004900380038f02ed000000000e00003c012400e3b6e3f8fff8
  | 2, 10 => 0xfc00ffc00000f00000038edb8f03ff0038edb8ffc49fc00ed80
  | 2, 11 => 0xf00490000ed80ffc4903c056c0f1c491ff80038f1c001fff0000
  | 2, 12 => 0x3ff127f0e2a403c71240f1c491fff0038f000003c00000
  | 2, 13 => 0xe3b6e03f0000003b6ffc0ffc0003b6003fedb8f000003ffa93f
  | 2, 14 => 0x3f003ff1c491c3f003fffd5bffffedb8000000000ed80
  | 2, 15 => 0x3b6003fedbfffc491c3800380fc0003c00000ffc001c00ffff
  | 3, 0 => 0xf000003ffedbf0ffb6e3ff127fffc00fff80000000000000ed80
  | 3, 1 => 0xffffffc00ffff01c001c00ed80ffc4900380038f000003c0ffc0
  | 3, 2 => 0x1ea41c3fffff0fc0003c000000e3b603ff00000e00003f81240
  | 3, 3 => 0x2a403c0ffc00e3b6e03f0000ffc00fc3f003f00000003f003f
  | 3, 4 => 0xfc00fc00ffc0003b603c01240002a40038edb800000003fedbf
  | 3, 5 => 0xffc00fc380000000000000ed80003b603c0ffc0f03ff003fa900
  | 3, 6 => 0xffc00fc380000fffffffff12400e00003ffa9000e00003ff56ff
  | 3, 7 => 0xf00000038edbff03ff03c70007f03ff03ff0038003b6fc3f0007
  | 3, 8 => 0xffb6fc3f003f002a40000ed800e00003f8fff80e2a4e03f003f
  | 3, 9 => 0xfffffc3fedbfffc00fc38edb8f004903c01240ffc0003f80038
  | 3, 10 => 0x2a403c71240ffc4903ff0000f00490000ffc0002a4003f003f
  | 3, 11 => 0x3b60000ed80ffc49fc00ed80ffc490000fff8ffc00003f0000
  | 3, 12 => 0xffb6ffc00000f004903ff1247003ff03c0bb400000003c0ffc0
  | 3, 13 => 0x3ffe03fa93f002a4003f003f0ffb6fc00ffc0ffc001c3f0000
  | 3, 14 => 0xffea4ffc71240003ffe3c0ffc00ffb6e0380038ffffffc00ed80
  | 3, 15 => 0xffc001c38edbf0ffb6e3c71240f000003ff003fffc0003f8fff8
  | 4, 0 => 0xffc00fc00edb8003b603c712470e3b6ffc00000ffc0003ffffc0
  | 4, 1 => 0xfc0003f8fff80ffb6fc00a9000fea4fc38edbfffc49fc38ffff
  | 4, 2 => 0xfffff03ffffc0fffffe0000000fffff03ffa9000015bffc7ffc7
  | 4, 3 => 0x3b60000003f01c001ff80000f02a4003f003ffffff03f856f8
  | 4, 4 => 0xf03fffc00a900f03ff00000007f03ff03c0ffc0f03ff03f8a900
  | 4, 5 => 0xfc00ffffed80fe3ffe00056c0ffd5b03c0ffc0ffc49ffffffff
  | 4, 6 => 0x2a4fff8fff80fc0003c0ffc0002a403ffffc000000ffffedb8
  | 4, 7 => 0xf03ff00000000ffd5b03f8fff80e3b603c0ffc00e112e000003f
  | 4, 8 => 0xfc000000ffea403c0a900fffff03ffffc0f03ffffc7ffc7
  | 4, 9 => 0x3b603c0ffc0003b603ffedb8fe3b6e3fffffff03ff03ffffc0
  | 4, 10 => 0xf03ff0038a938f03ff03f8ffc00fc00fc00ed80f015b00070007
  | 4, 11 => 0x15bfc38a938fe3ffe3f8fff8fffff003f003f0e3ffe0000000
  | 4, 12 => 0xf03ff03c0ffc0f03b603fffff8fffffe3c0ffc00fc00fc3f56ff
  | 4, 13 => 0xf03ff03fffff8fe3ffe0001247002a403ffffff00000fc3fa93f
  | 4, 14 => 0xfffffe03f003ff1c491ff8fff80fc00fc3f0000f02a403c0a900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000200c0007feffffffcfffbdb3fdaf6cff68e336e109b909
  | 0, 1 => 0xca7f4a652c1d2fdb3fdaffcffffff3fdba4fe24bdb3bdaadce2d
  | 0, 2 => 0x8430643f6c0003d83fda28cc28af738b618c998d4b0001a4b724
  | 0, 3 => 0xa933893adff2d949034b5bc1db96f076f5bc1dbd4bc7495bb9db
  | 0, 4 => 0xe9300035bf1db56ee76e7bcdfba530e51a43e24fff076fadce2d
  | 0, 5 => 0xc03000220cc206b6fcb6a4ce243580b5a20c00016c076f19f999
  | 0, 6 => 0x54ae349adbe2d9eb034b00f0007d8ffd909b009fff002709f009
  | 0, 7 => 0xe933892bdcfbdfff0918ce8b4efffc91f5bf9dbc43c643ffc0d2
  | 0, 8 => 0xbd91bdbf6fff6bff3ffe5bc1dbeb738b738f000bfb3ffbadfe2d
  | 0, 9 => 0x8e300015b31dbfff38b5c73247a570e54ad0e2dd4b074b39f001
  | 0, 10 => 0x94b074af6c7f6e930810003fff3fc3ffef6cff69ef076e30cdb0
  | 0, 11 => 0xd4b0109adbf2dab738b628cd28398199b5bc000af33ef272c0d2
  | 0, 12 => 0xc03c000000db8a9318935bc809ab738b720f000692f893ffce24
  | 0, 13 => 0xfff074b39f00094b074badfe2daf33ef00031d2062266239cdb9
  | 0, 14 => 0x16e276d843204fff010e63cc63d6f042672ccf2d4bc10b5bf1db
  | 0, 15 => 0xc27002709c0003fc3ffe08c008827002630c00096f276eb4c7b4
  | 1, 0 => 0x402e00300c000024002509b809402c000003e24d6f0000c60ffe
  | 1, 1 => 0x77ccf7fffffffce7f6e638cfbdd4bc4005200d2c03c003adc000
  | 1, 2 => 0x88338915231d28e3308218c1988630002bdcfbde97f894003ff6
  | 1, 3 => 0x402c4027bc000108010bfff042614c815ef3e6ffff0348a40624
  | 1, 4 => 0x843000352f9d28e30641c63246426c40309c000e93f891423042
  | 1, 5 => 0xfffc81300f000000fcb6adc000000fc93bdc0002903893ffc809
  | 1, 6 => 0xfff189238c19802624254330438e3266353f1d3debf7ebffc1da
  | 1, 7 => 0xfff0f7f39c000c83f082a446240222420c6024694f074fffc666
  | 1, 8 => 0x9ef37ec180198deff7ed013001c430003adc009148074bffcdfb
  | 1, 9 => 0xc03c4025240d2000e76dad3e2d9eb074b7ac000ed3fed352c0d2
  | 1, 10 => 0xef300035bf1dbc83f48238c19850cc10c090109000fef37bfdfb
  | 1, 11 => 0xbff3ffe10c7f6823242152b1d2634cc3619c19971cc81109b109
  | 1, 12 => 0x863066339cdb98a734a7adc000426e02639cdb98e7000238c000
  | 1, 13 => 0x79cf99cac0e2cfff30a0000fbd8e30400ad0fbdfff0660ad8f2d
  | 1, 14 => 0x8e336c3d6f2049eb37eba4f000d4bc001ad3e2ddebf7ea20cd20
  | 1, 15 => 0xfff38b7f6c0d2400c00200c0002100813ffc205e93ffd8003000
  | 2, 0 => 0xffff8918432048e32660003c20ce3f6e338c000fffc91b39fdb9
  | 2, 1 => 0xa911893b4ffb4426e000430043426e426bdc909ef3fef108b908
  | 2, 2 => 0xeb70425d732d7803040309f90916c37efffc04b0a430a720c000
  | 2, 3 => 0xe93fc90003db9ab73cb4003e2d2b438b77bfdfbe93c81352c042
  | 2, 4 => 0x37edc73000fffc007ffc2d6ef7fef40031dbaf33ef3fffe2d
  | 2, 5 => 0x54ac748ad3e2d8e33ff95bb1dbd4bc002bdc0009ef276f52c000
  | 2, 6 => 0xdeff7ed8dbb0dfff0427ffc625c03c403fec0008e337e8098909
  | 2, 7 => 0x8430749843000e9300035bf9db9c913cb39fc209eb37ea38c908
  | 2, 8 => 0xc43c64338fdb871cc007bdce2deb3fcb15b31db000fef6bdce24
  | 2, 9 => 0x400c00238cc2852ee52d0030008e70427adf2058e736e7fefffe
  | 2, 10 => 0x16c276f52c100fff000238cdb8fdbfbdabdcfbd73cc93f09f909
  | 2, 11 => 0x108010aa4ce24fffc002f646f6f9b091bbcce2cd4f010fbdc000
  | 2, 12 => 0x4262025e736678e32001c73042614c817ffcc29fdb389320c000
  | 2, 13 => 0x8a334a3bdc000843076fe6fe66eb7fcb6bdcfbceb70003ffff2d
  | 2, 14 => 0x404c0055b81db718c91abcc624bd91fdbffcdb894b000230ccb0
  | 2, 15 => 0xc03e002bdce2dfff091c280c28af3000300c000fff0810000ffe
  | 3, 0 => 0xd6f0003ffcfbdaf736e4ef0e6ffff39bebcc0000242026b4cfb4
  | 3, 1 => 0xbfb3ff8003ef6214081619c999fffc10f39cc29e93189320fc20
  | 3, 2 => 0x52ee52c5b31dbbff0003adce2d8e334a3ffc2048e304237af042
  | 3, 3 => 0x402e403adfe2d8e330a05b01d2d6f076fbdce2d42604245a01da
  | 3, 4 => 0x2b43cb40038008a330a1e63e66692f892bccfbca930002a4ce24
  | 3, 5 => 0xfff18b638cc208a30002adcf2d8e336e372fdf2ffbfffa7bc909
  | 3, 6 => 0xfff1ffebcc000fffc76ffff205ce30003fff9099eb0002f64ef6
  | 3, 7 => 0xfdb000238cdfbf5bcf5bd7c205fdbdfdbffc1998433ef6bdc205
  | 3, 8 => 0xaf73ffca40e24426e42620cc20ce300027acdfa8e334a239c009
  | 3, 9 => 0xaf73ffe38cdb8fff083638cdfa71cc91f5bf043def00037ac1da
  | 3, 10 => 0x426c425c73246ffff893ffc1dbfdbc91909bf2d000e000ad062d
  | 3, 11 => 0xc43c64272cdf256cc76e00c800fff0108003db8fffc000ad0809
  | 3, 12 => 0x8a730a7f6c1d2e93c002fec246000fffd8dbb0d8630003adff24
  | 3, 13 => 0xf7e909b909402e4000000009ef076c003909fff091f7bc000
  | 3, 14 => 0xfffe76dc73000000fffb5af9da9ef37eb39c199ef7fef65bc9db
  | 3, 15 => 0xfff000638cfbc9ef36e5c73205eb72027ffc000d6f0003bdffbd
  | 4, 0 => 0xfff1bd8003db8000c641cf334f8e33ffd843000fff0403fff1d2
  | 4, 1 => 0x8e7000338fdb8bfb3ff909b9dbaf73cb638cdb97fcfffe38cfff
  | 4, 2 => 0xffffcb7fff909ffff7e8000800fffffdbfff8000001bdbe6fe66
  | 4, 3 => 0xcc3f6c00001db31c091f7bc000e93e0008d020dfffc002b446b4
  | 4, 4 => 0xe93fbda20c800c03e000000043d4bc00319f999dcbf7cb7af908
  | 4, 5 => 0x16c036ffffc20ef3f6e00000d2fff18935af9da37c0f7f52f1d2
  | 4, 6 => 0x426e76fb4feb42b438935bf909422e423fff9db00038b7fffdb9
  | 4, 7 => 0xd6fe000000e24bd9034b38fdb8ce7c64352fff68c112c0000009
  | 4, 8 => 0x348840204fffc40300f000ffff083ffffffe93f8b7a5fe25
  | 4, 9 => 0xc43e64308f9088432643fffdb8ef3f6e3adff2def7fef7ffff24
  | 4, 10 => 0xd4bc400288d28e93f0837afc2014c034e10c0008010000010001
  | 4, 11 => 0x3bfd19b999ef3fef339fdb9fffc400ef0e6f8e3f7e8a40624
  | 4, 12 => 0xc03e00310f190d4bc643fffdb8ffff7eff6f9d23fc1ffcad0eff
  | 4, 13 => 0xca3f4a3fffffeffffffc000246000c4035bf9db0003ffdffbfff
  | 4, 14 => 0xffffef0f606f631c091facfe2c16c3ffc5b0109fdbe403a4f000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 632 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 632 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 632 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 632 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 4 => 64
  | 5 => 1354
  | 6 => 1819
  | 7 => 301
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6ad836adcdad00fd4281687c669bef3c4089c1db1e4d06ea1178f10a10c8f34a0be89d49fdca0799e3f78799ce1f0a09cd3725d99e7d14699a07e31915a6d3389bd3f43894e659e86a078e37fd3b308737024cf6e745a736bca5b886a42111067010190655158e15fd52c425ecb920b5e97d6765ce82dc15a86ce3a5a40b87857bead9254cb28335373f29d4978229448f4463f3ea2d53a3ad8f36d39bb00b73789a2f934c207c6313d809228c7b60f230f0fcc229b330321fea4ca21c747a81f7380bf1d6413151c5eeabb1c24a06e1b7bc22b1828b4f51762bc601651890a0ea4e8e40c16e8700b871a170965af0a078916b204d41fbe020aed4e00ed1a53
  | 5, 0 => 0x5af5779058c7324058c3e320580b258055616ca053ff4f8053cb8910520035f051b0093050c707a04f522cc04b661f304ac3d3b045e2e51043a12d1042a2e4704054e010401544503f3e90603d410ae03bb46ad03b2692f03a0b5b903876782037bfef302ef125f02eb18a202d2b25302d156a402c56d5502bddf3d02ab86b002969663027da26a027b6ac4027b31c6027452f0025f85020256a5700220f7530201e45601b7ca1701aa1684018f7e4f0155cac401514daa015046b4014d895e014d67be0141d3830137bf8300f6b6ce00df7dec00dd59d200dc437c00d6e61a00976618008f80b20067945b00522bf80050006a004cf4670039943400105047
  | 5, 1 => 0xdbc8beb0d9802c90d79f72c0d3ea61a0d3dbbd30cf26e3d0ced9cb20cb28d4b0c5470ef0c2ea0710c265aff0c1ae7650c0d205b0be0d3b90bd8b99f0b85c50a0b5966610b4e2d7b0b4d1eb10b347a170b293ec00b26a80c0af1094c0ae2cbbc0ac820eb0aaf10e40a700b2c0a6386410a419aac0a3946ef0a1fb2740a15b9840a0fef560a06d85609d1822e09bec08209744ed10970e87a092c41aa0921c3860906ebb608f9f1dd08ce9dd808c36136087c2e6108431c3a0834fa98081954aa07ef92f7076bba99073fdd2d06ee165606d1905906bf2300069fa40706799a1206638dcd0658de2f064aef4e062d5977060d93c405f4205105e6593505daa430
  | 5, 2 => 0x14b3474114aa60f014a622401468edc41458bd9d1454d5a2142658f2141197c31401fb5913d2f0bf13afc83513872aac1376c5001357b6c1132e633f1322391d12e4452c12a676f8126ba749125f0c5711b4567111ac5fa511605ab41139d648113847ed112f08e0110c386e10f46c8410d9f79210b66e3010b098a810859cb910805d8610763e60105fb21710454e9a1036d839102463ec100859320fee34900fc343670fb8f91b0fb50d6c0f65c7da0f501a630f4f57250f4b22e40f3648660f2918ec0f2048fc0f0260ba0ea343a30e956cce0e7d71340e635d010e56b3b30e533b4e0e37e0bc0e2ff8a70e225cf80e1bff620e159f220df89b9c0dd46559
  | 5, 3 => 0x1b00a1721af991d41abbbf061a9d024e1a8e1e561a3eb4f81a20a81e1a140e3d1a0151fc19cc71c919870c8119729d1b196939a31963f51e195efb911928a89d1912fc011909722a1907729318f87b0018f726f618ca63b6188cf623186ea13b185ced7e183f9be91834a3a51824a05c17f3036317f2e92817f0cefd17e1cc1017dbc43917d9cd1917bcc73817bc4522179d7360175753111733431317327fd5171b64721717e8fc16e53a5f16dd371216cdc9b716b4e14716b2f523167427bd166f581d166a89c5164526281627b4131613e22515c7fb3815b29ca315a1fd521598ad31158cf5df158484bb157c0d0b1542c17014ec4f3914e650c614ce43c7
  | 5, 4 => 0x23b39bfd2395a0e323921b2f2348de192308027b22f9f40022c8bae922bef5a9229b5b362292bad3228cd0dd225237202213ffe5220ab23d21b8e65321b0609e214079c9212cf4fb2106879a20ff538620cb9a5d20c5820820c25750204cfb5d20321f432019fc9e1fc3ca291f9dbee11f9526911f658cde1f3f20551f3b3c8f1f36e3fb1f2623591ef0c67f1ec0079b1eb9c31d1e7e4ca81e79ee221e40c43e1e03d84a1ddc24871dbf98471db1a2491da005c41d96c7221d91a02e1d6a3ad71ced77451ce57ea11cdb0d8c1ccaa7091c9ef1cf1c866d7b1c3027481c2f076b1c2bb98d1c2b91e01c0f4d131c0ed6ca1be308d81b7462a11b47b47d1b06ec69
  | 5, 5 => 0x2b976b7c2b798a612b40056b2b1cdd962b0393162afe556d2ad6b36b2ad31bab2a89b2262a7ab8ef2a6d9d4e2a63c2a82a5cdf4d2a579f092a26dcfd29ddd29129d7227029cc717a29a0fe752967aa102938a51229221fae291926ee28bc253428aef61a2825358e2810b46627e9042d27ddc76f27da765627da5a8027bf9c3d27705137276613ed273d2ba527253e71272448dc26eb37b8268fbb692653533f263f9fce262d14b525dfe34825cf638025c55a5325b6a52925a33aa22579efd2255e5978255661d5254b067b253c66e62530776b2530611b252dba3524501e6d244f8568243bb8802411e8db23fb150a23d3a29e23c80fe823c55daa23b99d68
  | 5, 6 => 0x32f551bc32f4c32d32ee305032d74a9632845b513250c5fe322109a2320577da31f266b031e859c331d69cca31bac58d31ab837831a80ded3194afa7318a9b5f3138fc0b31052e1b30eed431308138b1305305c230117d1e3007c5ea300180582fff93122fc6e81d2fc30dbc2f921cda2f869e862f8224ba2f6ecb622f4793972f136dff2f0b2c0c2ef7d4b62ed539832ed302ab2eb3dbda2ea7cc4c2e03bc0c2dec53182db3ff012da313f02d94760b2d899e142d4e6cda2d3943452d0019852cf726832cd29c9a2cc3f97f2cafcf8f2ca2e03e2ca21d002c8b492f2c8a69ca2c82a0872c43d0222c315d542c2f71302c11a8fb2bf9fefd2bba153d2bac147b
  | 5, 7 => 0x3aaa4efa3a7862e53a5f78bd3a1060b63a0ff7d13a091bc439d2233e39ce784a39c097ba3977911739744415396e2142396654973956f5c439209e7238f0b77238e071fb38de6c3738b6a1de388898a5386921a03824092338239e0138131e3937f8630f37f0234337e4691e37917ad3377cbe1a372a7c5d37259eec36fa0cdc36c6062936956fe43640358b36400c77362b05f835f3c7b935ca3aa835c9776a35afeebe356c70963564131c353afde23531e47734f69ce434ea6a5b34b5a8aa34910f4a34520cd8344debe13440e58e341caf4c33d7e1d233ce41de33c76f5033a9b2a9336a2b173364d579335c64923351716b33300561332b379c330e1c3b
  | 5, 8 => 0x42ef46504291d902426726bc423e69de422f6fb6420ca50e4208887a4207c53c41e716d641dd86cd41d7db8b41a511ff417f867341653282415627ee41558c38413a1e7441073bce40f767cc40e59291406fca2940695b264068030c404f97b8403b5163402f0c00401b80c43ffb9e1e3ff7ba253fe4f4a53fd0f6693fbb749d3f9874ce3f946af33f843c683f82b0413f5d78183f4a600f3f0737153ef8a3fe3ee30ce33e773f083e605c3c3e188a083dd5436d3dc757233dbeee2e3db7d4b93d8ec94b3d8a7e9e3c97fc883c75aa7f3c394e2c3c1c1d973bfea5003bdd0d003bbbf5103b48640c3b4174e73b3fe68c3b0706b33af92ec93ae98cfd3ad2dde2
  | 5, 9 => 0x4beae51a4bdf42444bd09f1a4bc01f524b8f39824b6a16e94b2b42de4af4f4be4ae8eca34accfe744ab779ef4a5265a44a46e46d4a0b004b49fb537a49dda643498c6d1a498a91a9498003ba4943eb5d4942db2e49245d6c491971af48e1518648cc6f40485a6b694855b187483cf2d2481b2f7747ccb71d47c7868147baf0d44786b1de476e0e8f4764d5d0474d7a9c47112bb44710009146deadbd4690729f467137854602f55d45da79f945d12e4645c85e2f458df92b458441f7457d11b14562ad25455af68045308d4a4510f1e94503151c44c40fa444c3171244b55019447c98f6446dd91843be2d7d43803819437de8e9436d541b435eec2e4300199f
  | 5, 10 => 0x53eee58653dec10f53b667f4539bdf415350b191533450c65312859552fdf93352f1785052e52f0a52a50f5d5249b758521cfa2951dc4120518fca9751814ea05163adc550f732e650d77a1950cc09d050c12a9d5056729b504f3539503d14de5032b3d15026cb07500a9fcd50027ef04ffdbc724ffa7ba34fa2c30b4f8ff9c74f8b5d604f7e74074f4e51d14f095f504ee7559a4edee9704e7cbe344e6d337f4e57e7b44e3a48764e26d8404e220ae54dfeab204dea717c4d70d15f4d5446334d507cb84d30fda14d3064274cf7230f4cde47da4cd09d5e4ccd73844ca6f86a4c9a59724c77c2034c5e2d1f4c5d105c4c4282364c2c6af24c0b466e4bfabfc0
  | 5, 11 => 0x5dbea0c45d9264545d9084245d0f9c055cbf24265c6e536d5bed53895bb322175bafac8c5b9f2cc45b5b65ff5b3bcd4c5ac4f1d85ac3361b5abe99785aa171db5a9635865a79adde5a544e2d5a0b4f1159c4d6ec59b26be2597ff36a5953990a59485b1d5902a0a95901dd6b58f87f2158f5a47858dcd82258dc3a5458ab84dd58a18b93587eea68586ec41c5859bf68583563f95825ef81581013b557fb299657d9aa5a57756cbd5734c48157197b66570ff5ad57093b0156e692c156a81def567ba09d5663798c5656c086563a3a875638fbf356370fcf55c4b5f555c1b3dc55769b335559e3645514f0db55066e9954ec6d2c54c320545465e34153f30527
  | 5, 12 => 0x693a360368ce755c68a98ffb687f21406851fbd067e1783767b5c60e678ba269670c46a46648283a6645606d6634d94a65cf652365c1137f659e0e6c654ac945654914aa64da7c8164c0d46a6477a6b6643bbce2641c84cb64049ee363fff31c63f2c125636040f56352922763508bcf632809166317cc6f63108db862fa01f662bec4c262b9ee6f6281ab6a6274d204626a5567625da66061e499c261c2cd6b61a8fbf3617f5151616454cb611342ea60f731a860d41f4660c3122b60784b9560603f7e6047ab16603aa4325ff3f6e55fd197cc5f8235915f2aa1665f1988375f00982b5efc0fc95ed288e25ebd47495e81f6525e59ab775e492baf5ddf8071
  | 5, 13 => 0x72d9e52272724afc72301f3b71c68961717da3fa7175ad2e7141ab61711efa197118ca5370f66d9c70c61629709b2f1f706ccf477042ecb56fa94e586f84b0506f821ef66f7e5af56f671bb56f51455c6f4728686f2da04e6ef3a20b6ecf54af6eca8d4e6eb138976e8abf316e69f3dd6e5a87dc6e49fe196de82ed46ddc87e16dc5cc1c6db720a56db34ea16d5d65a86d3819ad6d0b62376d09fb256cc776cc6cb1408e6c7b412f6c4dff496c06bb336be33b586be05b406bc8b4ec6b8f3eaf6b8143786af182f66adc569d6ab940596ab20ce36ab1241c6a9bd3616a5ace176a1b48616a0c1a1b6a067f3d69fe2afa69fa307969daaed4698a83ac6958a930
  | 5, 14 => 0x7cbc6b2b7c53c2227c1c17347c1563fd7c0d78397bf4df697bb155577b9545c57b5754f37b50a7e47b26d61b7af8d2317af0649d7ad8826e7acb46db7a994c537a8860357a6905cb7a2e69a679fbb8ac79e9f5a779b991c779859fe6795895f4795292f679133a8a78dcbd0278a9fa417852c6da7833360b77ba7f7677635802774fc68e7746840076fbcd5e76f2f97076e0d0d876dab9417694ff967684c012767f60a2767d7f04763341d8761f26c37600420475dd4853759148c1755e79a1754ed1e37530e9c774e6305e749049a2741e232b740fb8bb73f016a173ce73e7739c45427383e35b73706894734089a673345fd9730a82927303751e72f7f339
  | 5, 15 => 0x8c41b6c58c3136fd8c1e741e8befd9198bbfeae18b7562048b33e33a8b0441f58af9d9218a942fa98a65208b8a20ec928a0147098982e5658967ca168945f6578938e5078930f79988c3d6ba88b33cbb889d8c5b885a36c986d8ae61868cfbde856c0e8085490e8884f9e0aa84f9c4f484e5d0f28441897c840506098403ea6783f212c883e66fea83c36a8883a25921839aee15837b52b48373639f8363d7d48342bbb682c30de482bb1a3281ea98e481c37366819e16a581706d2c8134d7d180e94d2e80d9941980a1b452809ffb5d805ac10c804ad62a80118a9d800238a97fd4eb7e7f7fb8ca7f1c8f7a7e23152f7dccefe67d9ca4b47d3bef657d10dc7d
  | 5, 16 => 0x9a41fa1a9a28c6469a258c879a01d61b99fbae3799ed48c299de49739997c5d399344f529900965198a9bf84987c99cd98498b209813713797f7c43f97b2bbe89764c5c1974dcfd597469b1f973cbb82973806b796e958e4969392b3966af1d29669b43d963df08595f87b3a95dbd4949579bb12957732d99545ce8895412c0e953c13ec94f71c7294b57abd948d2f1a945037fe944e933993d65ac293cc6d0493b7d34193b38002934059cb922a5d8391fa298e91d4c7f091b3837c918b80cb9113e54390d3d10090b6d3588fd317428fc9f21a8fb456488ed069d58ec873098ec228398ec170e68e8e94578e78ca508e26764e8dd867648cd120d08cc2487f
  | 5, 17 => 0xab7271baab5133e0aaea363aaac073dfa9f99f7aa9b43b75a9addf03a99f630da8c827dfa8587d6da851a9d7a841be57a7e1d0c7a773b26da7208d34a6f5d577a6f25c79a683bd74a623b541a5f5a6efa4da3f72a4bd5f87a42e1b45a40b1064a3bddef7a39c8ccba37b8b0fa31a6295a274d95ba26effaea24c8acfa2483b58a240557fa21d3269a1d80bb2a1d5f297a17aee83a0b6156ba080be02a06415ec9ff057da9fbe9dbb9fb18a329f58283e9f4996bf9eedcefd9ee212ca9ebac75c9ea4dea09e9185969dc8b9929d75eda39d149ed09d0d7ba99cd20cee9c6869999bf2a41a9bd395899ba1cdac9b1d377d9afb73b99ac58a959a7ced7e9a671437
  | 5, 18 => 0xbb687a4dbb302a40bb02764cba77d904ba1d66ffba1749dbb9ed2077b9c21fa6b9bb08afb99f669fb8c1ccaab87e3489b7fe5510b7b2330bb77b8c21b73befa6b6f59d5bb6df8b9ab6caf169b6c8a5edb677141cb60199b0b59de28cb58dc4f0b4b50473b4a2c8b9b3e6588eb3d4d8c0b3aed837b371b162b35ff742b3205feeb27cb0f5b26f0af9b22d35e8b21b8b9cb1f6415ab1ef8249b1d1c18bb1c8e51fb189dc92b16b9e52b11fa2efb09b0cd7b09a8006afc51841afb49879afab17deaf179f5aaea9d010aea5d4e7ae93684cae877c75ae028507add647a0adb0c536ad39bc88ad34ee19ad259767acf51ffcaccb361daca263beab814fa8ab73e539
  | 5, 19 => 0xd5603c96d4b7d852d42ae57bd2d3d01bd25b61b8d2242b25d1ec62a7d189a867d185de65d179b4aad0ecd41cd03832cfcf865da7cf7e460eceb575c8ce44ee12cda6a909cd80bebacd75f055cd5c0d8eccdc8773ccd05643cbc8bb1acb403dffcb038b11cade8984cabcabb0ca319b63c9ffab5ec9e93b37c9dffadec9d8bb6fc94c00cac89f90a3c731d42cc6d5942dc68a05b6c5a765afc4a7d1d2c4a31ed9c333ecf0c2ff6d60c2926697c16eb390c0ccab5ac0a2e68bc0537cacc02b3191bf9f389cbf23dfc9bf1f96cebef80a5bbe527e0abe2dd01bbd8859a0bd4cc7f8bd1577d1bd0db2f8bcd95aa9bc6c3a59bc0a08e4bbe965b0bbcb2a9cbb78fa15
  | 5, 20 => 0xf55b88cef53781b6f4a8dc1cf3fcbd4af3917799f1c36120f18c7c26f0a758acf02695f6ef7ab9b1ef73ba0aeedc27feee20e864ee1d62b0edf94170ed6bb577ed4fb472ed1f252decb908c5ec68bae0ec4f50c9ec490353ea5a62d7ea55a5dfe839ff39e7276a41e6280620e4af1e7be48d8ecae46007bae4285a08e3e868bce3e0c854e344a03de2a9064ce266222de2150130e1f31a5ae1f1b3f8e1d00d71e14b7980e13f0746e12c20b3dffeeba6df41e989df273f63de3c29c3de3a7975dd4c7395dc37a726dbe564bddb62bacedaf0dfabda26e28fd932700bd8edd89ad8e1fd89d8cbbff0d884b0fdd7978be3d73d5a75d736d694d6146af8d591bf9f
  | 5, 21 => 0xff235348fd6e91acfbbd5a3bfa8c8614fa3c7d0ef85ba55ef7d5d4c0f714c507f6bab8b1f6414251
  | 6, 0 => 0x5156218050c707a0501cf08050083d804fe827504d4520b04d1583604c21b9504bb7a9a04b661f3046f30c0041cdd4f04187dab040f2ac0040237fa0401544503f856ef03ecae3503ca420e03b2692f03b10fe60393e55303421f0d032722fd0325861503235fef030abf3202f5773902db9c2a02d2493f02d0804902b80fdd029e0a340294f83d026b632d0237a0f10220f662021f64a402042d1101f3c40f01f3713401ea417c01d9ef2001bd988f01b7ba0301b2e65801a76ad5018eafba01687b65015046b40147a58f013b9c68013a5d79012e71ae010a35cf00e3165b00cb771000c8c66200c0982800acd78a00a840ca00957d070044bd3c001c03da
  | 6, 1 => 0x984b7360962b60b095072be09310292093052a9091e0dfe09101f5f090c82100900d8d708e3ad5f08e013d808dbcd6b08a6e649085cecca083b26f308354dba0833cf5f07dc944107cc46dc07bb0f1807b60a1707ad71c607a6493b079e0e7a079d6dfc077bc402076bba99071c31d70703683006fa278d06eb672106d6ed4206d1e9cf06c144ba06bf73b106b6287806b4a157068985ba0674b82a065a2b340658de2f0658a6b00657c985065734db06519640063ff7590620e99a05e22e5705e0ba4605ce6a8a05a1b35d059db1ef058a983d056cee57056cd5c0055a59f7055960d8054f916b053f197b05367fde052b805b052a3c7905239c4c05210cc1
  | 6, 2 => 0xf7881920f751e6d0f6570cf0f5a74d80f4980990f246cdd0f0260ba0efe88930ef615730ec24c770e9448c10e70ee6b0e66b3870e5744740e4af6b60e4892d70e3f631f0e3730340e31bf060e310d2b0e2ff8a70e2739aa0e0d34d80dfc10620dd0031d0dc639170d6ebd470d528a520d3ea61a0d3706ed0d36852a0d30550a0d2e41ec0cead05c0cd325010ca80ba20ca777590c962c260c87b5040c5755530c3d95280c2ec6d10c1241bf0c0a387f0bfe14e00bf6aff00bd44e960bbb60490b9601de0b62f8330b1418d30b0e1fe70abd14b70a91ce750a8e3a9f0a625f7c0a55cc180a33a2f10a2989320a1fb27409d6099f09ca308909a2b3110994c1c5
  | 6, 3 => 0x15c67bfb15862d3b1573a2c61524e27914f78c5e14dd986c14d1ad7314b7560614b1089514a2b63114596d4914513e9e14267755140509be13dd16e213d992b613c3010713bc8c3f13b2153e139c3db2138ccb341365a85b134e83c4133a87d81339e975132414d312fdc18312fb423b12f1856b12db058f126d3776125ffa72124ef9f6124e5c66122b0b531227ae88121d5716120eaa6511fcc6d211fb7f8611f509e511ac5fa5114ebebd112f08e01113eb5810d3625710c403841058cf021052a7da104a5b171047868010438c4110397df7102463ec101fc5601018bc320fef5db80fe8a5050fe827470fd1ec230fc5765d0fb6f6d10fb50d6c0f92c8ef
  | 6, 4 => 0x1ab728e21aa6b8861aa538101a9d88ce1a8944881a66f0bd1a4675661a3e97a21a39e7a41a30b23419fe9a8319e381c819d4347c19c45e5419b816801993179a19851220197dccbb1974d2fc1967cd03193f66e61937f0aa190f81b1189fdbfc189c78d71870bb01186b11691860a1c118558fae1842ac1c18427616182d5b7c1825e2fd1825014f181f0b37181655b8180ce66c17e5482a17dbc43917d3937d17d2cf8b17bc19d617b41cfe17a143b4179be0b117780f81176fed411766bd89175753111717e8fc1706e5af170178b316f75cbe16ee3d4f16b76dcf16b2f52316971731169419ea164820c6163d14351606121d15ce13be15cd69fc15ccc0cc
  | 6, 5 => 0x201e2275201db4df200c27cc20052d611fc687291fc0070e1fb09a1a1fb01efe1f98e0b01f892b981f67255c1f65d2121f6158de1f566b0a1f46ac961f30f4751f1f2f1e1efd7a611ec0079b1e95f5fa1e9259a21e733d7d1e725c5b1e694b121e03d84a1e00e2781de93acd1de8f2771ddc24871d9cf4b11d828aee1d626ae71d45f5ec1d2c64281ceee1c51cea1f711cdd72ff1cdc57501cd08e411c81da131c7034d71c69f4651c6143df1c464cf61c43874c1c3839ed1c311d641c2883c71c07c0281c05ee941bc5544f1bb46e361bad76361b910bce1b88bc7c1b74ee211b6fed6e1b6123ac1b22a1a01b0cca6e1ad296931acaa00b1aca95e91ab8cedc
  | 6, 6 => 0x24d6f0e524bd8a7824b172a1249e0b612476f5f6246430cf243bb88024287ee024209e6a2410431c240b6c8d2407673223f1f05323eb66cf23e4cfc323e4226623bf837523b7490b23b31ae523af95f123ae3b132395a0e32394744d23826cce238183e6237f5e9c2367cd8023580c9e233a1b872313ceb7230ff026230eb09722e0944b22e0546122ce66c522c8bae922bf9b9b22b211b622acad782295e726225f4b14222487af2204311121dd735f21c1f69b21a7a3492186e6c821732bfd216a0686214ab4032148cd0b2140a4c5212a21812126912320f7e7ef20c2575020afe8ee206cfb8b20584b55204a9c382040f09e203fee6820397d0020234624
  | 6, 7 => 0x2a971f512a91b36c2a579f092a4967b92a3a5d152a35bb552a2d84a22a1c396f29ff991129dfe90329d664f229ccd3fb29b88ae929aa1b2e296dacbd296ab1fa294aa08e294975cb294627e9293946c128fd76b828db7cc628aa4f66289f91b1289ce540288f45ad288aea5e285b7a5e2855c5392840f8fb283685fa282e385d282aa33727a1c11427a1025b2794c97b276613ed275f165727584b812728bb9826cfdac426c81db226c25da326bf1f9426b767c026a37f3e269efcc72683c86d2641b8ab2609e6d1260782142601d22825b9cf8525a358ed25899bca255e5978255ab76f253958cd2530776b252dba3524ee49e124edd9b824de29ce24dac6a9
  | 6, 8 => 0x30ca1b3530c6c19f3090ba6d308138b13077537b306eeb2b30303e252ff901a02fde02f32fbffd512fb3d8592fad100c2fab22d72f9d6d6d2f7d21752f4793972f018e2d2efef5dc2efd3be52eed953e2ec807062eb3dbda2eadefa42ea184982e9d98e62e9b21472e4b20502e41b1702e3fb7ab2e201c4a2dec53182dd955e62db8c6b32da854582da56db52da135972d6a86b22d4e6cda2d3a8bb92d2ec19c2d2038672d183c382c9b4f842c816bd32c72e1272c5e76b62c437b332c2f71302c2bdd7e2c18e5692be6f6052b9b895c2b94b8dc2b8b48392b668b9f2b582f382b3318932afe556d2af376052ae951052adffb522aa970922aa15e862a9d9b78
  | 6, 9 => 0x38d5743a38c268bd38b2a09a3898ef6d386aadb2385ec8e5385103bb382543d738239e013801582137f5f1f737e4c29c37c8df0237c3525137ad8f103779f31f374c325e373ea58c373ca02136e5ed0c36ccc81f36ba92de36ba2bea36b68c0236718411364033c5363f96a2363d7ee1363550a73602625335f9b5be35a90b8b358bed073589534f354184f735380e05351ce27534c619fb34c5507734996d143482c89a33dda83e33a52e8e338dca6733656e84332b379c33118ded32fd6d6632e1ee1c32ddc31b32d1759832a52d4f3284d8ca3278cefb3270d0353254d8e0324a523932197c1832160f3631c65e7731a3119f31749bf4314d5e8731477bcc
  | 6, 10 => 0x3e70bac73e605c3c3e5f686f3e00c7803dffed743de9876c3de41a2c3dd7f66b3db6d7b23da6e8663d8ec94b3d89bbb03d7269a33d626a483d5622633d52dde63d45a29b3d3c72e33d1fc4d43d011ad63cef90243cebe3cb3ce606333cb40ec83cac25d23c83ba503c51a1573c478a413c19786f3c046e2a3be970a93bbbf5103bb07c223b7781ea3b71aca33affaa473aec3d763aeb8cb53abd998f3abb328a3aa853423a9ef4f83a9c1b8a3a87fc253a84da2f3a6a55c53a65af693a5f78bd3a5a46793a384ab73a3143253a28519d39e3e82b39e1dfc439dfb7783983e33f397b49a2396654973956f5c43942608c392e7ac5391adaf538f3410c38e757bb
  | 6, 11 => 0x44f213a344ded38044c40fa444a5276d44816e16446f51ea44400d4c441bcda043cbfcf343947e86437c719b43241384430b15f14300199f42ab3da942a2a40c428e2cdb428c1ea8427f443a427de4744257857e424f09134241f6e142264e194214f660420ca50e41f86d9c41f424c941ee819d41e716d641e192db41a511ff418fe6e0416347be414c79f7413a1e7441308ef441025bcc40d5685640972f4f405da20d4044b2d4401b80c44011cba04000214e3feb420d3fe1ed483fe170503fdf879c3fc5c23c3faa2fc33fa67b013f946af33f6b74eb3f6af7753f6479383f4a600f3f18a07c3f0fc36a3ef858bf3ed2d9c03eaf1e073e97a5c73e759156
  | 6, 12 => 0x4bb7ff3d4bb379124bb1ccb44ba4ef1c4b9f490d4b3a9ba74b3a438b4b244fea4b0b8c8e4a764ae34a212dcd49f97ee149e7360649df58bc49dda64349d9b1d949d0cab249b7bd9d499d1863496e22d5494e4b354942db2e4917f17f48f1486948e2baee48e1dfff48d725c048d48d6a48cc6f4048bf27d74885d813488351bd487469c7485e30bd483a825547eb3c0a47e1077647d6d08e47affa75479120b3478a811e4771b558474f265846fc9e7346fa5c7246f1be1046d4297546b617b746a6b7904648a17f46379b0e462b327c462120fb4609356a45f5cded45e2857745d96f5145c4120545c140ab45ab14ba4586417e45298c194525a58d44f886f0
  | 6, 13 => 0x5386f79a5362afbb5361ed295305155753000dec52e388d852d8538252ce356c52c56ff052c3d8de5293693c5238549b522e3af651e9628c51c4799f51be7225518b372d5157036751515a2f510d918c50fd74fb50f52e1950de62f350d2d96950b95ac1507bbb8f5067279d5049574a503987165034b3545000fdb34ff7f32a4faa48a44f6c41f34f1f05124f1736344ee98b7b4e8861714e5b832f4e4c41494e19877a4dec6e624db72e954dad310a4da4025b4da04f984d613ea94d507cb84d3529554d30fda14d28c45a4d1a2ccf4cbbd8f04c9a59724c7eecb54c61bc884c5fb6304c5ac82d4c1a46d24c1250dc4c0bcfb04be8cbfe4bd6404f4bbcd945
  | 6, 14 => 0x5b3b780c5b31ffa95af908cd5ae0715f5ab444b15aad7fd05aa5b37d5a3ce9885a1fcbe15a1c09195a06d4a359b4a17f596c3e4a59573405593ff35e593e89b9591f4d94591760e959092ccc58fa26c258f63c6558e06fef58939c5d5868ac1b581013b557ff780e57f6150757f1c6e457e769ce57d9b7af5797ffcc57978d4c5777458f570c62ed56ecc68a5691195d56830321564606e75638fbf356370fcf5601af4f55de4e6455c1b3dc55af57c255a5bc875585ae10556fbc0e54ed644f54d7a40954c0314354ba8aff54b10f3154a36c5c548f65fc5482578e5461b318545ec2f55432e6f8542e7b9c53de039153da7fbd53c3c79753ac746c538ddbcb
  | 6, 15 => 0x630bb279630956ab62d9dead62d8bcd0629398b46288e158627e8e6f6274d2046266dd8161efe8b761d22e4b619a1df1617e061f613c5cf06136b396610c1cf760e12e9160c3055160b10fa76047d42a6037471a5fe7d3aa5fd197cc5fc7bee25fb898635fa88e0d5f90f1ee5f6d61515f6c92315f0d46445efc45c85efaf5ab5edd3ff35ed4fa5a5eacdc135e87feff5e81a2535e59ab775e569d5e5e30e82c5e2772205e119dbf5dd032dd5dc0cbd55d9b55405d64c1af5d06a59a5d01630c5ce7b5af5cc308c85cb73f135c86c3b95c71bcb25c5618d95c39ce4c5c3200185c0095205bfde1b65bca67a25bb322175bafac8c5b97805e5b906b7e5b5667e7
  | 6, 16 => 0x6ba4763a6ba398416b9f07246b8725126b7825c16ae00df26ab940596aa5bdae6a963e496a87ef306a5ace176a5994666a41d9fd6a1e8a536a01ab7769fe4e6c69fda5cb69f50e3869cd826569b2d868698abed1696516b768f2031e68a4bde068848ce6685a7c9d6839ca0667c1cfa367b793fa6735513066ab59c666a724c7668c46c966656252664e5a8f663580c96621170e65de997d65ca63f965b14f3e6569e05f655d9b666527554e6521c88b651b8945651225ec64da7c8164d756da646c32f3644e8f86644448326431d15f641c84cb64112fd063aec48563978a96637f2fb6637386fd6365cc79635bfb45633b63b76335854d632e2f0d6317cc6f
  | 6, 17 => 0x722947fb721ce74f720e723871f2a8e071f0fc1171c6c12271be572171ba33bc71a5632f719c2ae37175ad2e71729830716ee3db716ad64a712b50bd712441c87118ca5370c6162970bb4b4b70b4b3047064b9cb7061ce1b70611973705ab7a8702fb8a06ffec0b26fe218986fd7207b6fc11a896f90f4156f84b0506f671bb56f5cdb336efe234c6ef4be8f6ed1e6866ecbae436ea9c9426e7577b76e25eced6e259f446e01f4576dfc2b4d6de87f5a6de82c9c6dc5cc1c6dc3019c6dba84496d9c1d256d94d8fc6d558b646d5489a16d4e3f966d3819ad6d380ad06d1a475d6cb2dc486c7b412f6c398a5a6c14712e6c131de46c0b96626c06bb336be22020
  | 6, 18 => 0x7c3005ce7ba963397ba84bf27ba45b957b9b29057b8ea1d87b6127ac7b0af5947b0a16d17b099a8b7aee1b1b7acb46db7a97b8bc7a83c4f37a5663b67a3674e87a2e69a67a230fa479dc0d6e79c3bb297972c094795292f67927fa5a79133a8a78fc630278e3315978c1a3817874d21e7848a49977d123ac77bf204077beef837798db90776358027753fbaf774cf9ae7713062576c3778f76b03f6076669483765adcbd763341d875b96b53754f7ac4752bb62674eac5a774c6618e74aa949074641689744ff8857421e4377407ca1a73af499a73a6e3e67361c2ea7331143f7329493a72f2505972edaf2c72b4200d72ae3b0e728c71217275d35572724afc
  | 6, 19 => 0x8832d3cd87dddcb587b2e2e4875e1704874c40ca8726de0a871e5d1486ae57a2862ad23c85dba67e85856c5b8578f78b85503efe851c43bb84ed2f4784d0bda384a1fbd9849882a78440437f84396ac584157585840f717e8376170b8373dce9835c61ca8301c56182dd1c40828ee54e827b5f3f823897e682221c3e820a8bc381729c49814987aa8133097a8104af6080d9941980b969de80b3e8cc805236f1804dd5597fed976c7f7fb8ca7f758de77f3072e57f2f1f9b7f1c8f7a7ed45c877ebb14a77e3338b37e1220117de78a747dcf490d7da2137a7d6da2187d3bef657d3950a67d2d86777d2601b67d0c1f4c7cb82f4e7c967cdf7c586ea97c3341ee
  | 6, 20 => 0x92cc13e392ab3ba592a2409f92949db7927f5209927b6e60927a0d84927592fc9264afd792590b0992487d5f91e6ed57915a2e379142d054912d42b1912c7f739113e543910f0b7590c96e1c9084617090802627907eb666904a863a90495b79903d756d902eda6a901f77b0901e14b39005b0c68ffb52c58fa740fd8f9484608f7c0dd68f43c1ec8ec873098e48d9958e31b43f8de969d38c53daab8c41b6c58c3c2eb08c1e741e8ba177828b22dd288b1be5f78b1822e98b00ac088ab120b08a8d6dae8a8ad0ab8a506de38a001e7389f2ee6d89e8342e89cf4f308996c181893ecf4b8916ff7e88c625e0889d8c5b889c4b4e8896bc7b886632c98850daf3
  | 6, 21 => 0x9d149ed09d0ef0249cfb2b879cdcba419cb705f59c8338c09c81e5769c7f25679c0102859bda33859bc99b099b9696a99b8542999b80fb5d9b686ca59b091f899af512d39a8c16819a7002119a6842819a1ab4d899fdc88a99c1bf93998607c9996e65f49912fd3c98d9852598a7e07498a3684098845164988333bf987c99cd986bcbb6986b1c56986a25179839b91a9828166e97aea6de9761ad0996e8f65a96d30ce696b1156f967b719a964797809635e5eb961ea79d961e3a9095fb970795e2e1629545ce8894e0bec194c8232494b9dfa69462ba9d9441993993c81f3a93b22b1593a477aa9374a8b293730032932cc93292e607d592d5880d92d4cc3d
  | 6, 22 => 0xa7b28c5ea7a5105ea75c63e9a72fec1ca6cf0f01a6aee591a6985790a67ceacea62f7472a61cb440a618ebbba5cc42e6a5b6789ea5aabe70a5aa932aa5a38837a567d5e5a546c6f8a4e1b612a4a96a28a4a5e337a4a340e5a42e1b45a3f04d9fa3e7d9f1a3b370eba3686b49a34cb811a3324f93a30732c0a2d2fbbfa2ad6233a1fe9a19a1eaf414a1df06f1a1d13d25a1c8e1caa193095aa1898709a15648f7a1000cf2a0da9081a08b4f63a07bb1c6a07b4c54a046de47a02fe21ba00e005d9ffe4c749fce251a9fae89b99f3444fe9f150c9a9eedcefd9ea72b339e42a1ed9e3ededf9e384b639dcf54769db502d89d66a6939d544d899d44e6819d1f6fec
  | 6, 23 => 0xb23255bab1fe262eb1e8e0fcb1e78db2b1decb33b1d1c18bb1c33376b1b58078b1857134b1260ccdb11aaf36b0c5c60db0284de8b020d2cfaffe0180aff1bebdafdcf8fbafc42a9baf91fa99af8608a2af709d65af5b3b27aeebb005aed38f28ae8621d7ae512dafae37c38badf12f09ad9d4c15ad845ad2ad81a045ad6bb3f9acc5fab2ac5aa06dac3e3dc0ac2d6267ac24f7dfabbda506aba0569cab8fb10eab783342ab3c2faeab28b3b7aaba63c4aab56c9baab519ddaa8bba54aa7d7eafaa40dddbaa1a58f5a99f630da98ef48ba967b509a9573c85a9535df4a94d7985a91798bea9101e79a8f57f84a8782d9da87294eda8680696a807e8dba7bde4b2
  | 6, 24 => 0xbf99689bbea236b3be8e03ccbdee239fbdde1cfdbd998066bd90af6bbd60c638bd1922ffbc870ad9bc640ccdbc5f363ebc51eb3fbc4c0229bb9567c8bb78fa15badcdae2ba7235c7ba61b5ffba588647ba53c181ba4d68aaba1d66ffba1a343fb9ed2077b9e556a2b9da7e62b9d90c8db99e7f7ab960281ab94fa852b8d27a55b8bf89eeb8ac1506b8a9ab4ab8792eefb84a9797b81bfaa1b8110e0bb7bb085cb71cf63cb6f8b196b6ea9116b6891b2ab60199b0b5958a57b533cd56b4f380a9b4e370a9b4d0f54eb48c0d81b44f6f61b42eaf3cb40f8a9eb3fe264bb3b9db8fb358a598b3528e93b32afe92b32623d2b3205feeb2b64ef5b271c9d8b26c6766
  | 6, 25 => 0xcd5fdffdcd1ed8edcc46632bcc15e9dccb686079cb4886e5cafe8559cae8953bcae08485ca753d55ca4a10ecc9e93b37c9d52bb8c98d3df3c968251ec95f92b3c9189756c8f81facc87837c6c86aa6e4c85597c4c7ae84afc793a3b6c7913c27c7825431c77d7da2c7766985c76e7f31c68820a2c66a5e99c64935bec6335e66c58df624c5564e21c4bcc232c4a2512dc4261685c419adf3c406b2ebc3b503d9c3a23c96c3999031c3891069c37fe0b1c3643d2dc35ab58bc31f08c1c302f451c2ff6d60c2e74881c29bfefbc29968d3c21976b4c1c13ad1c16eb390c16bc9edc1119527c0eac7e6c0ccab5ac0aa7063c0a1d7eac0a0f7aec0886331c0104636
  | 6, 26 => 0xdf9b2bafdf795fb5df4c9a9adf3c9b81de90f6c8de846230ddd2f7cedceac13fdcb2f609dca93faadc502ae6dc37a726daec4641daab43ebda33fbd4d9f9bf42d929f383d91969c0d884b0fdd77d5e07d7381c7dd736d694d6e41fefd6dc53aed6572792d646a7cad6254030d6146af8d5d31d93d5cc0dd4d5a33321d537ed70d460fed0d459ef53d44afa19d3d117a3d3a77301d2dbdfc6d2c66e74d2502e8fd1ecb315d1c51089d1c2c4b0d1b7a3f9d1690170d15ff0ccd10ca16ad0bafe20d0b2de2ad0ac311bd0829dd5d0514e22d03832cfcfc75e3bcf91b903cf7e460ecee91731ce600c02ce3daad7ce0f06f8cdef792acdeaa29bcde657c2cd833b01
  | 6, 27 => 0xf2dcc044f295616cf23efea9f16eff62f15b8343f1532f09f123dd7ef1098be0f01e9ab2efb47e92efac2af4ef161545ef06be12ee762d9cedb1fd98ed8a12d9ecf61706ecf15305ecb908c5ec9514baec793aa8ec490353ec41e588ec387990ec03f03bebc2586ceb8db9c2eb256552ea3089b3e9f23253e9f11993e94af4d0e7ec2142e7b5d107e79171ace778ff23e720f60ce626c09ae5cff3aee5396fcce52190e2e519465ce4f2db4ae4337a17e413a0abe3223281e307fa88e2d4445de266222de1f31a5ae1bfa861e1b3c1aae1a654afe1554ebee13f0746e13be9d2e10b5ebce106882de07eca16e05f76e7e021f484e00f6a0fdfce18b0dfab63d3
  | 6, 28 => 0xff235348fe8eafadfe7bd2c8fe32bd06fdfed752fdd207b7fcddec59fcdc947bfc80537efbd7280bfa35c8a9fa2ca798f9fc0585f9fbf3b0f996c049f94853f8f945d06af93f235bf868503df6414251f54135cbf5155268f4ddc75ff4a8dc1cf42f1989f3917799f35acc48
  | 7, 0 => 0x21eb28ab21c69581213b338821116d4c1d626ae71c311d641c2d5a561afd6b9b1a7060ed1a6da0de1a14885b1a0fb1cc1a053ebc19b8168018e499a017fbc88f177e87ac170178b316d186f8163fe2eb161143ed1550288014ecd21f148863f31468f87a13567e69132414d3125ffa721227ae8811fc396a10ed2df110e8576210c403841090bc16104786801041971e1036f8d60fd568ce0fc692210fbd3f360f0260ba0e6d31dd0e1c23b80d0755ad0ca4cb440c3ceed10bbb60490a79df860a435b1709d5b74f091bc92c0911589f0874fc7307e169e4074316e90718309706b4a1570657c9850620e99a0458878d0447e24703876782026b632d00667d72
  | 7, 1 => 0x42a77a9b4238598041bbbb9d40d654c540d17e3640bef3c14044b2d4403a9e373fa6660a3f946af33dffed743d5622633d4ba73d3c8ad7983bc27ef03ae318bf3983e33f3980203138c9eb163850317637b9a1d8370b87d33706b14436af15f8364a4db335db991834c5507734996d1434244cd333dd8ea331bbbe5531591f8f305ed37a2f46b81a2eb3dbda2e201c4a2e16c95f2d2ec19c2c984e7c2c1b9e9a2b5e33742b11d46e2acf4e2b2aca779c2ab4762929ac770a292b7fe527a96b342784bbb72717566426ce869c2654ccfc264b9d442522e77224bd8a78249d6108240f300f240767322397bb572329e705231b176622e7d85c22e0944b226cfde9
  | 7, 2 => 0x79bb6d70788f6c317768dd4875b96b5374be4a5f748c7dac7361c2ea71f4eae17023c50b6ecbae436cb2dc486b1f38d569c0e2516902bbca68cd90776658f81965a324a7638b81de6319122061f7de6b61a4e5295f90f1ee5d6d0d235d06a59a5cc46df85af908cd5a42a6b559092ccc57da183756d22bfd56c9611c56370fcf55a0467354a8fd2553de0391539d138e5391208550fd74fb4ee98b7b4ede8f844d507cb84c71e21e4c0bcfb04b7aca9c4ab5f99c4a25c11449ce25c849b7bd9d4989f50f4961f8a1494e4b354926cdbd48d48d6a472166914638bc0345de45e044ae572544a5276d44a518904446364143cbfcf3437c719b4370c8e142ab3da9
  | 7, 3 => 0xbc5f363ebad0695abacb92cbba7235c7b960281ab8ac1506b87e3489b7fd9d69b71cf63cb42eaf3cb3e83135b2ef4dd7b2373e51b1596aedb038cdb0ae49616eadb9122bab8fb10eab3e2563aa1a58f5a876d14da62f7472a4a5e337a3f04d9fa15648f7a0863de99fcbeed69f150c9a9e6661649e27559d9d544d899d44e6819d1f6fec9bc0aa169b069df199c270789913292695d525139545ce889374a8b293621e3d92e607d592cc13e391df4387903d756d8feb42498c1e741e8bc0cecc8a9449448a8f72b589a9dbc08816384d8749fe0e82fcbece7fad04137f95e64c7f121e1e7ebb14a77eb9f2877e3338b37cdff2217b68356a7a230fa47a0369e2
  | 7, 4 => 0xfd1d9b12fbd605ebf4550ffaf39a6816f3959187f33df63bf1dd6eadf1ba812bf1252440f1098be0ef6113a7eeaf4520ecf6a2d9ecb908c5eab7ce76ea42dbb7ea01995be8943925e7fdc9d6e7ec2142e13f0746e09e1052dceac13fd929f383d7bb76b2d6572792d4c381b3d48aa8d2d2dbdfc6d2982310d2502e8fd1d8a209d1b845a8cdef792acba80f32cb9c2749caab03fbc890eb3ec75c9e4cc4261685c3999031c1c86a5bbfbccff6be913716bc640ccd
  | 8, 0 => 0x89a9dbc06cb2dc48638b81de4638bc03
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18005100000000284000064990404003000a2020010240101000c0008800006800c4040004006202000220710100080310808006400440400100c02006a0a2011810000010440400680804000000000000001804010000051038808004018040000000000010018807101544c4008c08004801c40400300402000000040880d4484008c080068100400000000000200108071010000002840400000042020000006101
  | 1 => 0x21803101000c10088080064808404003240e2020000403101001043048080028804404000180a2020001c05101000c40088080000100200003200e20200182071010008c3108080028814404002100a2020018262101000900188080082102404001040e202000002008000081210808000301c404001000a2020010204101000c1010808000001420400000051010011a46101000020388080062014404003140e202
  | 2 => 0x10a0710100000310408000000c200001000e202002084610100000310400006480c404001040a202000200710100085008808000201c404004100c202002086490100041008808000001c200000080a2020018203101000843008000060814404002040e2020000007081000c9210808000501c4040002408202001026210100084008808006090840400000c010000000010800000402880800408044040002802202
  | 3 => 0x4208100000018408000011820400000411020019220101000c003880000030044040023084202001902010100009210808000400840400324022020019246101000c00188000068814404002000620200208641010008c0288080064108404002340a202001084010100085300800006400840400000c8100000080110100000304408004699040400304c02020020007101000c801880800601884040020406202
  | 4 => 0x820310100101310808000001220400314062020010205101000d0210808000010a20400244c42020012001101000853108080009108404000440a202000000208100091038808000018a20400000081020010a4210100000030408008211a40400000c0102001000710100000234408006001c404001400a20200000400810010121080800001922040000040102000004088100041100808000000420400000c8102
  | 5 => 0x48c4202001a005101000000144080062988404002140a20200108601010005000880800209084040030006202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc0e0d080101060802000c0b0a09000606050807000106050400030200010000
  | 4, 1 => 0x11400000200110002000c080613121100000505020000020a0c10001005000f
  | 5, 0 => 0x12120c1c01121b1a0104190c18010c0c17160403000c00010102121202000115
  | 5, 1 => 0xb24230e0c220c0c210c0204200c1f0c040c1e1d120c02040110000c0c000c10
  | 5, 2 => 0xc000c0100001d310730122a2f01042e002d2c2b2a0207022925280c27072625
  | 5, 3 => 0x2a0e0c042f020c02113404000c000c07000c0c0c010c0c330c300c2b2a02320c
  | 5, 4 => 0x32e0c02013a020c04340c0c07022b0e0c040401010c3904380c370229360c35
  | 5, 5 => 0x741400c020c29020c043f020c0c0a3e020c0c0c020c3d3c020f350000043b04
  | 5, 6 => 0xc31010c1f370702250c35440201222b4300000c0202000130074202020c0007
  | 5, 7 => 0x10c0c0c300c2a0c00000c0c101012020e0c35020c00382b1245310c0c30020c
  | 5, 8 => 0xc000c30470c0001040c0200350001072a430c120c090c01123b00462d000212
  | 5, 9 => 0xc490b2c0c000c480c220001070207020c010c002e210b360c351b0c2f020402
  | 5, 10 => 0x2a04104b0c07211800290c000c0c46000c010c430c0e0c0c0c0c02010004354a
  | 5, 11 => 0x2020c0c0c0301364d02020c0c0c4c0e0e2f30123312120c0c070201300c182b
  | 5, 12 => 0x430c1a4b0c0435504f460c0c0104020c01020c0c07023631010c024b124e2212
  | 5, 13 => 0x250122281202070c4541000b022901280c04040c02524651000c10120c041022
  | 5, 14 => 0x102220e2902070b04460056001204574f020c0c350e0c565554085312360c02
  | 5, 15 => 0x10b0c010c0412010402071e590b0401012f035812013821220c35192b35120c
  | 5, 16 => 0x1040c0c020c0c0c0c010c0104020c01053843440c0142010c07040c5a1b0002
  | 5, 17 => 0x15d020c510c07020c2f211a5c100c000c040c3e5b000b0b35040c500c0c000c
  | 5, 18 => 0x7024c12022e000c1203021d042c03020c0430000c372a0510551f37000c0c5e
  | 5, 19 => 0xc0062210c0c476103045f600c2102040c37285f0c10461f040107420c020200
  | 5, 20 => 0x650c640c0c0c02300c460c0c2a00440404120c000c1802220e0c6302112e00
  | 5, 21 => 0x670e02190102000c462e125d351050664f0c0c0c1d31000c0c020e070c0c433a
  | 5, 22 => 0x640012052d5d04355c0c010c230c021e5a040c210c0400223130020c2a021004
  | 5, 23 => 0x3000012b2e00010c29212e2e0c072b053001022f0c2b011000070b464204000c
  | 5, 24 => 0x516804040c1e0c300c01010c01315d0c360e100c0444210c040c1b04000c0004
  | 5, 25 => 0x115a04215d122b49465d0130430c6a0c0c025d6964380c043b004d5d040003
  | 5, 26 => 0x1a6b020e300c0700020c0c0c1b2b0c490c0c5d45210c2a0c01350c12120c001b
  | 5, 27 => 0x4b3812020c67020c440c0c59381e0c120c2a0c1000010c6c4338015d30022a
  | 5, 28 => 0x2e2b025202106d0e0e364a375d1002042b0802210c5a1e01010c0c2f021d2f03
  | 5, 29 => 0x21120c583b023150000c016404530100670c0c122b000c0c0c290100070210
  | 5, 30 => 0x202003146010c70020e0c2207106f6e100c0c040c0044010e250c0c0c0c0c04
  | 5, 31 => 0x6221042f04120c113501010c020c0e0c5a1244396d12020002010f0c430b0c43
  | 5, 32 => 0xc07102f0202020402020c0200310c0c37371a301000020c1a073604020c0c46
  | 5, 33 => 0x40c050c22000c017146013010010201020c011201190721350c0c0c0c680435
  | 5, 34 => 0xc02370c010c022a020c0c261d04000c732a1d020c041d0c005d02725d020c72
  | 5, 35 => 0xc642a0c2202020c1210000c2e0c0c0202120100000c0c0b0c1d0035683b0c31
  | 5, 36 => 0x382f332e5d1253360c0c100c3b0c001219010c021e101d394a740c3b442a040c
  | 5, 37 => 0x210201520c0c750c01364604100c0c670c2c070c04210c070868070c4b04026f
  | 5, 38 => 0x7711b370c3b040c010c0249040c30013601291a0212181076070c0003124a38
  | 5, 39 => 0x44d391d0e10010e31390c1004500c310c3504120c11351939770e1e0c0c2a00
  | 5, 40 => 0xc010c1004380c190c040c0c7900012f010c120c1e0c121e3138780c0c041019
  | 5, 41 => 0xc20047c6f52001a1d7b442a210b070c490104217a101212041f1d0107013718
  | 5, 42 => 0x40c74311500377d0b35
  | 6, 0 => 0xc0c7f810c01827c01814410310c2502800c10075e664b7f280c3502047e250c
  | 6, 1 => 0x860c100c0c0c850104040c0c020b840c36817e0c66811022255a0c100c5e7c83
  | 6, 2 => 0x8b0c0c0c818a0c2b251e0c890c10040c0c4b0c880c250c874f2b5c447e010c46
  | 6, 3 => 0xc4b10910c107f43001019900c10680c8f80044b0c7f100c0c5e0c8e8d8c0c0c
  | 6, 4 => 0x8a0c7e564b10500c0c5e0c0c0c810c250c0425120c027f256601850c1e10817d
  | 6, 5 => 0x2252201100c04190c4b250c35350c024b660110258f0c5e10647c1204920b0c
  | 6, 6 => 0x20c0c430c210c7f0c01440c595e934b83048e7d0c0c0c660c440c1b5d0c0c
  | 6, 7 => 0xc255001385d0c0c360c5e8c0c0c0c3594855e101e04020c667f0c0c0c100c10
  | 6, 8 => 0x195e0c0c0c930c1e04534b0c0244024b250c81040c10968121660c025e86950c
  | 6, 9 => 0xc0229030c4b0c02990c2b7c0e1e040410100b80100c5a0225070c0c440c9897
  | 6, 10 => 0x120c7f020c460c8c0c7d662b040c4b810c0c837f995e35017e7c440c25384481
  | 6, 11 => 0x22010c7f4b5d04020c43912599251e004b437f0c0c0c7e36040c0c3b0c0c100c
  | 6, 12 => 0xc0c0c0c0c7f04100c5f37250c0c0c4b0c04107e0c5d8a5e9a0c3a440c87047c
  | 6, 13 => 0x2040c0410190c2b433535815a100e0c04010c7e022535100c82000c680c047d
  | 6, 14 => 0x27e0c4b045e252b4b83997f000c0c910e4435374b10100c0c510c0c04810225
  | 6, 15 => 0xc0c0c1025100b35044322350c0c0c0c7c817f04028310660c2b0c010c5d0c1d
  | 6, 16 => 0xc0c4b0003048e810c1b0c0c85107f4b388e0c0425250c357c7f040c0c1e020c
  | 6, 17 => 0xc0c0c0c830b6804040c7c01910704811e075e0c0c048f010c0c80447f0c0c90
  | 6, 18 => 0xc1e7e93197f100c0410817e290c047f0c0c0c510c4b810c38510c0c7f1e7f04
  | 6, 19 => 0xc100c0c997e870c7e041081010c0c0c0c0451024b800c0481001b0c100c250c
  | 6, 20 => 0xc0c38018f104d0c02015e7f044b010c4b5d910c0c04834b810c5e0c2504510c
  | 6, 21 => 0x5d0c930c101000020c9a0c10107f0c660030020c100c100c5e0090950281910c
  | 6, 22 => 0x81100c0c107e0c7f7c350c810c7e80190c0c5e0c049b0c4b0c910c8a7e81045d
  | 6, 23 => 0x25354b7f0c0c830c870e5e844b0c4b8191440c1b0c005e450c0c7f5e430c1244
  | 6, 24 => 0x12667c44100c380c100c8610100c2a2510836c310c4b0c932b108c0002020c0c
  | 6, 25 => 0xc5a1e8f5e0c100c0c0c5e827f4b04800c0c0c00100c040186000c8c0404957e
  | 6, 26 => 0x664410994b8c0c250c0e040c5d4a4b040c04810c0e81100c0c7f100c0400257c
  | 6, 27 => 0x80103b0c10911e9c02040c5304003085102a0c0c10430c0c0185360e0c7e0044
  | 6, 28 => 0x44b259d7e440c040c0c81100c810c5d995725107c44105d040c0481104b045e
  | 6, 29 => 0x5d0c0c0c10101e810c0c0c7e028104955a10100e0c005a38040c0c680c0c8730
  | 6, 30 => 0x830c100c7c0c0c01840c8181010c1010020c4b0c0c2b101082002b0c7e0c1293
  | 6, 31 => 0x40c040c02108104047f017e839e070c0c0c0c81100c047f5e0c815a9943004b
  | 6, 32 => 0x17e0c860c4b020400687f015e070c00220c10101051620c0c074b4b0c2b0c04
  | 6, 33 => 0xc0c258404930c253b0c0c100c6681810068100e0c0c2581836635012d02100c
  | 6, 34 => 0x86021002042a93860c7c8c7e0c44250c0e0c835e447f7c0c040c100c00010c04
  | 6, 35 => 0x514b7f660c4325007c0c0c250c9f040c0c0c103b4b0c0c7f43250c010c040c0c
  | 6, 36 => 0x8110040c800e0c25040c10257f872501810c0c850c1e100c049e5d5e810c0c4b
  | 6, 37 => 0x830c0c0c86830c04041d010c0c0c2b5e0c0c3b0c100c3e0c0c124b0c042a7e0c
  | 6, 38 => 0x430c10250c010c0c0c0c258191250c1e0c0487257f0c660c7f008fa07f0c0c7d
  | 6, 39 => 0x9380434b010c0c0c10910c647f00100c740c0c84012a100c7e0e0c0c7f0c3512
  | 6, 40 => 0x440c0c122d0c860c85040c004b0c875e9a7c878c000c0c0c534b507f020c0c25
  | 6, 41 => 0x100c2581100c107f99252500931e0702250c0c100c250c0c0c46937e1035100c
  | 6, 42 => 0xc0c0c047e7c000c3b9e7e0c020c4b430c04512a040c100c7c0c0493107e210c
  | 6, 43 => 0xc00100c81912525042b255d0c0c1e870c7f2d010c0c7f7d0c6e0c255a870b7f
  | 6, 44 => 0x350743800c0c187e10803b6d0c850c0c0c7f0c0c81041937007c850c0104047e
  | 6, 45 => 0x447d811058000c04100c507f439e910c0c25680c0c100c4b7f7f0c257f7c0c7d
  | 6, 46 => 0x8743810c10810c350c2d0c7f0c4b011d7e0c85910c041251817f0412012535
  | 6, 47 => 0x4109125800c010c100c108421070c7f8112100c7f0c7d852e93a10c0c0c461e
  | 6, 48 => 0xc04350710930701040c7ca25e0c7f0c7c817f847f350481430c1e040c855d66
  | 6, 49 => 0x47e04040c810c0c100c1081817e377e0c7e00256b040c7c930c2ba3807e2151
  | 6, 50 => 0x21103766043104000c7e002502047f0c0c46040c4b7f4b0c664b047f0c100c84
  | 6, 51 => 0xc837f040c046f7f7e7f0c0c104304100c0c2a0c0c0c1d842b2b10840c442a0c
  | 6, 52 => 0x5e4353850c100c100c7e048c0483811d81a5120110005a81810ca40c10100481
  | 6, 53 => 0x4b435aa7100ca60c0c51020c810c810c107f7f150c0493807e21441004010c0c
  | 6, 54 => 0xc0c3a0c048110525d1010918135250c107e5a37027c040c93440c0c7e3b4b0c
  | 6, 55 => 0x43510c0c0c0c85107e0c0c10440c1d0c0c0c040c7e10857f9343810c807e0043
  | 6, 56 => 0x40c100118010ca8810c9a0c4404810c810c7c0c10010c04800c02
  | 7, 0 => 0x5e04040c040c0c5e040404040c1025990c04100c0c0c0491810c040c10047f0c
  | 7, 1 => 0xc04040c0c4b0c0c040484810c045e0410044b0c100c040c8c917f100c108481
  | 7, 2 => 0x484040c5e8110840c0410100c10850c0c660c0c7f5e04109181047c10040c04
  | 7, 3 => 0xc10041010810c040c04100c4b250c8c4b0c040c0c848104835e100c4b108c0c
  | 7, 4 => 0x40c818310104b0c041004040c81040c4b041004108c040c0c7f7c0c105e044b
  | 7, 5 => 0x830c0410107e10040404047c1083040487040c7c10100410830c4b108c0c0c04
  | 7, 6 => 0xc0c7e0c0c0c0404047e107e0c04047e1010047c0c0c1004800c0404100c0c04
  | 7, 7 => 0x1010100c7e04047e040c040c107f7e800c0c857e0c100c4b0c910410100c0404
  | 7, 8 => 0x40c100c04040c04910c100c7e8004100c1010850c0c8004850c040c0c100c10
  | 7, 9 => 0x404048481040480040c048504
  | 8, 0 => 0x4040404
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 151 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 151 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144))))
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
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1699 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 1696 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1699 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400))))) (range_split (range_split (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496))) (range_split (range_split z5_512 (range_split z5_528 z5_544)) (range_split (range_split z5_560 z5_576) (range_split z5_592 z5_608)))) (range_split (range_split (range_split z5_624 (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720))) (range_split (range_split z5_736 (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)))))) (range_split (range_split (range_split (range_split (range_split z5_848 (range_split z5_864 z5_880)) (range_split z5_896 (range_split z5_912 z5_928))) (range_split (range_split z5_944 (range_split z5_960 z5_976)) (range_split (range_split z5_992 z5_1008) (range_split z5_1024 z5_1040)))) (range_split (range_split (range_split z5_1056 (range_split z5_1072 z5_1088)) (range_split (range_split z5_1104 z5_1120) (range_split z5_1136 z5_1152))) (range_split (range_split z5_1168 (range_split z5_1184 z5_1200)) (range_split (range_split z5_1216 z5_1232) (range_split z5_1248 z5_1264))))) (range_split (range_split (range_split (range_split z5_1280 (range_split z5_1296 z5_1312)) (range_split z5_1328 (range_split z5_1344 z5_1360))) (range_split (range_split z5_1376 (range_split z5_1392 z5_1408)) (range_split (range_split z5_1424 z5_1440) (range_split z5_1456 z5_1472)))) (range_split (range_split (range_split z5_1488 (range_split z5_1504 z5_1520)) (range_split (range_split z5_1536 z5_1552) (range_split z5_1568 z5_1584))) (range_split (range_split z5_1600 (range_split z5_1616 z5_1632)) (range_split (range_split z5_1648 z5_1664) (range_split z5_1680 z5_1696)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1760 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1768 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))) (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 z6_1088)))) (range_split (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312))))) (range_split (range_split (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split (range_split z6_1488 z6_1504) (range_split z6_1520 z6_1536)))) (range_split (range_split (range_split z6_1552 (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648))) (range_split (range_split z6_1664 (range_split z6_1680 z6_1696)) (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 324 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 324 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (17217243689335598890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128832__k11_aux

theorem PEqualNP.Outside.V_meta_128832__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217243689335598890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217243689335598890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128832__k11_aux.upper, PEqualNP.Outside.V_meta_128832__k11_aux.lower⟩
