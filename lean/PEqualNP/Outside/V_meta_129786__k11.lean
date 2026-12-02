import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129786__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cf
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xa0a0a0a00f0f0f0fa0a0a0a00f0f0f0fa0a0a0a00f0f0f0fa0a0a0a00f0f0f0f
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xcfcfcfcf00000000cfcfcfcf00000000cfcfcfcf00000000cfcfcfcf
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aa0000ff00ffaa00aa0000ff00ffaa00aa0000ff00ffaa00aa0000ff00ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff000000ffff00ffff000000ffff00ffff000000ffff00ffff000000ffff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xffcfc0cfffcfc0cfffcfc0cfffcfc0cfffcfc0cfffcfc0cfffcfc0cfffcfc0cf
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x20202020cfcfcfcf20202020cfcfcfcf20202020cfcfcfcf20202020cfcfcfcf
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaaa0aaa0000f000faaa0aaa0000f000faaa0aaa0000f000faaa0aaa0000f000f
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc0cfc0cf00000000c0cfc0cf00000000c0cfc0cf00000000c0cfc0cf
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00aa00ffff00ffff00aa00ffff00ffff00aa00ffff00ffff00aa00ffff00ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff000000ff0f000fff000000ff0f000fff000000ff0f000fff000000ff0f000f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x2a202a20c0cfc0cf2a202a20c0cfc0cf2a202a20c0cfc0cf2a202a20c0cfc0cf
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffa0aaa0ff0f000fffa0aaa0ff0f000fffa0aaa0ff0f000fffa0aaa0ff0f000f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff000000ffcfc0cfff000000ffcfc0cfff000000ffcfc0cfff000000ffcfc0cf
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff202a20ffcfc0cfff202a20ffcfc0cfff202a20ffcfc0cfff202a20ffcfc0cf
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (10, 2), (4, 6), (10, 14), (12, 14)]
def r1sG : List Nat := [4, 8, 10, 4, 10, 12]
def r2sG : List Nat := [0, 0, 2, 6, 14, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36a54
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_37
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (5, 1), (33, 1), (5, 37), (33, 37), (36, 37)]
def r1sG : List Nat := [4, 32, 5, 33, 5, 33, 36]
def r2sG : List Nat := [0, 0, 1, 1, 37, 37, 37]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa8aebae88df49ac66d69e3502efdd135
  | 4, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880000000110000001100000000cf300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469a30c866883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x14432baaabc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38031fc387c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_37 == dom_37) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 5 := S_37.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (34, 2), (4, 6), (38, 6)]
def r1sG : List Nat := [4, 32, 34, 4, 38]
def r2sG : List Nat := [0, 0, 2, 6, 6]
def mpG : Nat := 0x1f
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000000028000000284400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 4 := S_38.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_41 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_41 : Lower dom_41 roots_41 goal_41 5 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37

def isoMv_56 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (10, 2), (4, 6), (8, 24), (10, 14), (10, 26), (12, 14), (12, 28), (20, 16), (20, 22), (20, 28)]
def r1sG : List Nat := [4, 8, 10, 4, 8, 10, 10, 12, 12, 20, 20, 20]
def r2sG : List Nat := [0, 0, 2, 6, 24, 14, 26, 14, 28, 16, 22, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad69f779
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50505050aaaa000154015402222222205050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf89e001f6064076
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xda8f509f04ec257
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c915863723616db9074
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(4, 0), (32, 0), (5, 1), (33, 1), (34, 2), (35, 3), (4, 6), (5, 7), (5, 37), (38, 6), (39, 7), (33, 37), (36, 37), (39, 37)]
def r1sG : List Nat := [4, 32, 5, 33, 34, 35, 4, 5, 5, 38, 39, 33, 36, 39]
def r2sG : List Nat := [0, 0, 1, 1, 2, 3, 6, 7, 37, 6, 7, 37, 37, 37]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 18
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2f7c1882
  | 3, 0 => 0xd536aa1ed08725a8b87bf42fa51150526a5243fe56cf829632036d78196eca1201d5bb76
  | 4, 0 => 0xf9393048f30447dfdd6026d8db6b3943d8a9a924d0d4965db9298a1eaecc27ebaa1ca37582eb26087ea6ce1f7aa5cb2f6fd3505d6a0cfd4b630cbc9352b7160e378479d7366dab3b
  | 5, 0 => 0xb6f5a4a5b2f4a1b5a77179049b5b931992bf07eb8fe2317a708f56696ebc81c13e9727f52b6625b42b3eec7d
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cca0000000f000000000ffa0000000a0ff000000005500000055ef00000000cf000000cf
  | 0, 1 => 0x5500000000aa000000ffaa00000000af000000afef000000efaa000000aaf0000000f0dd000000cc
  | 0, 2 => 0xfa000000faff000000aaf000000000ff000000f050000000500f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0xc0d3181863580c0a298ce631a5067314c60218c023
  | 4, 0, 0 => 0xc0a319c50494cea490ce441a40a419db0419d9041a4f143aa05449c8541a4ee41a4ec449c4541a4ef449dc5449da54
  | 4, 0, 1 => 0x18150419c904
  | 5, 0, 0 => 0x6754100349c8834ccea500d27120d2754147549d4b21a4ea500d276a012751528349d4a349d455
  | 6, 0, 0 => 0x1a4ea4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x98c25c50716584f8e9253b8eae3a
  | 0, 1 => 0x484adedb0a2dbebefadacdf17632
  | 0, 2 => 0xffb7fbed803fff490483a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bc3fc01bffd80e400253e4006ff
  | 0, 1 => 0x3fffe403dbfffffdacff006f0
  | 0, 2 => 0xffb3dace403fc0090003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 29
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x93dca42b
  | 4, 0 => 0xfd709a4ef027716eeb2e697ee7213d63e3203a73d67b97cecd4b4082cb872bd7bd03a96da6563e02a06bb89c9ee81a7f9c6b57a28ca2f33176e5fe7b756fea856ec2c0b35fad76f045a9bd3241a8ba423694e4722d5445f02a0faba6222e0d121ab3b7c21671b397144476810cc47299031aa926
  | 5, 0 => 0xdea51488c4a547d2ba6e77cea7119739a58940fea25e47988ac538fc76e5fe7b661cc8035e2627a44c934d073bfcf2ea385d57c4195b4b5b059a1708
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010006100401000a100000010210000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x64accc87b5a039622544d1
  | 5, 0 => 0x12010000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 0, 4)] (by decide +kernel) (by decide +kernel) low_41

namespace S_46
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (32, 0), (10, 2), (34, 2), (4, 6), (38, 6), (10, 14), (12, 14), (46, 14)]
def r1sG : List Nat := [4, 8, 32, 10, 34, 4, 38, 10, 12, 46]
def r2sG : List Nat := [0, 0, 0, 2, 2, 6, 6, 14, 14, 14]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5728dcf
  | 4, 0 => 0xd9456f18cfc4b045be5f5be87bc1298c
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222200002223414000014142a8000002a804444000044440a0a00000a0b555400000002aa800002aa8404000004040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5774474457045634
  | 5, 0, 0 => 0x5744
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x49f61e2ad827a54fae40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fe0e03f807c00f83e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69bcb7b41a528307634f9281363677dc1a33165f41
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x22
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030000, 8, 24)] (by decide +kernel) (by decide +kernel) low_41

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 0, 4)] (by decide +kernel) (by decide +kernel) low_56

namespace S_47
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (32, 0), (5, 1), (9, 1), (33, 1), (10, 2), (34, 2), (11, 3), (35, 3), (4, 6), (5, 7), (5, 37), (38, 6), (39, 7), (9, 41), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (46, 14), (47, 15), (33, 37), (33, 41), (35, 43), (36, 37), (39, 37), (40, 41), (42, 43), (47, 43), (44, 45), (47, 45)]
def r1sG : List Nat := [4, 8, 32, 5, 9, 33, 10, 34, 11, 35, 4, 5, 5, 38, 39, 9, 10, 11, 11, 12, 13, 13, 46, 47, 33, 33, 35, 36, 39, 40, 42, 47, 44, 47]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 6, 7, 37, 6, 7, 41, 14, 15, 43, 14, 15, 45, 14, 15, 37, 41, 43, 37, 37, 41, 43, 43, 45, 45]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 22
  | 5 => 50
  | 6 => 48
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x36099261
  | 3, 0 => 0xe6d42bcfe4ce64d9d30f019a9109f6d17f11ae2e4ce1b46b48b5ecc4323e8c9020c77d8a
  | 4, 0 => 0xf37f3988dbbda30dc7b5f1c3bc2d4cf99e8247ef9a49c543988615148e05271d850411c882a93e7f6a6a8c2e5a4b8c04593ccb864f986dca4c001c543da025273a07d3b136a4541f332d26040b702b6407d7d9ee03fc5a5a
  | 5, 0 => 0xf17f0b9bea19ed93e7d5b861e6fa5e96e43552a9e1be5abcdfe7b359ddd54f6dd534951fd4d43a18d38c36e4bf5d6e27bef27fddbd2303eab8c94d59b17a2ebfaa1bb454a90cf3d6a78c522f9f81e61c9f68961a9bd044a494f2743e910c52b98d704d7789d7fc0185f3f76c82fd4e547b40d93276397b386d51ec595ed5916c5b4053b457a8023e4ca09def434f61d841c9744e4137b5783d9f6402371896cc3310b3492b8dcb5d285d950f25b0f9f024d7809217d862ba17861a1313f7efef0bfd75490bf24d49
  | 6, 0 => 0xff34a24cf2ee13aef2898410ef520e6ce7d665d6dd229a27dcbcbfbbda8bdfaecf99e309cb6b1e10c6d3dccdbfbf85dbbeb3f465bd2214a9b4931f91ac515e29a3ae2370a37fac28a319766d9c70c63f98fa57c19107ddc88d6f8c528a3f56047df175d96ce020e06c9685eb67a88b0a5cb65ad259285e39546b4505532edde44ace58f54617139e414f33eb3716561436ca86e63654b14c235c5f341f7033c919fcdcbd19e066be13c2256f12a2c9fe0ec2a82d06a6168f0514ee4f014a570f
  | 7, 0 => 0xf2e99ebdd975ad84cec1e1d5983672418151f4be7f3856a27bde9db26bca2ef049b826cb3c6da0a328b59dc2058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c0aaa00000fff0ffff00000000eaef0000eaefaaaa0000aaaa00000000ffffeaef00000000c0cf0000c0cf
  | 0, 1 => 0x555500000000000f0000000ffff00000fff0d5d50000c0c0aaaf0000aaafaaaa00000000aaa00000aaa0555500005555
  | 0, 2 => 0xffff0000fff0fff000000000555000005550ff000000ff00aaaa0000ffffaaaa0000aaa0f0f00000f0f0cccc0000cccc
  | 0, 3 => 0x555500005050cdcd0000cdcdaaaa0000bbbb0f0f00000f0faaaa0000afafcccf0000cccfcccc0000cfcf333300003333
  | 0, 4 => 0xeeee0000eeee000000003333ffff0000f0f0ffff0000ccccffff0000eeeefffa0000fffa555500004444ffff0000aaaa
  | 0, 5 => 0xffff0000fafaaaaa0000a0a0050500000505000000000f0faaaa00008888111100001111fafa0000fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x402
  | 3, 0, 0 => 0x7182314d30c500b314028c5009314020c51c6314400c00c23
  | 4, 0, 0 => 0x15140641472ce414d1d54005003315444c43474c2414d1d24347282414728e4347242414724e4450182414d1cf4347202414720e414d0034
  | 4, 0, 1 => 0x14d1cb41c338245c51c9414d1d341400ce45d61c34
  | 5, 0, 0 => 0x5c53470d4535140b51544474d403470c240051c3391440870255114d809514033825511298094551141b514d45a0d453561c355c54502545511643514d4504d455113d85
  | 5, 0, 1 => 0x15445e0d4014d1c9435140a094545028e515445361544472025351409094545024e55104dc094535140f551029c094551141d500534721055103dc5351408094545020e5
  | 5, 0, 2 => 0x15441371453470c25511218094551142155111d309454502ce55111ca094535141558053470d4545a0ce514d1c3394551141f51544473d4014d1ca435141309453514125
  | 5, 0, 3 => 0x1623470d575914035
  | 6, 0, 0 => 0x90551140a6005511218516235140360055111ca514d4500c265284500c2680535140365119d00c2601444360251544500e6694551140a6154403702614d4500ce690551140868c5511403600535140a5
  | 6, 0, 1 => 0x1445020259544500c2600014d1c345c5351403600551021c500d4500c250054500ce500551129851544500eb601440370251544470c2614d591403690551142a68055111c3600551141351544500e96
  | 6, 0, 2 => 0x8055100dc60055111c850144504c250053514095014450282500551029c5b8551140369144500c26945511408600551140f50144470c25154443602694551142d600535140851544500ec68055110d86
  | 7, 0, 0 => 0x535140350144500c250055100dc5154a11403615446740361544500c260055110d85805511403600551140a590551140360055111c3500551140859455114036
  | 8, 0, 0 => 0x55114035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa4301800290bfdd5bfff018a9297f6fbbca5edb6ce0003f9d5ba5f018a9297c062a4
  | 0, 1 => 0x5a1008210070002a4fe3fff56ff8c06084a5edb6ef297804220a42db6461684924c7
  | 0, 2 => 0xffffffffff8c060005a124910fe0ff8152a5eff7dee97b6db38e63e1f026d4c763c0
  | 0, 3 => 0x5a1209216f4c763c6a5efb7cec670783f6a5edf6dead7c763e4b531f8f492b389c3f
  | 0, 4 => 0xb5fdfefe000389c1bfffe1fab7ffc763e4fffdfeff3ffffff7b5a1048313fff6fbbc
  | 0, 5 => 0x3fffeffbda5ec168a0600100c60001e054a978643204a020101f9ffeff39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36db003fffffc00ffc924003ffffffffffedb6ce000db6fffffc92400000db6fff
  | 0, 1 => 0x3ffffffff00000db6c00ffedb6fffff249000ffedb6000004924c7
  | 0, 2 => 0xffffff003ff249000001249003e6ff8000fffffffffffb6d800c67edf000c4df6fc0
  | 0, 3 => 0x1249000c4df6fc7ffedb6cfce60483ffffedb6ffcc4df6fff3137dbfff3b20903f
  | 0, 4 => 0xfffffffe00000003fffffff003ffffffc0fffffffe3ffffff38001249303ffb6db38
  | 0, 5 => 0x3ffffff38ffedb6000000000c7000000fffffb6db0000000001fffffff38
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 3 => 1
  | 4 => 19
  | 5 => 135
  | 6 => 253
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8ae9df2c
  | 4, 0 => 0xeea0c835c1e3b234bc70ce72aadf0212a319766d905697918cbe461b8a208c937b8e5fcf6c945f6f638ed18b3d9f64023c2a4618336b7ca22e4da0841e5d73381ac521c212811d0a009910d8
  | 5, 0 => 0x7e660d117cbba2107bde9db27b3b1a567acdbb9b79cb17f975ed35ed74de3d996fec46c76e1112766ac3596d6a51b02969895d1b6979d13367d2b18062e5f4f661e657105ab8edb05a3e5029546b4505537cc972508c88054fe477fc4bfc22cd4b80a77e4b0d53b649b826cb48dd25c2465417d643d20fe6420cf5c741d186483eaa55cd3c53f8d03ba04c273b576e793add7e7538935faa3712d7f035a2d5933120edb030b5fb33307b29672fd93da52d4c81232ce54a6a28b59dc2264dfdf524725124241d4d1c230353b721e0948020d9ffae1df1c12d1dc192ce1da9c96015f2bee614ef6d5d11b3da840f8615460af8a10f058fe465049bc452010372dc
  | 5, 1 => 0xf2898410f2385886eea88658ecf8ab4aece760cfe92af8e0e8bd0804e225bb8fddfdb454ddb8521adcb03db5d9bc4a7ad98186fad975ad84d413334bd18f0d01cec1e1d5ce67dc86ce09bedccdf6bb8bcdbdb488ccd26376cb6b1e10cb5e881fcafb66f7ca80c970c3bf42b9c1c66d6dc0de7469bd9be83bbca2d123bc6487bfb60b84aeb414892db3e9c7d9b35ef9dbb1c6fa16ad675019aa8043f2a3f99a8da2fa96a99e105a449cbf3f6a99eb08a295940814952f787694b4ca6b92c834cc8f373cf38dd36f468c0fe4ea8bfa6e688bb319d68b059fda8a7c5a3c884ac78a86d324918658870a8635382d85ff0e1182bc81c8803f342d7fc88e8d7f970053
  | 5, 2 => 0xfda943e2fc6c44a5fa821367f9be67b3f711396bf3b8c31ef2e99ebd
  | 6, 0 => 0x43380f9040f974af3f42ac8c3d9e1e723b576e793b28c1d23adc66a73ac7969338e425023752c90a37397a4e3645a9003602a4dc33ec86d53370cdf63321440530d6ffe230499d7b2feb7fd12f9f757d2ece6e812d532f8b2ba0e59d29ce8d8629cbcfec2896bdfe26e19bf926cd203e23f7e92423941d5b22c0355e22bc7a4a21de4b0821c360111facb8561e8492181bd883b61bb76bd81a50f1c019c50d8a17ed45a314bc681a13e9001e137fdc2e12ef853512550207117b9b0a115886ef112d08c50ffda3820f49110e0e7023560bf0396e09e86dfb09bd6021097b2278079ed6710641460f0628cfec05db5b8205427a1e053fdb7b0352024a0257c965
  | 6, 1 => 0x855cdd6b838b533f82e9254a80538a1c7ffebd7f7fa40e6c7f3856a27df55b907cf4cfdc7cb1d1a97c1ba1ea7b34c34d7a2ae7427954ea73794e7baa78c2994177d47fdb759fbe6d7436c2fc735d5bff71f6c462719924807167d63b6f74bc726eef96c16eb024076d13ab906cee0d7a6cda62046ccdcd166b6a5fa76b4aab856a6fe81769753411680be3aa678a9d1c67243b1366e558d1667d854765eba277643bcb12626ee82d6199633c60e5074d5e850c2e5cee5e055ba028a85ac8c95f59af5aa058fce1635580c955547fcbb95290905450ae33c74fc8a2854da364de4c7768a74b8a6aaa4a6988754970cc8e460f770545e89c5645dc8d8143aa6ef0
  | 6, 2 => 0xc38269b2c1d923f7c066cd23bfeb6912be2f86ffbdcaf761bcf39d61bc9aaea5bc20111eba9381bdb98a0a69b942854cb83c4765b6522288b61f06c8b55e8a67b37fd439b317d927b2fcac0fb13bedf6b0b497b9aa0e7879aa08b99da892be35a8640d78a848e060a835d8cba8076183a7a8cba9a6972a93a5b3d0dba58c2fe5a3abdce0a3a686d79fa9b1759db35b619b806a21991074b098cbe07998c5d9dc984c2d2e9774e46f958f6af2951c7dbf92c26ce3915af28d903964ed8fb2ad108f977ff88f6d2d8d8eb098a68db76d598d9cd6c78d990ef48cca83998b0d15b98a37eba789bd03a7886387fa87659d5886e3004086a4ad49865412198594a18a
  | 6, 3 => 0xfd811e5cfd31b98dfbccc997fb1f86a4fae0e8cefaa79ad1fa8c0fccfa7a64eef94e68b7f7a8169ff71d06d6f6d4dcd0f69f542df5a92930f4a9f5c1f3ffd0e7f3adac55f34f8eabf2e67715f2bf9c66ed3fa77eec8120f5ec5e1b31ec224d2aeaf55d81e8457dafe4de95fbe3f90e85e36264dde35cd0e7e1db9dc7e1ccd6d3e047ce06df139509dd60eb97da270f2ed9b7ad58d8bda17ad7c2ee4fd6a58d96d628af5ad56ef53ad4683e24d2ad1fe8d11cced3d0d157b6d08351f3cfd813ffcfc0bdb8cf937a5acf73437fcef53eedcc8bca60cc709d48cc33711ecb5b9228cb0b42a6ca851d4cc8a5e75ac88e6be8c6174aa0
  | 7, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd37ae575d0d157b6cb56f506bcaa8a54a7be4e76a2db35a467219c70578aea253f42ac8c3c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc2020021440180071010080a2020881c4048400880800010803000a202001802000010040d80031010000a1030000000800000000000508100000003000000040020040c0007080000021010010a2020a0388080407101214022004201c405002148008042900a14402014281c400510288090a6010004885200
  | 1 => 0x62881000c91020018a202000184000042081000c110100102204001044080003081000c0102001822040000840800070810080620200000002001004040c07101210c02026800440400038404000108180006103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x61480470c01851040040040c0081
  | 5, 0 => 0x38c70f6c46996085d64d51ce51348e4503ce34c2ca1c90c0
  | 5, 1 => 0x5049648173816631224c77c63d451b52181f79374d24d64e
  | 5, 2 => 0x51798b59484d78c6e269b3937d050b5d37628615d359e621
  | 5, 3 => 0x4de39c4e6a214e15a484a79429452088e9cb38e3a628494b
  | 5, 4 => 0x214614db78f
  | 6, 0 => 0xa6a4ed48c390410b1040da4c48f42b4539d99ea4924e9426
  | 6, 1 => 0x9a9b6c3d1bce4104119d241f3d04a749042d4929edb9346d
  | 6, 2 => 0x454ce74f27ac7e74274ee9e94ac331c10417427b13b50a62
  | 6, 3 => 0x3e74294a7a4c491a6d9d289e4914a9a8d471892a90c67492
  | 6, 4 => 0x7a99d9c674144e78712d2c679cf3d041341e36f2e9a90410
  | 6, 5 => 0x4124e799341240bad09d9b10aa28ac4d4c6a7dfab4b674a7
  | 6, 6 => 0x417490d4da4e42ac619e7c92aae42ac51a4b2e7c6c5279b2
  | 6, 7 => 0x13b679e74115d0b357a1a674104b141046c3d1b7442d
  | 7, 0 => 0x123cf3e74a740f3cf3cf48f3d09e740f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 3 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 4 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (32, 0), (5, 1), (9, 1), (33, 1), (5, 37), (8, 24), (9, 25), (9, 41), (12, 28), (13, 29), (13, 45), (20, 16), (48, 16), (21, 17), (49, 17), (20, 28), (21, 29), (21, 53), (33, 37), (33, 41), (36, 37), (40, 41), (40, 56), (44, 45), (44, 60), (48, 56), (49, 53), (49, 57), (52, 53), (52, 60)]
def r1sG : List Nat := [4, 8, 32, 5, 9, 33, 5, 8, 9, 9, 12, 13, 13, 20, 48, 21, 49, 20, 21, 21, 33, 33, 36, 40, 40, 44, 44, 48, 49, 49, 52, 52]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 37, 24, 25, 41, 28, 29, 45, 16, 16, 17, 17, 28, 29, 53, 37, 41, 37, 41, 56, 45, 60, 56, 53, 57, 53, 60]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe3c1d732782e51cd03425ce7
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444444444444622222222222222200000000cccccccf333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x11a3d5a3aac6885
  | 7, 0, 0 => 0x468e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 19
  | 7 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcfc26487303d9b78000ebfdbfff14024f80fe00007801f92c64ebc4930310020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8d02648772fd9b780007edbffff81240fd0fed80afa61f80d65e1c4072f81240
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 24
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf74a8e9bf71871dff6b9c127f62dadc8eb81c792cef6ce76b075dbd2af7648c1af62e59990f5561d8b84ec7a84c460558141b8e2653667d861c1332d43e2c35c3a76f0b32561d0b822a464bc1d5a9ac71af66afe186855a51698f794163a46dc
  | 6, 0 => 0xe8865fd0e335c3d3e054aec2dda09adcd3b21256cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db479dde1a323d1d69c6afba4938a29818cff9f0a788d02856921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0130ead9672f8f293226460bbe1acbddc71944d73e1269e6c3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000000e103021000e1010000400003021030a100c01030210180100c010100002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x30b822a9a98476515043210
  | 6, 0 => 0xc77d87c0778dc8d7dddd77dd7cc770c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (32, 0), (10, 2), (34, 2), (4, 6), (38, 6), (8, 24), (10, 14), (10, 26), (12, 14), (12, 28), (46, 14), (20, 16), (48, 16), (50, 18), (20, 22), (20, 28), (54, 22), (40, 56), (42, 58), (44, 60), (46, 62), (48, 56), (50, 58), (52, 60), (54, 62)]
def r1sG : List Nat := [4, 8, 32, 10, 34, 4, 38, 8, 10, 10, 12, 12, 46, 20, 48, 50, 20, 20, 54, 40, 42, 44, 46, 48, 50, 52, 54]
def r2sG : List Nat := [0, 0, 0, 2, 2, 6, 6, 24, 14, 26, 14, 28, 14, 16, 16, 18, 22, 28, 22, 56, 58, 60, 62, 56, 58, 60, 62]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbf1c18d4b6cffbabac1fffb28af17671
  | 6, 0 => 0xc872f5e8a92b75249e7b792b7d4cefea5f32b75e1a3d9d91
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888888881414141414141414888888888888888d555555500000000aaaa0000aaaa000141414141414141420202020202020200055005500550055
  | 0, 1 => 0x15511551155115512aa82aa82aa82aa85500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x439815437605432505432105
  | 6, 0, 0 => 0x43a827604387650438255043821543982760432705
  | 7, 0, 0 => 0x438275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa926b06630e7955b653ffcd054f0fc00199cf186220820787e075
  | 0, 1 => 0x15f27f6b3f9ff58781f8a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaab2ef06638a7d553443ff80000fffd50199c7582228ab0005e07f
  | 0, 1 => 0x1ffe7fe3ff8ff07fa1f80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
  | 4 => 1
  | 5 => 32
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd070713d
  | 5, 0 => 0xff015bc5f6fd0ad0f687ccadf2824b78f1b6fdf6ee985e4ae3289260d5ce818fc6330426bcda4e93b9436c8dac60d47b98532ea0962bac2b93787a5488253e4f833f375f7c4ebb7070870fc767a4e7bf639473e56210ae1e5520dbb94a70dfc03b0dd7452942567f226651e719df4e0417b655ee0d4f12330c99170a01ad06c9
  | 6, 0 => 0xfd6d7d12f9219bcdf438b0cef15cd53eef945754e96adfead1229a47b9f5ec8eb88e7d9fb0c2758fa4e5cfaca21300479c08994085d3f3cd8159b5297d2307bf651aa8af616ad6cd55efed5e4a8681084a759e843ee011902957f7c720b8053b1a38d81412ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300000010004010000028400008510000000008000a1030001840c00021030010040c0002100000000040000000000184021440200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x84c7d52c897693b362a9857635134321
  | 6, 0 => 0x2e9ee223eee222222de9239e232ee
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (32, 0), (5, 1), (9, 1), (33, 1), (10, 2), (34, 2), (11, 3), (35, 3), (4, 6), (5, 7), (5, 37), (38, 6), (39, 7), (8, 24), (9, 25), (9, 41), (10, 14), (10, 26), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (13, 15), (13, 29), (13, 45), (46, 14), (47, 15), (20, 16), (48, 16), (21, 17), (49, 17), (50, 18), (51, 19), (20, 22), (20, 28), (21, 23), (21, 29), (21, 53), (54, 22), (55, 23), (33, 37), (33, 41), (35, 43), (36, 37), (39, 37), (40, 41), (40, 56), (42, 43), (42, 58), (47, 43), (44, 45), (44, 60), (47, 45), (46, 62), (47, 63), (48, 56), (49, 53), (49, 57), (50, 58), (51, 59), (52, 53), (52, 60), (55, 53), (54, 62), (55, 63)]
def r1sG : List Nat := [4, 8, 32, 5, 9, 33, 10, 34, 11, 35, 4, 5, 5, 38, 39, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 46, 47, 20, 48, 21, 49, 50, 51, 20, 20, 21, 21, 21, 54, 55, 33, 33, 35, 36, 39, 40, 40, 42, 42, 47, 44, 44, 47, 46, 47, 48, 49, 49, 50, 51, 52, 52, 55, 54, 55]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 6, 7, 37, 6, 7, 24, 25, 41, 14, 26, 15, 27, 43, 14, 28, 15, 29, 45, 14, 15, 16, 16, 17, 17, 18, 19, 22, 28, 23, 29, 53, 22, 23, 37, 41, 43, 37, 37, 41, 56, 43, 58, 43, 45, 60, 45, 62, 63, 56, 53, 57, 58, 59, 53, 60, 53, 62, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 15
  | 6 => 221
  | 7 => 391
  | 8 => 162
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2443b57b
  | 4, 0 => 0xfedac660e72c2e7db264511e9f1ba86a97b67dfd97b5819093d1cd8f62251830239e1eee1b3e1d35
  | 5, 0 => 0xf1c2fee5eb31eab8d596e445d2007e2b974bdbea970feb038eafe94a75c827f1724c92755a9dfa9253ec64af25d61d33128d747f0b284a12074399a4
  | 6, 0 => 0x427a4a5d419375a93fe41e243f98aa6b3f484bae3c151c9b3a3f752d375708aa36f9d0713334366932fc7e7c31a4aed2300526653005149d2fc72ca22f89a8812f232c442ecc4cda2e6e26ed2c2e51942bb1855c2b7704a12acbb27a2a4b54ac29a12a3e298c2afd260bdf762542f54622d8f251223cdded1f69f8311dbce7291b1ee16219f08534177f88481747d05b169b1719157b456815438d7b148e9b8613c86cbe1374ab1712d0d974123931b211135bd91100321e10f67c01108d56fb1060ff8e0f767cfa0f4aea010f47b66e0e96a68b0de1bbc50c9263ab0bee38290bb2b8d70b368f5c078a44df054c2c580495717302856c0800bf18a700710e41
  | 6, 1 => 0x944b621493ca2cf292471f34906e3c91902357128ec156718d3ea8b88ac8737d8a8b0d718a143007897887ed886ab7fd880fed27878e82d6833bb76a81c67d7c805c0b0b7fc613137f8e5b267f5b05177e65bf5d7d94f34f7d8764d97cb0de5c7c49ea547b3832d679f1ee4476dd315673d4e46a72db4ed672ae08b57200ab406e619e266e15d1006daed7776917c98368db5e16679556a46787094965953d1d6582c66962a31a0a61190f456036c52e5f8384b55f4ff07a5f1c9e2a5d7f41d55d013caf5b49d88157f8662e550ff9ab53dc6e4f51146dc1503eca034fe6bec14c2717ee4bbcfe6f4b5aa58748abebed47e7a2b84755e846465d31f0457a8313
  | 6, 2 => 0xdb5601fad8cb0881d881f9bed84dc8d3d6568f88d5cd44c6d1dbd377d1c0e224d0df5a23d07069b6cfdd1c0bcfcd9414cd0aa3cfcadfa874c7ca0f80c7a4a16ac60a7666c5d5c5dec4eb3471c452bc3ec41a43e4c31a87c4c2d371c2c1f0b6cdc1dcf752c18419bec10ee1edbdd2414abb61a7a0bac908bdba04a7adb9e23409b80394c9b681184ab422e276b407f123b21f9a8bb0001035acd55072ac9d9885ac3b18ecab0731fdaa8e55faaa1c15f7a9ebb069a9c359c0a7cf13d7a683fe8fa655fa48a5c8de28a5c49c2da3ec6eb5a10d01b2a03bdef99ebc5f909e6cc6c29da33b759d4cbca09d13f6189c4ee6a89bcdb1869a4aa3c89911120a9842c670
  | 6, 3 => 0xfedd779bfec3e67afe7464c8fcdcd173fc91ecdffa5b4ee5f7e26523f683f982f603d51bf4d94cdff40f8089f25abad2f1b2c9daf07b17e7eecc850ceeb193b9ee853c4cea80acdbe9422cd9e7933b57e70bc314e61ea7a8e49552ffe1d334e5e112c699e10bcca8dfad319edf008f5fde7f1c40
  | 7, 0 => 0x2b7d99b12ad101ba2aa184d62a7ffae22a20277c29f4eb2e292ec3ba290c4662283b0d95281b2201279ce75e25999f73255eaa5025492096252ce78022f2c6a3214225a92118d8ca208cb32420179d6d1fde5fbe1f7ce5191df5c4f81dc0ed751d65b5511c47a9221bb968751b13bb7c19d6e25418b26e2218917f94187a62a617e17fa417dadb2a1487069a1423330213c04fec13602ce5108dfb000fcf05c80fc8eb900f856abc0f47b66e0e1717010de050250dc4a8b00db0d3410c1b94cd0b70e1e80b4a5c000afdd6200a6dfb220a3edfed0a364335086df8bb0756736a06a471e505d7d4d703e84179035fe7c90351243e028ca67a018519650069d022
  | 7, 1 => 0x4eb216044e4876704e10be834d595cf34d19e5974c450d694c2e2dab4c11f6064bcef2324b59e9114a4cbebc4a07ce474969cf124910e1cf48f220d548882d4b48089530473a6d9247106468467e11b7465d31f0463f6b2245eb319d455f94b34555d85f4516d089441ced8e440e717243ff470e43f8662a43f299ad434798fc42e485104099ee213faa646c3f73c4e33e098a5f3d71fd593d35d61a3bfbc27a3b1ea6523a851f303a6edc653a4aad49394fcac6382d8f7737c41bdf3729f27336dc39d836c90eb036948cac3582312934824e4b3403b3df32a284ca3085b1d12fa06bf22f7da8622ed106232d7eac952d4ca52a2d0b08af2cbfb75d2c4edd46
  | 7, 2 => 0x7b477b6579eb1b2978de2f9178c04389780f765b77496a097588598475187efb74f44fdf74391d8f715db15b7056d65b6fd038096e89117c6e09f0ed6e0026636da92b806c6b07056b5c6a0b6ac2bd816abb4c916a6356dd6a4a0e886a2d75566a161b4269fdfe6a69cae707688a54b267945c8f6722c01366f87fdc66c0728d65df9c0164f9b75f6398e38262b7c7fd629c6e7c624689f461e0431361c762735fc4a3aa5f00935f5ee804db5ee45f185b04eb6c5a757c235a2687af5827cd66580f57e758039e4a574a3c07565e118d562ee5515498b4a95431b23f53a4c05a53878570537ad372535b431e535253425271f78f50b658e44f6848214f5a6fd7
  | 7, 3 => 0xa303ad69a2c803c2a2795360a20c5869a1fc13b2a1e82bd5a0c6aa12a0a58af5a093d74a9fa8567c9eddf8a19e4ff7719d6869949c89e5a99c6d66999b9703f59b6f9ad19a75cecc9a470735990938839903f63698a2066196f04a0d96d01321964c72dd948c81099419aea492c559d791b18ab190e97ad990c116f78ff3586c8f3d59828e4e62f08d96fa418c3afb688baa2aad8b17f5608ac8737d8ac1d5438a0febf189ae061d890bfb0b88bd92638739d4ee86eeafff86bddedc86bb989c864345b384224d36841371a884075be383db0476816d22cc8023194e7f9934147eb814087d4a419d7d197eef7d02a2e17c8e16347c8a058f7c024af17b81fc20
  | 7, 4 => 0xd45e380ed317d4d0d23e9465d13543f8d10ff778d0c73f52d03a5185cf0ee494cd8357a1cb877e07cb5012d4cb349801cb14503cc8a781a8c889fe93c85246a6c6d9a3e1c5c90547c5c197f6c55adcc7c5550110c47ed87dc44c184fc38116fec3583e79c245b8f5c102d8c7c0dd1e2fc0324461bfa11cd6be4929dbbb61a7a0bb6114b9bb49c479b8fce3afb8cc0d4fb8c98da0b82ebfcdb792a617b737b8cab6c7113fb6622457b312af53b2f700ebb2121efcb177d426b155f393b0e9a2f8ae7a07f8ad5c62cbaad10d92aa9955a5aa5036e3a9744f92a8d0e661a8ca7341a7c8dcf2a78974f5a6768364a655fa48a51eb3baa37f1985a3731f65a333f748
  | 7, 5 => 0xfad88e93fabde7d5f9127ccbf9008fb6f6fb34a4f6b5bc52f4081177f3733036f311073af30b8800f308600ef2d509fff2c6f385f29802e9f21614c7f1dfc445f1bbfcddf0ccf46df09b91cef0275f24eff7e240ef4e4952ee803053ee62a3ccee2ae944edf34286ed916affed105b43ecb91f5febff9629ebbb6a07eab507baea5edef2e7bede4ae6d3c175e66072a9e65553bee60c210ee57ab028e542f83be529538ce3886767e30df211e1d5d790e1842487e112c699dffb111edfce5343df99d6a4de91cd35de90a8c9de08cb8cdd22f5f6dc91ce6bdc515254db010e31d9e0ee8ed8fccb51d8536356d809fbf4d6827ea1d64f2076d5220327d51f7162
  | 7, 6 => 0xfffea3a6ff3d1588fe6d91adfbf469bdfbc1bc8dfba0a2cafb0be4a2
  | 8, 0 => 0x6952e2d9684ad96a6716b473668b0c22659019af63e033f760c081b7608a602b5b1760205a0f56b158bcfd23555e780a5514da2a509f8ca3509cfade4c8d80f446cd9c504691d9b843cfd02243cb072843a4cbbe3efea07a3eca17bc3bcc4b8e3889bf7236aa157733dbc03533ac494931dfadd331c32ec33069bd2d30452eee2f1583e82d2b64b72c4612372616df2124f1d90e22b3913a21f40ce01eb180c41e135a8d1d3ebfa81d291e511c1160c61a51558f196939d216ed244d15f35848141f8fdd140ddc3211c9fc5911b6e00f10af57190f1c517e0bedd9ed0a6e47250a4a18090907828d063f5ebf052b8f9904be9b5d043b1bdf02b75e6a01c0cf2f
  | 8, 1 => 0xc58557c3c52d073fc2d474bfc2157f87c18ac36bc0d361dbc026c9e4bf8bfaeebf75efa6be620e8cbd90d5bfbab4727ab9653685b806c79fb7794bf6b6c414e4b6b375dab1838f47ae08364caba7945faaea7c7ea8fc3611a888922ba7cc66c2a77db8c7a7787976a64e8b36a38fee89a31a70daa156df12a0c6aa12a039bc459dc6e8679b9526e9993e76f198a6ec6895546bd09492ddb2935864a68c0b847c8b1d15ca8ae474e1895dd9a188c8f860877f470c86ac8c4885b3ccb183490ab082fc963681555e5381127705801c3ae37db0481d7ad078527a98c06576d9ecb17278be2071e796956f36b6b86e85e98a6e52937b6ba4e8a06b3d020a6a75398c
  | 8, 2 => 0xff9fd6b2fe96364ffc4e4806fa359d84f87f3071f79c521ef43dcd05f42e45c1ef7c4fd9ed652011eac36ef1e9877a69e68136c5e407de2ee2760958e183f5d5dfcb65f5de355179ddc41370dd44ebefda025fd3d963f390d676da41d35f5289d2c7c583cdef810bcb41d630cad7f953c9d81675c98e47ffc88323f1c7fd48dcc7abb727c638f60b
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fba47a138b749d50ab40748ee9990e4098f8b65ae77cbd1827319db9a5d017f5146d957713e51fe3b3d084ce73ba45360358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa0fff0fff000000000ffffffffffffffff00000000fff0fff0fff0fff0d5d5d5d5c0c0c0c0ff000000ff000000eaefeaef00000000c0cfc0cfc0cfc0cf
  | 0, 1 => 0xaaaaaaaa000000005555555555555555aaa0aaa0aaa0aaa0ffff0000ffff0000ff00ff00ff00ff00eaefeaefeaefeaefaaaaaaaaaaaaaaaac0c0c0c0c0c0c0c0
  | 0, 2 => 0xaaaaaaaaafafafafccccccccccccccccf0f0f0f00f0f0f0fcccccccccfcfcfcff0f0f0f0f0f0f0f000ff00ff00ff00ff0f0f0f0f0f0f0f0faaafaaafaaafaaaf
  | 0, 3 => 0x33333333333333333030303030303030ccc0ccc0ccc0ccc05550555055505550f0f0f0f000000000000000000f0f0f0fcccfcccfcccfcccfffff000fffff000f
  | 0, 4 => 0xcfcfcfcfcfcfcfcf3332333233323332aaaaaaaaffffffffaaaaaaaa00ff00ff3333333333303330fffffffff0f0f0f0ccccccccc0c0c0c0ffff0055ffff0055
  | 0, 5 => 0xaaaaaaaafffafffaaaaaaaaaa0a0a0a0ffff0000ffff0055aaaaaaaaaaffaaff5555555555505550555555555050505055555555444444440f0f0f0f0f000f00
  | 0, 6 => 0xcfcfcfcfcccccccc000f000f000f000fffff0005ffff000533303330333033300f0a0f0a0f0a0f0aaaaaaaaabbbbbbbbfffffffffff0fff05555555500000000
  | 0, 7 => 0xaaafaaaf000f000faaabaaabaaabaaabffff000fffff00ffc0c0c0c0cfcfcfcfaaaaaaaa88888888cfcecfcecfcecfceaaaaaaaafafafafa3333333330303030
  | 0, 8 => 0xaaaaaaaaaaafaaafcfcfcfcfcfcccfcccccdcccdcccdcccdffff0003ffff0003ffff0000ffff0033ffff0000ffff00ff5555555555005500aaaaaaaaabababab
  | 0, 9 => 0xaaaaaaaa0f0f0f0f5554555455545554fff0fff000000000aaaaaaaaaaa0aaa0cdcdcdcdcdcdcdcd55555555545454543030303033333333c8c8c8c8c8c8c8c8
  | 0, 10 => 0xaaafaaafaaffaaff555555550505050555555555554455443232323232323232aaaaaaaaaabbaabbcccccccccccfcccfcccccccccdcdcdcdffff0011ffff0011
  | 0, 11 => 0xffffffffff00ff00ffffffffaaaaaaaaccccccccccffccfffffffffffafafafafcfcfcfcfcfcfcfc3333333332323232aaaaaaaaaa00aa00ffff0000ffff000f
  | 0, 12 => 0xfffafffafffafffaccc8ccc8ccc8ccc8ffffffffffaaffaaffffffffffeeffeefafafafafafafafaaaa8aaa8aaa8aaa8ffaaffaaffaaffaa0055005500550055
  | 0, 13 => 0x333333331111111111111111fffcfffcfffcfffcffccffccffccffccffffffffffccffcc0000000000ff00fff0f0f0f0f000f000fffffffffffcfffc
  | 0, 14 => 0xf000f0003000300030003fffffffffffafffaff00ff00fff0fff0fffffffffcfcfcfc0f0f0f0f00000000000f000f00ff00ff0000000005050505
  | 0, 15 => 0xf0f0f0f0000000000303030300000000fff0fff0ccccccccc8c8c8c8aaaaaaaaaa88aa88ffffffffcccccccc0000000000330033f0a0f0a0f0a0f0a0
  | 1, 0 => 0xfffefffefffefffe0000000000550055ffeeffeeffeeffeef0f0f0f0f0fff0ffff00ff00ff0fff0f0505050505050505fefefefefefefefeeeeeeeeeeeeeeeee
  | 1, 1 => 0x11001100110011ff0fff0fff00ff00fffffffffefefefe0005000500050005ffffffff000f000fccccccccccc0ccc0aaaaaaaaa8a8a8a8ffffffffeeeeeeee
  | 1, 2 => 0xfff0fff0ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x502001040502000f40502000e40502080740502000d40c0b0100405020a004020009064020807064050402034
  | 5, 0, 0 => 0x5180b000950c0b15161750c0b00090650c1516091250c0b15140950c0b0807065050c040b035050c1303125050c0b00105050c0b000f5050c0b03115050c0b000e5050c0b08075050c0b000d5050c0b0a005
  | 6, 0, 0 => 0x50c131629126050c0b27092860c0b131610066050c0b13161760c0b272511066050c0b13092660c0b082511066050c0b1316246050c0b1309236220c0b1b14096050c0b132117605200b13091f6050c130f1e126050c0b131d1c60c1b1609121a6050c0b13190d6
  | 6, 0, 1 => 0x50c0b13190e60c0b1b16171a6050c0b27301160c2709111206631050c0b080d6050c0b08301160c08091112066050c0b13162f605180b13160f6050c162e111260c0b160d11066052d0b1316096050c0b13081c6050c0b162c116050c0b13162b6050c13162a126
  | 6, 0, 2 => 0x50c0b130f386050c0b131c1f60c13082512066050c37091112605180b131d09605180b1316106050c0b080f3660c0b251f110660c0b13270f06605350b1316096050c0b1409116050c0b130f346050c0b270933605200b1609116050c0b1327256050c0b1632116
  | 6, 0, 3 => 0x50c0b0810366050c0b00093660c0b131409066050c131632126050c0b1308176200b13160906605180b1308096050c130830126053d0b1316096050c0b301f1160c091f1112066050c13270f126050c0b133c096050c163b11126050c0b3a091160c13163912066
  | 6, 0, 4 => 0x50c0b13171f6050c0b131640605180b13091f6050c13301f126050c0b13163f600050c0b00095050c040b08306050c0b13190f60c13251f12066050c0b161c116050c0b1316076050c0b13163e6050c1314091260c040b0825066050c0b1319096000c0b1516095
  | 6, 0, 5 => 0x5440b1316096050c0b13142e605430b13160960c1625111206605420b13160e6050c0b1319106050c270e111260c0b13161c066050c080e11126050c0b1308416050c0b1314176050c040b081060c0b270e11066050c040b00096220c0b1b161760c0b080e11066
  | 6, 0, 6 => 0x50c0b13411f6050c0b13301e60c13091e120660c13080e120660c134809120660c040b080d066050c0b13164760c0b1516091a6050c0b13212a60c0b0e1f11066050c0b16171160c0b13251e066050c0b13460960c13210912066050c0b1345096050c163011126
  | 6, 0, 7 => 0xc0b270f110660c0b1316170660c0b080f11066050c134b09126050c0b13140e6180b131609066050c0b13164e6050c0b1316106310c4d0b08096050c0b2725116050c040b084c60c0b134b09066050c0b0825116050c0b13164a6050c0e1f11126050c0b0949116
  | 6, 0, 8 => 0x50c0b13162c6050c0b251f1160c0b0809360660c0b132725066050c13212e1260c0b13093406605500b1316096050c0b13164f605420b13160f6050c0b16411160c130e1f12066050c270f11126050c131617126050c080f111260c0b13162f0660c040b080e066
  | 6, 0, 9 => 0x50c0f1f11126050c040b081c60c13080f12066050c0b13082a6050c1309381260c0b0f1f11066050c0b13273060c13270912066050c0b131d106050c1316391260c0b1409110660c0b130938066050c130825126050c0b1316536050c0b1352096050c0b1351096
  | 6, 0, 10 => 0xc0b1b14091a6050c130954126050c0b13140f605180b13160d605420b1308096050c13210e126050c040b0825605180b0809366220c0b1516096050c133709126050c0b13165560c0b130954066050c0b1314096050c0b13081060c160e1112066050c0b1300096
  | 6, 0, 11 => 0x50c0b080d366050c13082e126050c0b13101f6050c0b132e386050c0b13082c6050c0b130d3460c130f1f12066050c0b132a1f605420b13162c60c0b1316560660c0b131607066050c130e1e1260c040b080f0660c0b1319090660c0b130e1e066050c13251f126
  | 6, 0, 12 => 0x50c0b130e3460c160f1112066050c0b162a116050c0b162911605420b131659600050c0b1303505200b130809605180b131909605580b1316096050c16251112605420b13091f6050c0b13161c6050c0b13165760518040b0809605180b13160e6050c0b4609116
  | 6, 0, 13 => 0x50c0b13095a605420b16091160c0b161711066050c13270e1260c0b130f1e066050c0b130e386050c13210f126050c132e1f126050c0b080e3660c0b13270e066050c0b132c1f6050c0b13251e6050c040b082e6
  | 7, 0, 0 => 0x50c0b1609111a75f050c0b130f1f75e050c040b08097050c0b5b13163070005180b13160960c5b1316091206722050c0b130e1f700050c131630126050c0b135d160970c040b13160f06700050c0b134b096050c1308091206722050c0b162e1175c050c0b13210970c0b5b13162506722050c0b13162a7
  | 7, 0, 1 => 0x64050c0b13160970c0b6313480906700050c0b13212e6050c0b13160d36700050c040b080e6050c040b1316627000c0b130e1f0665e050c13091f12700050c0b270f116000c0b131d0906600050c0b13161765c050c0b13480970c610b13091f06700050c0b080f11600050c0b13591f6050c0b13091f607
  | 7, 0, 2 => 0x50c0b0809366050c13091f120670c0b13691609067000c0b132709066050c6313480912722050c0b13080f768050c0b13160970c040b131d0906700050c0b1308256050c040b080906700050c0b1309346050c670b1366097310c0b13160906765050c0b160911700050c130e1f1260518040b1316097
  | 7, 0, 3 => 0x50c0b0f1f1160c610b16091106700050c0b1659116050c040b13162e7050c6c0b160e117050c040b13093476b050c0b1316597050c0b1609116075f050c0b160f11700050c132709126000c0b13080f06600050c0b130938622050c0b160e1170c0b131609061a722050c13162e127050c0b13160f6a7
  | 7, 0, 4 => 0x50c0b131909367050c0b13160970700050c0b13210e600050c160e11126050c0b1609116f7050c1316096e12700050c0b1316416050c67040b0809700050c13080f126050c040b0809367050c0b13160e367000c0b160e11066050c131609121a70c6d0b1316090675e050c1609111270c040b130809067
  | 7, 0, 5 => 0xc0b13160960067050c610b13091e775050c0b13160970c740b131609067050c160911120676b050c0b160911722050c0b130f1f7730c0b13160906700050c0b13251f65e050c0b13091e75f050c0b13085975c050c0b130809700050c0b1309546050c1609117212722050c0b1314097050c0b131609717
  | 7, 0, 6 => 0x31050c0b13162e722050c13160e127050c040b13163b7050c0b1316171a700050c0b1319096050c0b13160928700220c1b16091260c0b13162511067000c0b130f1f06600050c0b131d0d6050c6d0b13166270c0b6313080906773050c1316091270c6c0b13160e06705420b1316096a700050c0b130e1e6
  | 7, 0, 7 => 0x5f050c0b0809117050c0b1316301170c131609111206700050c130f1f1266b050c0b13167b700050c0b13082e67a0c0b160911067050c63130809127050c0b13091e067050c0b1316097970c0b137816090670c040b13091f067050c0b1308096a7050c0b131609777050c0b13160976700050c040b080f6
  | 7, 0, 8 => 0x50c0b16251165c050c0b13091f76b0c0b131609067050c131609126f7050c0b13162c6a7050c040b13190977a050c16091112700050c0b13080d6050c0b1316097d7050c0b13162e1a75c050c0b137c097050c040b131d0d70c0b5b13160e0675f050c0b270911731050c0b13160d7000c13160e12066
  | 7, 0, 9 => 0x50c0b131610097050c040b6308097050c0b13160f367220c0b132109067050c6d0b13160d7000c0b160f11066050c040b13080d70c0b6313091f06700050c0b131d0e631050c0b6916097050c6c0b160f117050c670b1348097050c4d0b1609117050c5b13160e12722050c0b160f1175f050c0b13591f7
  | 7, 0, 10 => 0x50c610b13270975f050c0b091f11700050c0b13210f631050c040b0809722050c132109127050c0b1316097e700050c160f1112673050c0b13162e731050c0b13160e700050c0b132e1f6050c6313091f1275f0c0b1308090675e050c0b1327097050c0b13091f6a70c040b160911067050c0b131416097
  | 7, 0, 11 => 0x50c0b13161036700050c131625126050c0b1327090670c6c0b13160f06700050c0b130f1e60c13160912067f7050c0b13160e1a75f050c0b16591175c050c0b1609117000c0b1b16091a600050c0b130d1f600050c0b13270e6050c0b1316596a7050c6c0b13162577a0c13160912067050c040b131d0e7
  | 7, 0, 12 => 0x5f0c0b13091f067000c13160f12066050c0b1609116a700050c0b13162a600050c0b1316296050c0b13162c0970c040b131625067050c040b130d1f70c0b63160911067050c6d0b13160e75f050c0b1316417050c0b5b1316257050c040b13080e7050c670b131d09722050c13160f127050c0b131d09367
  | 7, 0, 13 => 0x50c5b13160f12700050c0b160d11631050c0b132109773050c0b13160e722050c0b1316177050c670b130809700050c0b1316106000c0b270911066050c0b1308093670c0b63138016067050c040b1316307000c0b0809110660c0b5b13160f06700050c0b162e11673050c0b13163b7050c63160911127
  | 7, 0, 14 => 0xc0b13160982067220c0b130809067050c040b130e1f7050c0b1321091a7050c040b13161070c0b811316090677a050c0b163b1175c050c1316091270c0b13160e1106700050c0b131d0f60005420b131609600050c270911126050c6313801612722050c0b13212e700050c0809111260c0b160911061a7
  | 7, 0, 15 => 0xc0b131639066050c040b131d0f722050c1308091276b050c0b13163b722050c0b1309387000c0b130825066050c0b1316091a7050c811316091270c631316091206700050c0b370911631050c0b13160f7050c13160e11127050c6c0b13162e7050c040b160d1177a050c0b160e117050c830b1316097
  | 7, 1, 0 => 0x50c091f11126050c0b84131609700050c0b1308306000c13080912066050c0b13160f1a70c0b80160911067050c670b13091f700050c13162e126050c0b13091f3676b050c0b13160e7000c0b091f1106600050c0b13162c600050c0b13270f600050c0b163b116050c131609821275f0c0b160911067
  | 7, 1, 1 => 0x22050c040b08097050c850b16091175f050c0b13091e77a050c13163b1275f050c0b13080e7220c0b13091f0670005200b1316096050c040b160e11731050c0b131d0970c040b13160d06700050c0b131632622050c0b13210e7050c6d0b13160f7050c80160911127050c040b13080f7050c0b160911287
  | 7, 1, 2 => 0x50c870b1316097050c044d0b08097050c670b160911700050c13163b12631050c0b1308097050c0b131609867050c0b160911337000c040b0809066310c4d0b1316097050c040b13164c773050c0b13160f7050c0b13162511722050c13091f127000c0b13251f0667a050c13160e12700050c0b1314096
  | 7, 1, 3 => 0x31050c0b138a097050c13160f111275e050c0b27091177a050c0b160f1170c040b13160e067050c0b1308091a75e050c0b0809117050c040b130f1f7050c1316097212773050c0b13168970c138016091206788050c0b16091170c0b13160f1106722050c0b13082e700050c0b13301f6000c13091f12066
  | 7, 1, 4 => 0xc670b1316090670c0b131609360675f05420b131609765050c0b130809722050c160911127000c0b1625110666b050c0b13160f700050c0b270e1160c6c0b16091106700050c0b080e116050c610b27091170c0b131609067d75f050c0b130e1f7050c610b08091170c850b131609067220c0b160911067
  | 7, 1, 5 => 0x50c0b13161709722050c0b13210f78d050c0b131609722050c0b132e1f7000c0b1321090665f050c0b132709700050c0b1630116000c1609111206631220c0b1b16097050c0b27091106731050c0b13091f7050c0b1316098c7050c0b08091106700050c0b13161c68b050c0b131609731050c0b13164c7
  | 7, 1, 6 => 0x50c0b1319160975f050c0b13162c7220c0b1b16091a70c610b13080906700050c0b1308596050c040b13161c7050c0b13091f1a7050c0b130809607050c0b13160e6a75e050c0b091f1175f050c0b13080f788050c131609127050c8e0b1609117050c040b160f11731050c0b131659722050c0b13080e7
  | 7, 1, 7 => 0x50c13080e12605180b13160936700050c040b080d6050c0b1316098f7220c1316091206700050c0b0e1f116050c610b091f1175f050c0b160e1177a050c13160f1270c6c0b131625067000c0b13091e066000c0b13080e066050c131609127f7050c0b1314091a75e050c130809127000c0b134809066
  | 7, 1, 8 => 0x31050c0b1609117050c0b091f11067000c13162512066050c6c0b131630765050c0b13091f7050c040b131625700050c13091e126
  | 8, 0, 0 => 0x50c0b811316097000c0b6313160906700050c0b13160e1173122050c0b1316098050c6c0b631316098050c610b13160911822050c0b631316098005f050c0b1316597005c050c0b13160975e050c0b1316091180000050c0b270911600050c0b6313801675f050c0b1380160980000050c0b080911600050c0b5b13160f7005f050c0b13091f7
  | 8, 0, 1 => 0x7a050c610b1316098050c67610b1316098007a050c0b13163b70000050c13080912600050c0b801609117050c85610b13160980000050c0b091f116005f050c0b160911700000c0b1308090666b5f050c0b131609822050c0b1316091a800050c63131609127050c0b1316091106800050c0b1316096a700050c0b1316098270022050c0b1308097
  | 8, 0, 2 => 0x50c1380160912700050c0b13160f1170000050c13091f1265e050c040b13160985f050c0b5b13160980000050c040b08096000c0b1380160906700000c0b13091f066005f0c0b13160906722050c0b1380160987322050c0b13160980022050c0b13091f700050c040b13160d7007a050c0b13160e75f22050c0b13160985c050c0b631316098
  | 8, 0, 3 => 0x50c67040b1316098050c040b13160936822050c6c0b1316098007a050c0b13160f7005e050c0b13080975f050c0b1316096a80000050c1609111260088050c0b131609700050c670b131609700050c0b13160936700000c0b16091106600050c6c0b1609117050c040b13160906800050c850b13160970022050c0b160911700050c040b13160e7
  | 8, 0, 4 => 0x7a050c0b63131609800050c040b13160f7050c670b63131609865050c610b1316098000c0b5b1316090670000050c0b131630600000c1316091206600050c0b1308090670022050c13160912700000c0b131625066000c6c0b1316090670000050c0b13091e60000050c0b13080e600050c610b13080977a050c040b131609800220c0b131609067
  | 8, 0, 5 => 0x50c040b6313160980000050c0b132709600050c040b131d0970022050c0b13162e70031050c0b131609700050c0b13091f06700050c0b6313480970000050c0b130e1f600050c131b160912700050c900b131609700050c610b13091f7005f050c0b13160e75f050c0b1316091185c22050c0b131609800050c5b131609127005e050c0b13091f7
  | 8, 0, 6 => 0x5e050c6c0b131609800050c0b1609110670065050c0b131609700050c0b160911727737a050c0b13160980000050c0b160e11600050c6d0b131609700050c040b130809700050c0b1316096e75f7a050c0b131609800050c610b160911731050c040b13160980000050c0b13080f6050c850b13801609800050c0b1316091a7005e050c0b1609117
  | 8, 0, 7 => 0x50c040b13091f75e050c0b5b131609800000c0b13160e066005e050c131609127000c0b131609110670000050c0b130f1f6000c610b13160906700050c0b63130809700050c6c0b13160e700050c0b131609607005f050c0b13160f70022050c0b13160e70000220c0b1b1609622050c610b13160980073050c0b1316097050c6d040b1316098
  | 8, 0, 8 => 0x50c0b160f11600050c0b6313091f75f050c0b631316098227a050c0b1316098050c0b5b13160906800050c13160912067006b050c0b131609700050c0b5b13160e7050c610b5b13160980000050c13160e12600050c0b1316096f700050c13160911127050c040b138016098050c6c0b131609068007a050c0b16091176b7a050c0b1316098
  | 8, 0, 9 => 0xc040b13160906700050c0b631609117655f050c0b131609800000c0b13160f06600050c6c0b13160f722050c040b13160980022050c0b13160f70000050c0b1316256000c0b131609067f7007a050c1316091275f050c0b136916098005f050c0b130809700050c040b1609117007a0c0b131609067315f050c0b13160980022050c0b1321097
  | 8, 0, 10 => 0x50c13160f126050c044d0b1316098
  | 9, 0, 0 => 0x50c6c0b131609722050c0b131609700050c0b1609116050c0b13801609700050c0b13091f65f050c0b131609700050c0b1308096050c0b631316097050c040b131609700050c0b13160f67a050c0b1316097050c0b13160906700050c0b13160e6050c0b131609117050c610b13160975e050c0b1316097
  | 9, 0, 1 => 0x50c0b131b16097050c0b5b131609700050c131609126000c0b131609066
  | 10, 0, 0 => 0x50c0b1316096
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa029085f16fffdd5b0000001f14fff9d5bffffffe0eb00062a4f83ffc7f17ffffd5bfa7ffc604b000608400000000000000000e7f90be0eb00062a4e7f90be0eb00062a4
  | 0, 1 => 0xa5a90bc0a200042205a56f4234d18ca4c7a029085c12e735918ffc0007ffc0000000003ff00003fff8152e7f90bfcfbe737bbca5a90bdcb2e735b38e0390860030006000
  | 0, 2 => 0xa5a90bdcb2e7fdb7ae639ca60c307c63c0f83f0c600307fe152e639ca60c307fe3d2f83f0c7f17f807c09ffc00ffffc0007ead07c0f380e807f83f6a7e90bdcfae735bbc
  | 0, 3 => 0x19c6359f3cf839c3f1806041f14f801c09e039c8600307c61405816f4230518ca443f83f0c60030006000000000000007f8152e7f9cbe0eb07c63e4ffc003fffc00002a4
  | 0, 4 => 0xe7f9fbe0eb07fe3f61986359f34f839c3ba5a90bdfb6fffdf7ba5a90bdfb60005e2919c6359f3cf839c3ffffffffffff807eade639ca60c30006280ffc0047ffc0002485
  | 0, 5 => 0xa5a90bdfb6fffdf7ba5a90bdcb2e005a28ffc0007ffc0000401a5a90bdfb6e735f395a56f4234d18ca4c75a56f4234d18024855a56f4204900c20c407c0f380e807f83f6
  | 0, 6 => 0xe7f9fbe0eb07c63e407c00380e800002a4ffc0007ffc00000841806341f14f839c1b0580f380a007f8372a5a90bdfb6ff3df3bfffffffffffffffff5a56f420490002084
  | 0, 7 => 0xa7e90bc0ea00042a4a5e90bdcbae735b3cffc003fffc0001eade03908600307fe152a5a90bc0a20704320e7b9fbe0e307fe3f2a5a90bdfb6ff35f3919c6359f3cf801c2d
  | 0, 8 => 0xa5a90bdcb2e735b38e7f9fbe0eb07fe3f6e679ca60cb07c63c4ffc001fffc0000024ffc0007ffc0001c09ffc0007ffc0001c095a56f4204918ca0c6a5a90bdcb2e73db3a
  | 0, 9 => 0xa5a90bc0a207fc3725a16f4234518ca4c3f83ffc60030006000a5a90bdcb2e735b38e679fa60cb07ce3c65a56f4234d18c24c51806041f14f839c1be4390a60830706300
  | 0, 10 => 0xa7e90bdffee735fbd5a56f4204900ca0c65a56f4204918ca0c61986059f34f831c39a5a90bdfb6e735f39e639ca60c307c63c0e639ca60c307ce3c2ffc0047ffc0000405
  | 0, 11 => 0xffffffe0ebfffe3f6fffffffcfbe737bbce639ca7fd707c7fc9ffffffffffff37fbdfe3fce7fd7ffc7fc919c6359f3cf831c3da5a90bc0a2e734330ffc0007ffc0000000
  | 0, 12 => 0xfdbfffffb7fffff7be439ca608307c6340fffffffcfbffffbfefffffffcfbffffbfefdbf0fffb7ff37f39a4290a5c92e735b18a5bffbdcb3fffdb7a5a4004234c0002485
  | 0, 13 => 0x1f14f839c1b184634030c1808407fe3ffe7fd7fffffdbe63ffa60c3fffe3d2ffffffe0ebfffe3f60000001f140001c09f83f0c6003f806000fffffffffffffffff
  | 0, 14 => 0x1c00180280000024fffffffffffffffff003ff01f17fff9d5bffffffffffffc7fed07c0f380e800002a407c0039ffc0001ead000000000000c8042
  | 0, 15 => 0x1f14f801c09000000000000380120000001f14fff9d5be639ca60c30706380a5a90bc0a2e734330ffffffe0eb07c63e40000001f140001c09a03f085c13f805808
  | 1, 0 => 0xffbffffff7ffffffb00000003040000401e7bffbfcf3ffffbfaf83f0c7f17f807c09003ff00003fff81520240f0004800c80c6ffbfcffff7fff7ff9e7b9cbfcf3e7f7bf8
  | 1, 1 => 0x184004030c000040507fff380ebfff83f6fffffffffffff7ffd02400000480000084ffffffe0eb00062a4e639ca60c307c63c0a5a90bdcb2e705b28fffffffcfbe7f7bfc
  | 1, 2 => 0xf83ffc6003fffe152
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xadab5fff03ffffc000000006fff7bdefffffffff90008421000ffffffff03ffffc00d274a065032946c00d774a00a005298000edbb5f90008421000c0300065ff2946fff
  | 0, 1 => 0xadab5f900084210005254a0234d18ca4c7adab5fdc02e735800fff4a07ffc5298000d77ff30a03fff8000edbb5ffdffef77fffadab5fdcb2e735b38c0300065032946c00
  | 0, 2 => 0xadab5fdcfee7bdbffc631c265c32fc6fc0f8be0c90fc82993ffc631c265ff2fdeffff8be0cff03f947c0028800cf5fc0007fff0741f300fc06b83ffadab5fdcfee735bff
  | 0, 3 => 0x39ce3d9a3cd03903f388e0c9a00d001000c631c265032fc6c005254a0230118ca400f8be0c9000800100000000000fc02983ffc631c265ff2fc6ffffff4a07ffc52983ff
  | 0, 4 => 0xc771f365ff2ffefff39ce3d9a30d039038adab5ffffffffffffadab5ff5fc8427fff39ce3d9a00d039000ffffffff03fd67c00c631c265032d46c00fff4a07ffc529a4c7
  | 0, 5 => 0xadab5fffb3fffff38adab5fdc02e525800fff4a07ffc529a4c7adab5ffdfee737fff5254a0230118ca4005254a0230118424005254a0214108c24c00741f3000006b8000
  | 0, 6 => 0xc771f365c32fe6fc000000000fc00003fffff4a07ffc52980c739ce3d9a00d0390000741f300b006b8338adab5fdebef73db3fffffffff03ffffc005254a000000000000
  | 0, 7 => 0xadab5f90fc84213ffadab5fdcbee735b3ffff4a07ffc529efffc0300065ff2bdefffadab5fd482a725b00c771f365f32ffeff8adab5fffb3ff77f3839ce3d9a00d021000
  | 0, 8 => 0xadab5fdcfee735bffc771f365c32ffefc0c631c265cf2fc6fc7fff4a07ffc529803ffff4a07ffc529803ffff4a07ffc529efff5254a0020118c8000adab5fdcbee73db3f
  | 0, 9 => 0xadab5f90fc86b93ff5254a0234118ca4c0ffffff90008421000adab5fdc02e735800c671e265cf2fcefc75254a0234118c24c0388e0c9a3cd01903fc4314265832f46f00
  | 0, 10 => 0xadab5ffdfee737fff5254a0004c00880c75254a0234118ca4c0398e1d9a30d031038adab5fdcbee735b3fc631c265ff2fc6fffc631c265cf2fcefc7fff4a07ffc5298007
  | 0, 11 => 0xffffff9a03fff9000ffffffdcb2e735b38c631c265ff2fc6fffffffffffb3ff77f38febfceffc3ffc7fc039ce3d9a30d031038adab5f9802e731000fff4a07ffc52983ff
  | 0, 12 => 0xffffffffb3fffff38c631c265832fc6f00ffffffdeb3fffdb38fffffffff3ffffff8fdbf5fffb3ff77f38adab5fdc82e735b00ffffffdeb3fffdb38000000214c00024c7
  | 0, 13 => 0xa3c501803f104420020c1008007ffffffffc3fffffc0d77ff36fc3fffefc0ffffffffc3fffffc000000065fc0006ffff8be0c9a03f941000ffffffffc3fffffc0
  | 0, 14 => 0xfc00003ff000000003c000003fffffffffb3fffff38d77ff36f03fffec00ffffffffc3ffe7fc00741f30000042000000000065fc0006fff000000004c00880c7
  | 0, 15 => 0x6f037946c00000000003c001803f0000006f037bdec00c631c265832f46f00adab5fdc82e735b00fffffff5c3afe7fc0000000003c000003ff8be0cde03f945800
  | 1, 0 => 0xfffffffff3ffffff8000000214c00024c7fffffffff3ffffff8f8be0cfffff947fffd77ff30afffff83ff0240a0004c00880c7ffbfdffff3fff7ff8efbbdffdf3eff7ff8
  | 1, 1 => 0xc0000007d77ff30a03fff8000fffffffff3fff7ff8000000004c00000c7ffffff90fc84213ffc631c265032fc6c00adab5fdc82e725b00fffffffdf3eff7ff8
  | 1, 2 => 0xffffff9a03fff9000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 145 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 145 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 145 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 145 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 45
  | 6 => 959
  | 7 => 2597
  | 8 => 857
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdda2a1ac
  | 5, 0 => 0xfa2de113f82eac73f2cc8b9aecc4f919ebde2465dda2a1acdd9a68d9dcccfdeed7e8d972d3e41c31cf087e48ce21a994cb8cd465b759e665add05994a3294b0498e504da97bf3b57933409548d4b1a2c8c2550a9829209067e40fdc571d2c6866dc4a35d67e435e563aaa3ad5c6b4ff65998d7ba4f61a5ad467067f443e6416a430f4c353dbd11843252d0183112c3f22fecfa6f24d0fa5b218483a61a3c32851719415c1606bbd8125c4a9b0a23273a02e354b5
  | 6, 0 => 0xe4333600e1947950e117a380de1fa3a0de18fa80dade53f0d71ce4a0d5df0600cb14d390c2767ff0c05aa5d0b7126830b51ae170b4fbc860b48d5d50b157fc60a2be4940a247bf209fa4f0909d00a250983c542091c4a1f090a2d9508cd37a30889d267085d7afa083d6c950810300b07f93c2507d5af5007c45d5007a50eca0771b3ef0756736a0730d112071a4b8706a037c506922395065ead63064bea6c063f5ebf05fcea2e05ea51b905e6aeb005c53e5a05b84c7b053065d8052935ea04ff8ba304611fb3045a056d043b1bdf040fc20303e8417903df1df803323eb9031d6aee026c753a02391f2b0220f75e020c753601c3bc7d00cc3594002388fe
  | 6, 1 => 0x21a84b1b21a64098214225a9213a12ea21127c21210c808420cd626a209fa9bc20179d6d1ff2102c1fd528dc1fa798e71f908b291eb46e121e8136e51e135a8d1d65b5511d4bb1b41c4478291bb968751ad45e081aace10f1a97ec0a1a89af9c1a04d9fd19a4c68719339620190ef78d190b4a57189c25281857573c17b04d9f1793649d177c24c6174e6e951700b268169e1fdc1672a66415e57ece159a2ef614ec9d341444582c1413f95213c04fec134452dd1314630812749ea21263f20b12152908113c0cc51105b1e810d210f710a84997105a95ac103d906e1024efcd0fe623340fc8eb900f6eb65f0f34cc290efd143c0ed7c5800eaa82e00e662168
  | 6, 2 => 0x3390e8573347b365332f736f32dbf56032d3ce0d32a58e3532a284ca328be7d9323873493111f5c930e4c2bb3060d93b2f9a70552f7bb2992f5637ad2f5384162f16dd022e25ead72d4ce9c52d4b47412d1c918b2d0021542c73cdee2c257dbe2bedc5d12ad870cc2ad82ba32ad049792a0920c029cf3d74294c5062293e57242918199428e35db228e13e2728ce70c72899c5db2838a0e3281b22012801900928003a5427bd942f27940fbd26ed46ef26d53b2026c9510126974f9b268628a4263ce2f52616df2125fadf2a25b75a8425999f7325922a212539846624626584242acd00240afd1c23a42b1a23a342ba233c9c0122d1a54a21f40ce021abdbc7
  | 6, 3 => 0x42f0584242d9579741b6b23841835c2940f80d5840e313e440dd7ff440c8f13b408dc430407bd1163fdd5d253fd31dd83fbd4a613f2774f63efea07a3ec22c683ea34f7a3e86536b3e2dc00e3de4277e3dcc21b53db71d983d6089e83d55c31d3ce2c1c13c4505543c18552c3bcc4b8e3b5a00f43b1ea6523ad8f7273aa5a1183a89ecaf3a3c85f839ec9a3e39c7690239b32da439b05b5e397fd795394fcac63902f1c338d4e1af38cbbf8b388cacc0388a91db385813343832111937c87959379a7acf379525d7377453bb371cc4ad3700fc8a36e5ddeb36a2afd6363ecbec362447b535f6102c34fe1ea6348afa5b34702ab8345710dd34278ebd33a83f66
  | 6, 4 => 0x56303852562822d0561d44025609ad2055f2840455d45de355953fc955816a5a54b9ed8b547ca7b2546f7646545ba0d753f7bced53cffb5e53a4c05a53401c43525739325164ba3750ff8b94508cbf0e500f4ae9500712164ffc86634fe672644f963fca4f74be6e4f5fc9694ed3ece04e8ca6b34e6ca3e64e0141004d5361564d1ff2134d0d8a934d0c75174c86486b4c5aacc34c4a84764c450d694c1050574bb8d8924ba07d3a4a930f0f4a82058b4a0aadc049dd534b48facd0148893a7a48882d4b48766c3847ef48a44769f79e469717b545bf225c45185f43447d1095443571d94418a12f43cfd02243c5ecb5439cf8a64376da39434798fc42f27567
  | 6, 5 => 0x67bb5db467ae2a06677fee3067396e5166c26b0365d9d32865b61c7865414e78653934d765364c6a648d80af6483911a64624db4645bee56645a4439641082e76389ff8e636a5273632b195e62df42bf62adf758626fb7916264360b61f21cb161d2dd3a6144ead660c081b75f97610a5f3c4d2a5f00d60a5ef29a6e5e2133285e20c8965e0634835db297e45d9e2b635d964e265ca65cf65c89fc1b5c5ab6ce5c579db35b9d187f5b90e7055b6c3cb15b4e44675b31d4305aa21a165a6b1d825a47871e5967f9d15903102858bcfd2358b0387d58a380fb585e9219580f57e75803963e579982a9575601d55738c89657184d8756ab45065673b9265670287a
  | 6, 6 => 0x770889ef76cc590276c4582a764b398875f6937275ebc6dd75b4958d75822132756e872f75521316754f43ae74e917c3747a58c4746a05ee74391d8f74297a2b739549a7734e30ca7340387f7335d40d7319db9a731306c372721bef7228674771e7969571aa9f20717b7d27714c526c710ce2b370e86e8270aac88b7056d65b6fc691696f8372c46f6d7e776ec5ef976ea3e4ba6e92794f6e85e98a6e52937b6e47b4f46dc7a2c46d98c1b16d6a368c6d5d4dc16c7bac006c62582e6c446d096c3c311a6befbb8c6bc35fe46b5c6a0b6b2001206a4412eb6a2a250669fd26ac69904ec9696e7e78693808176912bcc26864e561683af68c67ecf33f67e83486
  | 6, 7 => 0x8a34f76c8a280c5c8a19a66b89f2669289a720b08989ed48897c50e58888c9e7882ed6b5881ae44f875d8dfa8755af51866974688663a04b85a0b0b6859b9e92859877e384c8f3d8849fcae6848a5fac841c51998417daf984075be383de6df083db047683018f1282f225d882ef3d6b82ddbc4b823172d8821b3eb58213353a81c973e881beea3e812061df80fd4c3280adef547ffabbf97ffa985c7f8d4b7f7f313e707e6523c57dc2aa607d5bca797d3f5a427c7ddd587c2cfebf7bdc7d3d7b84753d7ad078527a98c0657a86ffbb7a7f443d7a731be37a2fa29279eb1b29794d52607944edf47920771578e96e76788dca14785b0b17780f765b7720ead2
  | 6, 8 => 0x9a36ce599a25ea6f9990e4099950f833994b6e7999097d1e9821a78f97e18025978c0a0b96c4db05960cc83596053d6d95a8c4d695659eb1945f3e699436e1fb9415a48294042a8993a4b7de935a3c0492efdaff92e9108792e8a5f592d9609d92c559d792a93752926608c2923349c5916b90179137464690f9298090bef9059058c4649043d7498f346e288f32fae18f015a108e2dc9098de02e228d830c3a8d622b388d2a1b628d266f788d0e12bb8d07ff868ce767a28ccb739d8cbfe3198c95ff338c833b648c5cd5bb8c5455898c3caad38c0b847c8c00a5f58bd8e9ee8bc19e1f8b8849d18b766b3b8b1830158b02f4388ae521618ac1d5438a6cc83d
  | 6, 9 => 0xadf1d0d2ade9db15ade85474add05994adc820c1ac4cc4adac251fbdabde62b7abd0674eaad10d92aabe70d1aa4f2160aa17210da94d8750a93fd882a931e34da8fc3611a8f1578aa8d5dd0da87d74f6a87024eaa83f638da825b93ea7953ac3a6ea7df4a66f7140a51eb3baa4b48c3ba439b2cfa3fa029ca3548f93a31a70daa3024b0aa2d90f74a25aa373a1e82bd5a1c7b0aca1975ef1a13ec482a0fe082aa0e86190a0b166eda04e83d7a0464b049fee60d09fdfef009f9e76dc9f0bf04a9f03e6cf9eba257d9eb63d339ce2ab1f9c833b139c431dc19c19f5259c0b65d49b9526e99b7557739b3c76da9ade683f9aca9aa49aacbbe69a4f8df09a4e8e6c
  | 6, 10 => 0xbc0bdc4dbc09b4a8bbf07120bbc0d0cdbb5f3a0ebb53afffbb3151c7bb2cbb75bb170330bae3eb25bad646d8ba5a59a5b9d2e626b9653685b93fc994b92e4874b90d70dfb9076474b8f3881fb8eecbd5b8e42ef8b8dd1131b8975940b8838ba5b8276d74b8087ef1b7277feeb724fb4eb70e2ecdb701a3f1b6ef453fb6ecfa5db6831f19b66430b7b652eaa7b5da9890b5786dc5b4ccd336b4c052b5b4b6a6edb4997d27b46c53b1b431d2f6b426cd1ab3db99b6b3427c0cb32d0124b312af53b2cbacd1b223a7d8b20737a1b1ce9583b160e5e2b13c9edfb10769c6b0f4dc1eb0a8cc00b092519eafd73875afc1085faf8d476caf23fb5aaeacfcebae0f20a9
  | 6, 11 => 0xcdbbce3fcd997d95cd830333cc01f8cecbd7f2fccbab9b8fcb3d0c1acb294a92cad7f953cacd1acccab22979ca85d20cca6edb80ca58b31cca1c25c8c9df65b9c999470dc93612d1c8b7e85dc889fe93c7c441b1c6fcf5e4c6f8c983c6a173b7c689107ac66c8706c5ff23a5c5fd5e6bc55ff678c4ece7c1c4cac510c4a18d06c3d48295c3b8265ec3b2c77cc38116fec36a6dc3c3573493c2fa4382c2d474bfc24bb30ac1f6529cc1f2a3d0c11c32e8c0d361dbc095e8bfc0920075c0533b10c0454128bff74d00bfe00d74bfa11cd6bf80a1adbf287fe2beba43f1beb6f92bbe881086be4ef830be277b37bd13e5bcbcba2b81bcaf1c49bc7596d4bc2a51ae
  | 6, 12 => 0xdc715342dc5e0b69dc5d1822dc07e931dbf67c0cdbe06c38dbb25b53db374e9fdb2964a9db010e31da92fbddda814efcda731c82d9a8e503d970276dd8ff1e36d8cca263d8a9f0ebd88f37d9d82736ded7d02f1dd76be48dd6960232d61efa09d60e2d8fd606a1e1d5a1ecdad5997ee6d597cdfad583f1a5d57cdbabd5166136d5121307d50e2863d5082cc6d4f93086d4cab509d4a83640d3dc439fd39e9853d3315ec6d316ce88d30442a9d2e32d08d2990a96d2926c5cd26f97eed2526e28d1ee4dc7d1a0ca1ad19ccba1d1948ab7d1734113d16ca2d9d169122dd120b6f9d0fb6d0dd0cd4796d0c783edd08e297ccf994254cf685ff9cf470ed7cebf4718
  | 6, 13 => 0xed2150faed00c7deecef4ad3ececb54eec9ce3f4ec6c2e4bec4a9ec2ec05cc66ebf7e90aebe45074ebc98150eb513c94eb4fb09eeb4819ddeb0d135cead44482ea404b24ea29e71be9b8c2eee9ae7affe9615a86e925c388e8f5fd1be8d6416fe892f96be778ed95e76d4508e7351acde6f22e15e6a68852e69d8a9ce6532412e64b4a50e57ab028e4471a2ee40acb7ce3e97b18e3d70c28e3834c8ee3134493e2e87040e2b9ae31e2aeeddfe28a0283e2822a2ce1dc1095e1aac905e126e894e0d2bcdbe0b33483e02abb72dfe0872ddf5b3767de47c5bcddcda3d4ddc41370ddacc143dd8c5503dd82b20add4d4ba9dd25f77fdd01454fdcc34cc3dc91ce6b
  | 6, 14 => 0xff9fd6b2ff36b8dfff01bac1ff01193efe9cb331fe6fd2b7fe6d91adfdf9659afde3ac73fd142868fd10b396fc42960afb7aa51ffb301086fb0be4a2fae3466cfa8ef652fa8e5a4efa1cbe89f9bd7ce9f9127ccbf89f5afdf89c5ff4f876299af86f02c3f79c521ef763ce17f750f16cf69a08d6f5e027dff57fe96ef572ab53f55b7207f524d58ef43dd7a7f40950faf386b3c7f314027af308600ef2ef5896f2a1a4abf1fc2520f1b23b8ef187eb4af17bdb28f1750596f144233bf1389fc6f0c204dbf0bd33aaf027176defdee08fef7540d7ef604983ef4c7be8ef431fbdee8074eeee6e76feee471a7dee269161edec1ea2ed7a723ded652011
  | 7, 0 => 0x65e50b6063f5ebf063e36ac0636c8840632a5a50620bd3c05f6b71805b8ad5a05b2eac505ab6a77057f582705616cd80544cdf60537870a0532d2370524aa2c050cdc2204fa6d9d047e8d150474d6a1046f3483043ba35504347a68042d2f9d0405c08203e8aec703dc30aa03d7bf6b03bf2a5503afd081038cb57303595f64033e9a120335143e0331cac602d338cd02c85ac302b40fe20285099302724fb1026977360229321f020343d901ac8f3d016d7b82015f40100135cd9e012d94cb01271ba70122554d0119280e01189fc600ed33c200dfc85300cb0f8c009978f500932cf60092f7b7008e8ae40062e9ce00467d54001528ba0014f1e10010041b
  | 7, 1 => 0xc0fe2340bd010d60bb355150b56d81a0b236e970b14a0c50b0d46330ae8e6460ae4e73e0ad79ab60ad0b8df0accf95f0ab794760aa50bd80a9cd3050a9570fa0a6e571a0a5db90d0a4a18090a3a77c00a1c88f40a0712a80a01adfb09f656ba09b8d4f8097f425509646595095b5a84095537f9094a91aa0931d26308f88e9108eb11d108c04d1d08a3f8f4089bc0210896b18a0895d519088b9c370883b66b087d4564083591010821344b07f760fd07cfa02807cb813407a1618d07983db6077e2f7107656877075c9207074e33b207493bb1074686bf07268fb9071ebcc60700674a06d1977a06d133fa06b474760694c2350674bcee0672c3e80662aadd
  | 7, 2 => 0x132f6d1512e4a74a12a107e01288b04612769e981229b7271227f09d1218d9d311cd590511c9fc5911a8ad8e11848b151182c6e91158bc8d112034611112a51110da826310ae9f6f109959ad10873aff1082e40b107e292e1065a98b104dd56b103915950fe3bfab0fdcc7e50fd8b3870fd7443b0fd1d4910fb5a8b10fb172a50f9f8c4e0f7d0cdf0f7c4e400f66eb650f5e8c8c0f4449ac0f2c97630f232de10f203bde0f1b993d0f1619890ed4fd100e6f1de20e5684bd0e41de8b0e26c0ce0e233f920de3923e0ddb596b0dd6cf3b0dd55dce0daeef0b0d6a41550d55eedc0d4b6ee40d2f75e70cfdf2310ce919930c8fcf4b0c76b2fc0c6465da0c302559
  | 7, 3 => 0x196c97d41954cdfe1923b8f5190eaf2f18f4e10a1877b4071867aefa18570ad71804e84417f79b2817cdf58417919cb61772a8cc176b84f0176a6ff91769b9701747ce4017403b341731ac8417155ba2170706f51702826616fac19316c4ecbb16bb34f8169ad4dc1674e95d1656f99b1653145c1635ced6161b607615f3584815e53d3915e3d4b915c0182415bf0bfb159e41e515907a5115653d68155737d0154ef378152b3c7115162e4715154c3c150dae3314d4e5be14d1b9a3149a4ea1147ae1781410a82113f695b113e8955f13d3a4da13ce3c3e13ac2e7a139e8f96138bc72e1383ce7913602742135a76ff1357233a1345c7c5133bd6551332ca01
  | 7, 4 => 0x1ed2190f1ec8714f1eb1f0a11e9a33da1e5ec1801e56cbc31e4d154f1e4ca2d21e4be8b81e495c2b1e417c7f1e41518e1e1b2e8b1e194cc31e056e4b1dda8a961dd645d51dcde2e21dad80ec1da91cae1d64beba1d2962ec1d1a31a91d0839f91cb356241ca711891c9a20611c9476741c92106b1c6ef0421c66ca521c6686f61c5f3cfa1c54452b1c02e4e51c02562b1bf4b44a1bb8628c1bb5a1481bb5557a1ba9074c1b9b06e31b8f4bc21b7456de1b5aa7ce1b57338b1b4100cf1b249c4c1b1a2c101af0de741ac404311aba23451a985c9c1a939d131a81704b1a758b3e1a28899f1a0a201f19ed676819bfab7f19b45c2419880fa9198257a319729319
  | 7, 5 => 0x259aed97259918d02594aa89258c71b625613c152515830824fc8f4624e01f0f24d5ba0324c4815c24bc32c924b658dd24b1817c24aa4e39246ee106246a0b8a2469ff1a243e6245241b5f792417414e23efb985239f55cf237eccb22371f15e2363757d23450ca423439c88230d7c2c22d434f122a39c5a224a0743222383cc2217f0e5220099e721da66e82185dc37217e72e321701c68214bd52e213b82992125b1672112506520d9601d20c2d72820b6d82820814bc42076b11e2071a7cb206d00e320634ec1205b48d6202df90d202b40b21ffbcd6c1ff874121fcef5c61fb1c3cc1faa0aa01fa9b9161fa465041f90ec081f8f1f101eff32671ed603e9
  | 7, 6 => 0x2da3a6b82d930dd02d776fb92d1a98902d189d522cd559252cd48a3e2c9c92ba2c60eef42c4e51f92c4e3a172c3a75a42c39acb42c13df762c002f4b2bd875472bbc899e2b3290202aff1c0f2ab2c1112ab2abc42a97319a2a7f6c962a71ab6e2a71985b2a5f79ad2a5af2ea2a551c522a4ec7da2a46a0712a3de8392a386c5d2a3632c42a335b0a298caa25297400f82967649129548cee293af780292d555f2920d6ee29200fa128e4af2928c3a7c328708577282ec36b27f8177827c003a927bee5a627af0de927872db9275c35ed272f56492726dd4727146c7f26b60929265099e326144d36260c68922608f2df2605e89225fd7cc625ccaadc25c47209
  | 7, 7 => 0x340c055d33f8b6f933e6e1d133e033d933b8069c33b3dc6c338c9ad2333fecef3326806b33102a5c32d4864e32c69f3432c2068732b7f3aa32b645a53294060a328dd6bf328aacd0326fd10232681bf432416ccd322f4985321ae96431eb022d31dd9cab31d0742331bf2f7f31bdaf9d316e3c87311656bb30dac11430da716d309c69a1309bf2d23074800e306caa7b3059f8e13050d8d7303ddc3130343069303247ff302f8f99302c87ea302a0ae330228a36301e22742ff39f242ff0c8502fd90f922fa456962f958d702f3d7c162f244e602f03ee1d2ee11b4d2ebbe8de2e7b65df2e5969022e46958b2e2cb24b2e28a2bd2e1f778a2e1d68462dba570b
  | 7, 8 => 0x3a8e31643a8927f03a6372fa3a57ddc13a5731083a51c9213a1fbb5339bb472c3992118738f9f1d038f267cf38c12eb93899b8e1387cf5323862c8db38213cc3380acf4537dc1a3637c82cde37b032a83785bf9a37808de0376a4f69374ce6f2374100aa36f10f7e36d1397b36bba0ba36817d763653d05436271d6f3622fc1e3620a03035db239335ccf2f835907712358f846f3558608f354c0f9d35389f973535b72a3532e67c352d7e57352c24d9352ac72d350e8d433509393734ea9d8534dd061934dc77bc34c730bd34bea71934aeaf24348ee9a3346473883461b874345c3685345a9aad3459aef934599922345261da3451beab341c5d50340feda7
  | 7, 9 => 0x417ae7e74173da3e41588a4440fd5c8940eb068640e06b1a40d2562640ba3bb340811af040669812405d22dc3ff1e5783feb4bf63f9fabee3f9800b33f74bb453f6ce9373f64b0643f5f549d3f36e8fe3f02551f3efea07a3ece13463eb782c13eadf8b13e5bf6c23e51fe3b3e471fb43e2a98cc3e294fff3e2424c43e209aba3e1439d73e0301fa3def7ffc3dccbcab3dc8296e3d5db2783d4d45463d1bf2473d084ce73cfa499c3ca233863c7eb0e93c7bdb083c6977bf3c5fea2a3c59c13f3c1fe1e43c12554d3c0e641e3c05e1c63bd23dc43bc2caa43bc01a9d3bbb8b303ba453603b6671ed3b3c9a4d3b1fa0fa3af694ca3ae89a9b3abe94773a987e5d
  | 7, 10 => 0x489636af4883943d486c249c486b9cc5483be767482f81774807b8db4804f0f947ef23c547d9b37e47ac84a9478a6e5d47501831474a10fc4730886946edb98d46d9577146b17d4546b099304697f60b4691d9b8464aa4484646e00c462698db461b6d7345f3049045d63c98459ded534566e4914561370c4515b2ca451526ee44e3171544b0b53e447e12ba447c76ba4479c384445d2992442669eb4420251d441edf1f43fd432643fb9b2c43db200343ced47943a70ae5435248cf433fa33f42f9159c42e2b60f42a809fe42a6c56a429d3b2d429bb6704266f78e423f8f0e422c5de94222f01b42134c434206349d41fde7a841f7534641eec1fc41ca9199
  | 7, 11 => 0x4e2e2ce84e0ff5d84e07bd054defa2b84ded216a4dbcbe694da171e74d7b070d4d4aaa764d46f6c24d2e31ca4d0cf6654cfc26b24cea2c554ce69ba94ce12a5a4cacc4fc4ca9aba14c7ffb4e4c7de44c4c74d9df4c4ad1124c36b62c4c3196cf4c1021324c0bb2f84c037a254bfbeabe4be98c974be15cf54bdbb4744bd65d2f4b9b9c234b9779ef4b6dfedf4b5be0314b3060ba4b2fa7b24b27e6334b2460544b0721694aee95694ae809a44ae5e9754adda6ee4aaa954e4a8e4a264a87f5834a86e95a4a5fa1184a4cd7ba4a16d0d74a04c69849a95dc0499f41ff499166484984849b4969bbff49622c0049486086492a2f2d48df894f48ba216048af750d
  | 7, 12 => 0x53269edf530dd6955302965c52f219fd52e515da52e12a2252996d67525ccee8523ede3e5233920d522c9c19521aaf2252138bae520b52db52084b2c51db4f1a51d54e5151cea8ce519e4745516eeee8513f899f512ea7b1511c228a511914bb50fcb6f250f73d0950f4e59f50d3428850d265e450bda5f450b530d1507d7ea75070e4ab5067d0f35062e442505729215047ce895032f2b95008de2e5008758d4ffb3acc4fcde3704fbcef414fbc89ff4fb750c94fa90af74f968dac4f961a4d4f94cfd04f87c10a4f7e88544f5b7a724f47ef4c4ee29ddf4ee201a54eba5d994eb544c74eb4b66a4e96e5c74e8393474e5aaf8b4e5a8cf94e3c11704e347533
  | 7, 13 => 0x5943b165592a4abf58cc242658c2ef5958bd7e3858b5a95e58acce9758a651f45874c9ef58710587586b8e7658612ef1581980fa580aba22578e7901578a7e97573423d157106ce8570a8d83570229de56f6b12e56f51c3656c7e14656b83afe56abf8c1569c48aa569a6a5b56884bea565a3d7756590b9556468bb95637f9c7562fd87f562f4d0055f8209255eaa36555da2dc455ca8454559b09525593c9de556da6c7555672e155440dc2553eb09b5539a68b553165315522f610551157dc55073dee550243ad54c051715496d32554920a80548e179a5478803b542a9fec541aaf27540cc15553f8e5f453ddd8b0539e2506535d66b753561912533d603a
  | 7, 14 => 0x5fae7b465faa2c4f5fa624535f83829a5f71edf25f4dc09b5f4ae1ab5f3975ba5f13a1b05ee68d7b5ecff8945ebdbb665e917e035e88f3ec5e3ee8a25e1f89135e06b56e5e0044cb5dcbb89c5dc3ef615d97f1e35d1815015d068fe35d017f515cef5b235cd1412f5cbaf4bd5c9e25de5c8704475c8048ac5c7c04cf5c5046575c4850ef5c46a7775bf026f65beebaa65be250c35bde734b5bdc49de5b791fcb5b60eb4b5b564c545b4c7f215b3254e55b212d615b1b4a615b1760205adc2a955ad8c0e35aca5d735ab8a9c85aa9e5885a9cf1fb5a8653cb5a7fecf35a6c32fd5a2919745a208d3a5a1effc559d8d2e559cb464e59c54f3859a1e079599a9372
  | 7, 15 => 0x6722ad00670425a966e46e6666bb724e66ae5133668b0c22668a1d12668217dd667cc29c667312616658320f6653a3d9664606fd6640f86d6625159d65e3f1a665dd7ad365dbb8d3657dcd856567bca7655c4e5a6558c71d64f86a7064ef0a7e64be795164be282364a6aa8e64a0ecf163d45e7463b7e59c639d7a81634d1597632afeaa631a3e7162e545a562ddcc1362d8cb5d62bc2e5c62b2a449629faa9d628c736e62415fa3623567bb6205d88361d9161e61c3c40361b3a2bc61b1a3f56184e8be6139d0eb60ead05b60cfe67b60ce7e4960b6159e609ba7106088d7de6061a65e605ea918601407685ffed7895fe54eea5fdec53c5fc6f96e5fb0237e
  | 7, 16 => 0x6c195fe56c0677066bee9c076bcc8d236ba0ff156b9ca6a46b7d8ba16b7aa4ea6b5844706b3af8516b3017626affe7c36addd2ff6ad9b6196ad97ffd6aca05646ac5e7666a9d725a6a7bb2e16a3a5f1d6a38ec4f6a13ecfc6a05ecf069d06f0569c7945069c4a3f969c1909169be6e3d69bc6b2669a5674d69904ec9698f8f776983a78f69768c8369658b746956c7026954d60169548d24693e0e7b692a505a6914439c68e0d73468e057d568badc8d689eda7668832f49684fbf59684bfce06821124f681a141867d807bb67d44f0c67bd3c8767adb0e3678355e2677efbbb67796d5c67767087675cc7cc6758fd15674b1edf6742a7d3673d759c6722e924
  | 7, 17 => 0x715a4b967127c789711403f8710fb16270fd72ea70e8ab9670e3dc6970cd5ae470cbec1270be612170a01ff4709a1b237098f8c1708dd94670827fab7050cc067036c48e70178d27700e5ff370065eca6fec830e6fd5c76f6fc2e2136fbb61236f9ffc576f987e2f6f43ea976f2eb18f6f1fbb206f19a6806f0d25076f043d436efc04706ee798b26edfe1eb6edf7c9c6ecf3bf56ecaacfc6e9840396e85e98a6e7696f56e6656486e41a8da6e2de3216df1abd96dc1cf2f6dba452e6d890c186d6196406d567dbe6d1b550a6d13af0c6d08e2276cfbca986cd1684b6cc270276cc1acb76ca5bfe46c873f416c81d66a6c734e9a6c5d65d16c3d6c836c322cc8
  | 7, 18 => 0x7715643c7705e83e76f4871676e3013076d9ecb176d0c1e376ce319076bbf7e376a6eed276926ef87669dadc765f42f5762067a376010ff075f001ec75d282e1758219127579e8487548f84f752e75717509406474fb6bb774dd2a1a74ace21e74ab7da274a08e907480d247745b7d897445e3d37440f1177433c6d8742731fc7416a95073ff5c9c73fec65d73e8c98073b7125c73b11193739d8de6739d6ef2737e297e734c9f76732cb951732864177319db9a72f0dfcd72d87a3472cadf5972ab5f4f72a89f3e72949a0a727f3775727bbfa9722f6230720d40d571e7969571dd02dc71d8fff671d3a02871c71b6c71c312f171afb552717699eb7162bd45
  | 7, 19 => 0x7defd92d7db6488a7da63aaa7d9e80da7d6b8e997d2a18b97d2554457cff54597cf70da37cc16c437cb55eb97caf02367ca027e27c9f7e7c7c960f687c3f68397bde17317bd8a2127bd6da417ba1127a7b98d07a7b8f7e127b8be16a7b7ce0627b28e4477b103aa87b0ddb947ad078527ac3e1087a9eb29b7a6e7ebc7a5716df7a1a3cad79ff987879f15f8f79d94eb879c53e6079b044ec7993c5dc799197e17976ef16795af538793f4342793b924b78ebe05e78becc2978a3a4887896b1d87891b1e4788a7b697881ab04786ee844786dfc597862d6897860e6397836797478225a4c77f91bf477dbdffd77d6c5c177cbd18277c666a7774c34fe773a9c7c
  | 7, 20 => 0x846a05f5845b963e8453f5e7841cbaf984135e9583e19bc5839ce2a78394a9d4836650848363c3f6834f3693834bdbd48341e6cc833dca228315c7328304c4bf82c9e5be82b5af5382b2ca5482a1d2fe828f2ba382771924826fda9b826bebfa8265c31581a2966481975c238164fb79815b949081578c9481573a69815333048119fa0280c5100980c3c81d80c250bd80bc79ac80afca1580a021e3809d901e8095723c806943d180637982805a568b8035dc3e8032d812803070bd7faec9fa7f8625ba7f8349fe7f7cb5047f6c93bd7f6227847f348d087f2619507f1d0ae57ed0a91e7ec9c7b37ebc238e7e9642097e7424c07e5eb0787e1ad5ed7df6e3dc
  | 7, 21 => 0x8b793b1c8b69ff958b67488a8b2f2b7f8b246a3a8b1174388ad5b1988ac1d3288ab280c48aa2abe88a919ff58a7a9db88a7a32288a1656d28a0f033c8a0183ea89fb74e689dcda8889cb9dc289bf68078998ffc98997b88789759a9f8964002f895f83b6895f1924895c4e14891c294588dc7bf188d4431e8856635b8833f55187f84e9787cdf41f87b698fb87888bea8763502a87614ac687299de48708d3be87036df18700b65a86cf379386cd349d86c6fec0869aaed5865fd91e86453eb9863e01dd86355d73861a5c81860c2be685d188c985a96e1085a4cbd1859a43438577d8858574e5528515b8cd84c8f40284b611ad84b1beab8498e7e78488c06e
  | 7, 22 => 0x91b41eab91b163cd918b65e1917d6985911fadd99103db5190eb9e8f90de26ec90c5b55c908af56b9061903f90269eb790145c80900e35ef8fed94f28fd11df98fc1e1a88fb5f2e98fa4fb548f8b65ae8f64cf5a8f2f8aec8f215ec08efac92c8ef0bda98eef66838ee17f128ed8dd848ecc8e8d8ec7b0ec8ec451bd8ec351418ead3fb68e6302838e6270d18e5c42998e5910f58e46ca478e29d7d78e26e5f78dff31bb8df2281e8da850658d8accb88d7aed198d7869e68d6b31b08d67b6358d3ca74e8d145d498ce0caf98cd297818cbb13f68cb996418cb5433f8c8d4e388c839dfd8c5fd6378c5216ac8c120b358c104a9a8c095adc8bfbe3e68bd84a47
  | 7, 23 => 0x987023bc986e80b7986d91f79850b2c29836ef269811ba8397e3684197e2ad7a9773f442974a5a399747c87496f4423d96e503a696d72ef9968ba162967edfc89677bd2a965c95899652eef8964b723296418dad9609595395f0bde49596c38f9582637995546bd09553881e954a07bc9522500394ef05b794e8795694e2a43394bbafa894a6a29b9492ddb29489f60f9488d3d3948722919481006f947cc7b2946e01b294603ffe945e180d944daa60944b5ff9941f45fe9400e2b0938b73e2936f4b1e934ff48a934f2dc493384e8a9323bdfe92f9ae4292e7667292ddd80692bb609592ac8b109274a52892646ea3923924e792352ad991f1d7d291ecb7d9
  | 7, 24 => 0x9e33d4ec9e1c6a839e0665df9df4f9a79debb0569deb9d439de50c1f9daa7bcd9da9a9399d8e14769d3f16bb9d3e8f329d2f0f239d2bd9599d12b9ba9cf729b79ce1f1779cd5fbe69cc5213a9cb54cea9c9770129c7727579c44bee19c3461a49c31e4e49c1b7c679c14133a9c0a3ca09c0945a09bf921819bef31479beea3a89bcc03089ba8ca2e9b9526e99b7956e89b5a06fd9b52b2589b0e14a59afbd4429abebe1d9ab8455a9ab180269aa558329a9e3a6b9a9d4eb79a8808c39a78a26b9a67f3379a538d659a43ff8699b7a33f99b6e7dd99aa12169990e409995814129944d26b993a6632992cb05d991ca95b990ba27998c6cc959897bb2598921757
  | 7, 25 => 0xa49090eca48abf72a4825f8da47147b8a45ec7a3a427599ba3f6f2dea3bde632a39c9fa5a381a8eba375a935a34868fda33c3edda33be304a32d150fa317fe4ba30d00b1a2e7f739a246da7da23d3a6aa21667e8a214873fa2066a62a1dfedcaa1c22db6a18ed7a9a16d9d43a139947fa13530fba134e400a10bf6fba101dc92a0dbac9fa0c6eeada0ba2447a08d943ca0855b69a072054ba06bbb55a03a73baa028cb9ca01eb416a00e5204a0069f599ff7f4c19ff15ca99fb4570d9fa9c7779f9effc39f67cab99f374bf89f2debc79f1dec7a9f0c24059f03d0f89ed42a8b9eb1c3c19eab00239e99c5e79e896df09e7b41be9e68ddc59e5912e49e56811f
  | 7, 26 => 0xac9c6f7cac8e4406ac7a8dfcac49d75fac3ae745ac203c81abea86aeaba7945fab59c480ab4af440ab49c28aab3fc371ab377bdcaa9df40aaa6e8fe7aa6baa8baa63b232aa002529a9d0a9a2a9c34916a9925c3da977f993a930a090a918e0f1a8e58ae2a8df3133a8cd2faea89c906ba89a1b07a862bd1da85af744a84a90f6a84315e6a826a19ea82101fba7cc66c2a76b4f4da76199bca73a9fe2a7352dc1a73369e3a72b3a68a7153f15a70aed3fa7070867a6b0199ca6ae84b7a699bdbfa68dd35ea67792b1a64dd2f5a6375980a6365dcfa5ef34eaa5ef21d7a5cc6a95a5b088f5a593c971a54714f0a54213c6a53f8738a4f18a74a4b7b929a4a067c7
  | 7, 27 => 0xb27d87b3b275c1e6b274a0a9b24fb636b24f52b6b245d0a5b23ccd8fb22e5d43b221b11eb2069b61b1e9f931b1c9a275b1c96cd9b1a7c4f6b1a29070b1838f47b1680541b165918ab1612315b14516fdb1298933b1200722b1074598b0fe0b1db0c888bbb0c810ccb0bf5608b086c2b3b044ba39b0443e12b023b0e0afedb434afe9653dafd81807afd5efccafccc4ffafbbda67afacb969af9eea97af88ed45af7e5c2daf6a54ceaf668ffaaf5aa227af552038af470c66af0603d3aedd696eaec114e0aeb8f7e5aeacd1bbae732135ae5ba33bae43e66cadb0dd5dada685f3ad60b0c8ad4fc582ad35d9b8ad09eef0acfa2dabacd6670dacbf819aaca46ad4
  | 7, 28 => 0xb791c31db7794bf6b758a4ccb7570902b749d50ab72f4b60b726c8a2b7074dd1b6d79995b6d59dc0b6c4937ab693c46db65680a3b64e47d0b645a547b63f02efb6358400b62871f1b6232a94b61af1c1b61836b5b6061807b5e1d761b5e1844eb5df9bc7b5b77e2ab5b461f1b5a4514fb58b1f69b57fccb7b57ac8adb5636fb9b53755eeb5312130b530b720b5078bf6b4fd6111b4fab571b4d356b5b4539596b4449263b413f3d5b40a363cb40748eeb401d527b3fa7eaeb3c24a54b3a27437b3757fb9b3687d88b3686ebfb34fb490b34d471eb32dcc13b3268dd7b31a2676b313de72b2e61f3db2d72346b2a179deb2a1789eb28f99edb28e70d0b28a2fa9
  | 7, 29 => 0xbd197d31bd16353ebd012136bcfe4169bcfcf4e3bcf03cf9bc885194bc878051bc7ca571bc7596d4bc689002bc5e90babc3e1591bc16551fbbfcd59abbf07120bbecc5edbbdea910bbdaac58bbb9ddd8bb9f5d81bb734eb0bb6bf353bb50a754bb27b67dbb1dab0abb1a4d08bb0d1c18bb067030bb05c3b9bae50a21bae435a9bae239e0bad40945ba506113ba47a138ba3fb5e4ba2fc850ba036cdbb9fb3ed2b9f6f76eb9cec865b9ca7d3ab9c6ad7bb9b82daeb9b21282b9aff4dbb9a82248b960c546b9238bb6b923739db91f90c3b8b4c543b8acffccb8997bc3b892642bb8750d6ab8572b6cb8388016b827d0a8b8273574b7d447e6b7a8f6efb79ae05f
  | 7, 30 => 0xc45b15b3c406c3f6c405f0aac3f04a81c38bd864c35a0575c339f945c3101f35c2eec356c2de6d46c2d9f928c2c79a78c2a56e5cc2a10f6bc29fa425c29ee904c298d698c242ca78c21c3bcac1fec366c1fe4316c1c6f28cc1a1f633c1903dcec18fbe0fc18ac36bc182f155c17b45e8c145cffbc1438dfbc12f1bf9c124aa0ac11c60a1c11b76cfc112aef1c10c93d2c0e7a473c0e46e0dc0df58e2c0d984d6c0c437dac094cbd1bfe5d187bf8bfaeebf851e63bf6dea7dbf6a8947bf52f044bf1f539ebf1f1ad9bf1a8222bf1361a9bef99761bed541f6beaa83cabe6de1bebe65a8ebbdc4de85bdb59ca2bd9624e0bd90d5bfbd84ba47bd5c6ceabd575833
  | 7, 31 => 0xcb76685acb69ce5ecb676701cb4d1482cb3a78bdcb19a1c9cb0f0ac4cb01c7e1caae28b9ca546425ca11e51bca04774ec9fb379ac9f8ee7ac9f3d846c9ea2d62c9d4ea7fc98e47ffc98c2a0dc9838d07c9791836c9315b26c925f56cc91587bfc912b581c900893ec8f8b2c0c8e2cba9c8d853b2c8c4803ec8bad4eec89d7b8fc87fb9aac81b12f1c8122111c80802e0c8002be9c7eb9b5dc7b9162ac7a0b93ec76aca4fc73fbf98c72a8082c7293beec71fc81ac69e7be3c63bedbcc6303997c62abf24c5f87b2fc580df36c57fd30dc5477277c53b428bc532c1fdc51e0c9fc51c6308c50fba8ac4f17c22c4eab690c4dff209c4cca2acc4b98e87c489c356
  | 7, 32 => 0xd1cce4d6d1c7e360d1bac628d19acd7ed1967357d18f4277d1689b67d130e37ad12e70bad10ef6cdd10ba971d0f46623d0eed897d0eb3043d0df1bf1d0d31777d0b92cb0d0b2fbe9d0998f79d06fa9abd0593b13d008a737d00843b7cfb93b24cfb6afd6cf73c5f6cf65523ecf0fe20ccf0bdce5cf0627f7cef74cf6ceed22a3cee27a34cee2179cce06f681cdfbffc3cdec3283cdda13d5cdb8e0f1cd5d3db9cd52d7cdcd43454dcd2585cccd01b76fccffafb3ccfecc85ccee9b20ccbf29a0cca0f096cc7d1510cc67d89bcc64200acc5e9a47cc5b0663cc279164cc231894cc0ad1e0cbfe7067cbcb1a58cb9f0c58cb8cd465cb849b92cb806a91cb7a0fdf
  | 7, 33 => 0xd74112a8d734ab98d71e836ad719f753d6e7a459d6e2b88bd6dc649ed6d53391d6b13ff8d698d3ddd6281e50d5efb717d5e9bc79d5e6dcbdd5dd9869d5d51448d5d24f5ad5bc06f5d5a576d8d547dd01d5443201d5025119d4f0f799d4eb7512d4e7262dd4dfb9a3d43a869fd429a54fd41e742ed41890d1d40806fed4056c63d3ff0dd7d3dc1b95d3d3e2c2d3b5450fd3b4ff11d3ab9947d39eec29d397cbacd379eceed36d52f2d361a346d35f5289d35d4250d338bdb8d32d2ca5d31dc88dd3054c75d2fbb24bd2d79b92d2c7c583d2b65212d2b50bfad2a6e32cd28c47b6d271ba71d257e8b9d25270bad23c8d64d23889ebd228ce82d205d566d1e96afb
  | 7, 34 => 0xddde2f58ddce1171ddad6841ddac6c7fdd2587bbdd2502e9dd06e3d7dce8df5adc8e32f7dc7a461adc6374cbdc56894adc0b8b92dbff3966dbfb4742dbba46a7dba8edfedba8299fdba270bddb9b557cdb3dab48db28fbbfdb14ea86daff36dfdaf3b57ddabcacbbdab95c9ddaa45531da4e3c2ada2226b4da03323cd9cb3932d9c9b650d9bc721ed9b59298d98f9349d984ba31d982c8fbd97f9688d96c09f3d95ef62fd95b6233d93d87e6d9302160d91bb4dfd9137c0cd8e17f45d8df48fdd8d69c0bd8c624d8d8ad80a4d89dfb22d89c90c3d889276bd8647d04d848ff2fd80abb2ad8078597d7cc58d3d7caf959d7bcbfb8d7ad4458d77e4e07d7539f65
  | 7, 35 => 0xe518b692e5159907e50cd6afe4fed321e4ec07f4e4b59193e4b1429ce4a9c7bfe46f7636e46f4b18e446398ce3e26edde39c43bce38f2d78e365be02e35d852fe2fd77ace2f73a11e2f6cea5e2e802f5e2d0f16ee2c0314fe2a3a791e27b5cc0e2785dd5e251264ce23ff47fe1f35799e1e4d452e1e47322e1c39079e1c20b0ae1a30e15e19ebeece1875ef9e159424fe1560784e14b11b4e1410c7ae11d5fdae10f0e0ae0d65099e0b6be53e0b10538e0778381e04d6edde03bd2b0dffb16f0dfe94487dfd7cdb5df7d2e8cdf604d6adf51b9fedf20b800df138139df0bc77bdf0ab98edeeb28edded8b825ded551a2de9849e3de4dbcd2de165839ddea6151
  | 7, 36 => 0xeadc87a5ead47602eacca4d1eac741b1eac36ef1eab44034eaa78c21ea8b3a97ea18a4d3ea129033e9e08265e9d791d3e9c53e70e9c3c2e1e9bfc200e985868ae9840b59e9799f20e96d9eb8e965cbc5e93d90ece9060583e8e297ffe8e13f4fe8dbd134e8cf8ba4e8c7fbc5e8bab8e2e8b9d2e7e8b32ee1e897412be881f5cbe85a7ff3e8336057e80a535ee7f9f9c4e7baf5ffe79d5b38e78ddb80e779e136e77177a8e75621b1e74840b9e73c7e08e72b167be71705cde6ed781be6e489dbe6ce78c0e6baee48e69d8a9ce69551c9e67d713fe67125ffe669c3c7e6334511e6036716e5f2c308e5f263e5e5e1b3ece5d8f550e58fee2be5728106e54ed277
  | 7, 37 => 0xf0759b76f05e0487f05ab396f0592944f04f03a7f04df3e5f041e202f0296f4defb15054efae6c75efa703a7efa360c0ef9e2f1eef9cfddbef95be8def7c4fd9ef7684e6ef4e4fe0ef335fc1ef2e9b0fef201bafef12d323eed77870eec559c2eebdc1fbeea09446ee96a5c4ee813f2cee773458ee58d852ee587cc0ee4a0ad4ee459ecdee36c9a5ee28865dee21ec50ee1f224fee12c54dee0296c1edf94925edf00c4cede76e22edc3c90cedc156a0ed8d83bded652011ed12d751ecf958ccec9a04c0ec83f7cfec6e369fec20b13cebed0dceebcd9563ebaed3bfeba52384eb9304d6eb222eefeb0d82a6eafe163ceaeb07f3eae85dc9eae2cf20eae01414
  | 7, 38 => 0xf5d47131f5cadd78f5c74da0f5ad2c0ef5a73641f58eacb7f58549d4f582e554f542c7dcf538ef26f5373f08f517e2e5f5175256f4d90d55f4b303e2f48e01d5f488d54ef44f1ff8f44cfbc2f435c7dcf42bd9dcf42435d0f3f82decf3e6f838f3a8a818f3a4cbb1f396896af38f9b8bf3782b78f374f7f6f367d1f7f3278aadf3204eeff311152cf2afb1f4f27d7a01f2713ad7f261a728f25261f5f22d49fef1d06b38f18b58abf17526c4f16a3ce0f14482d0f1411580f1350785f11c0c0ff1195156f0e80b01f0e61da6f0e4d49bf0d31038f0cccd2af0c49457f0be3d76f0b6b375f0b4a34cf0a4ef4bf0a48111f088ed8af0857a5ff081bb37f07b02c5
  | 7, 39 => 0xfb88fb78fb870272fb665942fb50f6a5fb3e6e67fb31eed1fb2e4632fad792e2facfb439faaebdf9fa5d4e62fa2bdd19fa28cdd3fa150483fa00f519f9fa9f5cf9e44067f9e348d9f9d8abb5f9d10f84f9c46b9cf9b38880f9b293eff9b08f47f998c691f98edd3ff9745501f964d1c6f9611aa0f9552142f9542660f92dd199f90dadc6f8dbc959f8b827e0f88fa7f0f880c6d4f87cddd5f874971ff853b5c3f8456696f82e5cddf82ae3b8f7f28f48f7cb35f5f7c0797ef78e3e05f7813a1af7712f20f747f5b3f732ec91f6f4ac3ff6e41929f6d76149f670f085f669d392f66671a5f642186cf6409885f61649e1f60f6f16f5e116c4f5dbf51af5d8cd65
  | 7, 40 => 0xffdba5c4ffb86463ffa45b0bff99db15ff945926ff52eed6ff49e30fff123350ff0402b5fedb8573fecc54adfe971ab2fe82066dfe813061fe6faf54fe69f639fe24198cfe029c7cfdf0164bfdaefc54fd93ab53fd90beb6fd8b6221fd676c26fd569a1bfd03f230fcc3aa8ffcbd4b15fc02cecffbfcccbffbfba3a5fbc7748afbc60337fbbcb1d0fba57992fba0aebcfb93201f
  | 8, 0 => 0x12a036a6126ac74e122bc8a911f546a6117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d109989db108cbea2108a8de8106602d20ecd7e060eccb7400eb2ba8a0de1f81f0db6ae630d31a8270d2c2e290cf6d6570cda57470cd4669f0cd29d6b0cc838990c5bdf350c5bb0680c11c00d0b8bbf6b0b5d6d290b203b970b15b6280af1fed60a9f6c030a5f088e0a5133e109efeca509d69a71097037230820a7830801277907a389060790ca2a07852a5a07695452075d3abb06940e5506533b14058c8cb80499b2c1045a056d0451cc9a0426a54102ded44202183851020fff7e01dd076b01737d880122554d00f26ece00339b29002f4827
  | 8, 1 => 0x22e094e22238b79e2232fccd2205790021d460ea21a9023c212e127120bd10b42085ba6f204508b5200848ee1feb40ca1f96edc61f505e561f28e87e1eb9c8591eaec2be1d43fbd41d0c61251c7f660e1c59361b1c4478291c3bd1d81c0b1db81c02e4e51b9b06e31b2750f31ae554351ab4d5741a6beff41a3039c41a28899f19b15e681983ef5b19728323196926bf194eea6e18ed5c0818bc18ae18b98c20186b8f5c1867ad1418097fbf1803566017c2485d17c02815179ba5681742223f172371541703b38d169f5cd9161ad8331605923f155b070714f312d414c25be714b7efae147be17a14755aa7144456111439cce413ec0a3313b478a212d88d17
  | 8, 2 => 0x37a8b67b376a4f69375c328c36fa74a83661bf2536209e1535e8537e35e35c6635db23933578c84e352b3a5934bd92e334bca48e33c0c90033833edf3284d74d327c9e7a3265f7993263f9b831b30d7c315f0dca313507a6307f0a6530797d6f2ee5f83b2ea7d59d2e97aff22dc35a212dbb214e2d7c3bfb2d6782ad2c9d909e2c8995d12c33b3742ba13a5c2b7a0cc62b5379482b384c952ad82ba32ad2a9b42aa9504829e93d1729ac8396293de185292e66d92900b4f728a5bcb427a4a97827928aca2781934226c74c06261b7d8625e008592563fe192547379b250036df24c639ab24ba3ed6249d63ef24923197248349f2241a19e723d4986c23a42b1a
  | 8, 3 => 0x4716cec646f3f1d646e757da46d95771467f515d4667b1cb465f78f845d1eda1455fb1d04541e848452de031452bb7f644ea489044aae862449d41de4433319843cc4196438a0115436b49e54307780a42ed440f42a809fe41e4c45341cd32dd41a234a6417604ab414c634940fe68b240fd5c8940f62fdf409f8ab4409e34a4408d44063ff1a89f3fd89f2f3f643da43f521ef63f1911403eb72f933e22f7d83d9f9c853d41059b3d0bb5b13d084ce73ce83b323cc117773c8ae61d3c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a3a4a87f93a1aa6c2392a12193913ae5c38d4e1af387f886f386dc6753860df7e382614fb37fc88ca
  | 8, 4 => 0x595bb8d459428c4e56a65876567ab1f456713ef9563d6c9d563a3637562852a05619d07f55b00d5b552f3dc75516b86d54bb1162542b0a2053fb90b353ebb6ee53d94335532b31af5325690852c6dafb52b23514526f455b52652dd55252bd0d51bfab7251a2f1b55164663951529dc45123e01950c1bb7d5062e4425046c4424fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4e793bc74def43ed4d2e4be94cfebf194cae6cf64c50a0f34bba97004b8b4c2a4b43cfa04b36c4a04b0d46544a258bc54a0c99e049e5240849dfd6194969bbff49579d514937a4af490e14d748be36e948a30f48487c5601482cc71147e5621747aec13b47a51ae0479295b9
  | 8, 5 => 0x6d5d4dc16d42739e6d08e2276ce0bd3b6cd46e566c96dad26c322cc86bf88c416bee9c076bd02c766bbf6b7e6afb3f026aeac5db6a9da52b6a866f276a20792e6a0e5a8069904ec969415288690b0d39685bd80f67af13ba679e3ab867360e8c6722ad0067108e52664b1a33664a2e4d6640f86d6608c41365962e4f655e0be164ede01564d6e24c64bb1a68644d15206438425e6430b85d63ff7f4763e020e463d8096f63ce023663716914630363cc62a89ff7621b7fc5620d6f8d61d2dd3a61b0ce8d619f6a4560f5b6426091d258604bbc7e60364b425fecffb25f938c875eec2d245e4e7aea5c6c86d75c0fa18f5bf8a09c5b919bb95b8a9b545a910ab5
  | 8, 6 => 0x84fccbd184d8e40084d2c17584d0ab2d84689b4d84135e9584013fe783b31a7d8374ea79836cb1a6836a9b7e83199136824f20f6824ebd76816c4ed88128f3f38077f71980067e947fbb0c1d7f2d59fd7e67abc27e31995e7e2a903d7dd7bdf57d601b887d57e2b57c3a52057c10b6727b592f407af98ef17a7938dc7a51c3047a076bf279ff8fe97937382478e4f5a2779b444e773a3b4c76abcfae7673e45e764d3db576374ac775b7bbb075a337077596bf2d759045d874e1c74f745985b3742c1b0373e927a173be14ec735a86ea72f58c2c71e3fb2171801e4470e422b070227bd66f653f376f1f7e7a6f0d25076ee55b736ea16f056e04382c6d6ed5cb
  | 8, 7 => 0x9629213695cb9afe95b97c5095a70165956af0e49542aab194ffe11f94ea21509452b81d94213f909406f9df93a06ffc93080b4c92e1305c92bd4609928a057692427637923c767591505196913e368f911bcb6190dec3a29094369190761323903af60b902d5b0c8faa1b9f8f95124e8f66a91b8f0950aa8f0252678ed4acb68ea9ee8a8ea1b5b78e5c135a8e349d828e3118c78dbf9f568d8425078d0214918ca877188c9dbddd8c5ba5cf8c27a7848b02f4388ac1d32889941c668969c35588f2ca4188a3b6dc8899f1fd881c49d687abe57287a8462487263362868acfaf8646d6de86229554861b4d85861a5c8185db428985a3bc0f857f37778513d73f
  | 8, 8 => 0xa8aceb64a7de7870a7cbc393a7420870a6304a8da61c3eeda5ef21d7a5dd0329a5c5513da5bb71b5a5938a8ba57263d1a54e664ba4d2166aa4c9dd97a451de4ea3d3d878a3bd12ada3ac4ce7a32c9765a304b735a2729855a184c90da08ce91fa0643912a05927dd9f574e1a9ee8568d9e34edaf9df24a1a9deb9d439dd97e959d717a869cf9c3bc9cee05e09c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a8d182a9a80d3c49a7af97c9a02cdee99d4553f99ca9ecb9982f7c799661cd8991cda3d9914f27f98e639c898c8770b98a7fe43989ed46797e4107297de4ccf97b3be8397a2ad88979476b89790a9e0966e67f0964fc4fc
  | 8, 9 => 0xbf942fc8bebd2cbbbe769f18be2c3e52bd4946fdbcc844cbbb553d6fbb32f41dbaea72b3bae239e0ba7a062eba322c81ba2b822dba11faf3b9fc0058b9c4a930b96d0978b96ac126b93140c9b8db3bf4b8b93da7b800f691b7f96484b7acf0edb5f481dbb5e0fc76b41a71fab3c7f7b0b399a266b35ff266b3034916b25ec8e9b1f1f8aeb19e29acb158ad0fb14a7c74b141b29ab0b62913b0b06ff8afe37ca7afd73875af99e6ccaf8e44b8af359018af1d0a4eaf0a244eae9fb3e9ae6ff2a8ae5dd3faadcd7c31adb8d1c0adacd301ad1f9a1cacab5189ac584a90ab858806ab75d046ab7128a0aabb0592aa6b1466a99d0106a906a98fa8fdcabba8f48ae1
  | 8, 10 => 0xd0bc3a17d0ab1f49d09be3c2d0926277d0145ca1cff609b7cf7791e2cf54f589cee4c42bcedaf033ce904c00ce63f497ce16f6e3cddc3d11cd79adfbcd52d7cdcccd458fcca5cfb7cb78c448cb694c08caae28b9ca965058ca93785dca5896e9ca32ce43ca323fe6ca1e5d15ca146f43c9b1feafc972257ac9123a57c90dcec6c8bac5fac87c4895c82a4e78c6dc9e7ac66c1ee5c634e73dc613a061c5ca4838c5af49adc5a6a101c5825014c5547d17c5164b1ec437aadcc3d12e09c3827a75c3753fb4c33bcbb0c3101f35c242cba7c169a7a0c1522335c11b76cfc0edcc81c088584ac060a091c016ba9bbffa0036bff74d00bfd6d0e9bfb0bb14bf9c689b
  | 8, 11 => 0xe5685c65e5563db7e50d18f3e4ee680be4d4507ee45de151e4386609e3cc9162e3a3bb46e337d007e2a072a0e27df1c3e2182b15e1f09bdde1617b22e159424fe0b0bd65e042b81de03bb19fdf1b03fddf0b1436deae0fc1de53bb01de2570bcddce86eeddb2f137dc06615adbe0235adb7c6105db2c04c2db27b5cbdabcacbbdab6ff36da70651bda5e734eda067d68d9f67adfd992242bd8387e39d7fdd228d7cf11d9d75bfcc7d753c3f4d69e5019d6494dafd6363344d5be2d13d544585fd5053b33d4c65289d48d31c6d428db12d423db70d3f99519d3ba0645d358ca24d2b37aa2d277431ed271ba71d20f18d0d1c37e0ed175aa0ed11892ced111535a
  | 8, 12 => 0xf68b6510f63e7977f5b49804f542c7dcf4ed8e48f4da989ff46969daf43c55a5f3f2f90df3c7c4c5f24622c7f2084b3af1dccc71f198da04f071128bf05ab396f029aa86f029071eef2e9b0fef1b1762eeca28f2ee9a4055ee18b783edacebaceda087bded5a8c58ed03ec8bece124ddece046c1eccf062fecc677f9ec9f0221ec85e6b5ec663512ec4ae460ec1da970ec01c0ebeb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feb1c83beeaac3b0bea5d6b67ea5d0618ea483678ea36d74ae9f6ba3be9e3dfc4e9b88a37e95ac8b5e8f3ed30e892c0b4e7baf5ffe76e1fb8e7311744e72b167be6f82e66e6a45857e6527f1ce62388c3e5f93c5de5856fa9
  | 8, 13 => 0xff652815ff1a6c23ff123350fee14d72febb539efdf4a2a0fd76da79fd1304b1fcd91e0cfcd4c3e5fbd7e007fbcfa734fbadfa39fab21684faa3a2ccfa4e329af8efc2edf8a2ddc1f8350b36f7af6be0f7a272fef75ba0adf7096ae6f6b22f67f6a010b9
  | 9, 0 => 0xf9554771c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b160e5e2b158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d669904ec962a89ff74e31041e44efaef6448b58423ef2c930242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xb20b2126000000000000020000002a091020000002812204000000000000a0054484028c0592422280120006484058c9400422000b1928000021016324c022a4228064a007650805909400420040b192800c960109211000000002c4290221140058c940000000000802059c054c9049001924220009200054c9210124004232864804800000000003840d080d1920920076484450024006490801024800000000001840c0000000030814651832484400423008a99280084600c9049000000000000001f6484058c9400
  | 1 => 0x1400000020388040064908801800019432406300000004280440c0000109100818000a98a0918000144058c9300000006000c4020006416324c00008c9920918000059058c9300000000001420400001404148100086a0003180000001000a20600192420046000051140324c00000a80c091800005902812300000000301440c00000850188180000014091030000015002206000008000c40800000163248000042014091800000000000007000aa6081460000000900188040000108011008000000000002
  | 2 => 0x192050246000000002048810006c90203180000000000e1010000068004402000000a0388040000022051008000032484201001b242a00600001640a038c000064a280118000084500c9300000aa0501c6020000085008810000020005102000c540012300000000000000800464c5400c00000010a09102000002144020600000001802060046002018c00000301c09180000000440e201000008010a4080000114008810000002a031030001532412300003006480c6000060105038c00000028042902000c921012300
  | 3 => 0xb1824000061109048c00008c004051800000a0381230000000000000000000040048818000020a011020000000040103000004800440200650c9008c0000648040318000000424022060021a8001460000600c9028c0000000000108100015028123000000c050246000015402028c000000004051020000050085206000004218040200610c9008c00000000403100800840080a30000000800244080006494048c00004201c091800001521012300003008481c6000000080028804000000403102000001440a201
  | 4 => 0x192010146000000041048810000021203103000000000210300300648246000026006038c0000420040718000000324c82010000042a004080000085048818000000000004800003000e20100004030146000045540324c0000000040510080098018123000010801024600000000000001800c2102091800000224006301003008498a600000014041481800c021a42180000845010d30000312608146000053540424c00002ca280518000006058c930000000000142020036441028c000001128031800018432500300
  | 5 => 0x192010246000032500018c0000a2280849800000010006206002326490860000464c9008c00000100c09180000554000a30000308648246000036514028c00000c82c84980000844000a300003008680c6000000140424810008c19242180000000080a206000004201c4020036481048c00008aa286498000180454c9300002300101c6000036441048c00002aa1a05180000004008520100000208144080016416204c000086908051800000000085104000000102440c00424c9210c00000a81c09180000003540a206
  | 6 => 0x3284080c6000061109008c00000018042100800020280e3000029aa2212600006510d008c000064a00051800000000806206001088001c600000080a048c00006281409180001193140a300002000301460000000c002880400c021a051800000010085206000008288040c0021100048c0000ca21203180000c024006301001824201460000068c9048c00008680c051800000001812204002004a00c6000014402028c0400869080918000000400c9201000000020220c0000806038c0000a2a80869800000041500204
  | 7 => 0x1820302460000464c1210c0000c09924218000140058c930000300a2992600004340a048c0000c0192421800000040406206000a26001460200000840288040064a024218000002038123000018a8a0046000040006038c0000c021242180000c940012300001b24282460000464c5048c00008c99280180001094200e300000008280440c0040006048c0000c21aa40980000c10180a30000000030144080030484048c00000010840100800000180e201003008a98a6000000006048818008680c0918000000400c5201
  | 8 => 0xb20a40c00464c9018c00006aa8840980001804240a300001b24a0246000000105028818008001c0918000194424023000032882804600000008121080400a2a8064980000c50080a300000346aa106000061115324c000060814091800011930406300000040b1926000000101028818008402c849800000020006201003008499260000000060288040086928031800010d210023000030884a0060000000164348000080014071800018042406300000008280c40c004000a048c0000c01aa4298000115510c9300
  | 9 => 0x84a104000000000414418006c9024218000019059053000018a80014600000180a038c000064902421800008445002300002000b1926000000080038804008680405180001894340a30000282a21926000006416434c0000c020a051800010d21100300001280301c6020000016404818006c90a0118000000200842010018a0102460000464c5008c00008c98205180001495010d30000000828244080053540414c00004201407180000c901812300001824a00c6000060105324c0000c6a12841800010d00806300
  | 10 => 0xc20200000004004100000192601008000020484200000006280440000000c90188000000014091000000040006200000000020a2080000105048800000008205100000005010d2000000080014400000010d4008000000000030830000000012106000000021220c00000000284180000000848820000000000001000000a824400000000010440400002120110000000000411040000060908400000000001841000000aa0510000000424c52000000000024208000010d1048000000108011000000032484200
  | 11 => 0x848044080000006028800000000405100000000080e200000008082440c0000000210404000020a8210200000434022000000062a004000000000214418000020a051000000032500200000006081440000000c90088000000014071000000001812200000000000420800001050388000000280849000000005905200000008a004400000000e048800000010a011000000000040106000000102440000000c5048800000020207100000000000a104000006482440000000000084180000000600808000030412200
  | 12 => 0x10220c00001444248000000102209008000020406200000000010220200000c902880000000004288080000000c910100000a21024000000140324800000021209103000003040620000000208244000000105324800000020009100000000004110600000a099240000000c121080400001280310000000514c92000000040814402000011531480000001aa20900000005150d200000008681440000000d54208000000000640808000000006109000008a98240000000000084040000108071000000042406200
  | 13 => 0x42a004000000084028800000022805100000004100a206000000018220200000c101880400000040310000000425002000000042200400000010d048800000002c40900000002040e2010000082804400000000603880000001a00510080000250122000000084814400000011532480000002808290000000414122060000086a1240000000c9204800000021a4210000000000c5101000008a00c40800000002044100000082071000000000080101000008001c4000000016424800000028864900000002400e201
  | 14 => 0x8080c40800000c9028804000020805102000002040e200000006090a40000000c50388040000082071008000042484200000004281c4000000081048800000018205100800003140a20000000648824000000085048800000012a20900000004240e200000008a902400000010131480000002280310300000424c1200000006a90a40000000811048000000192031008000042412200000008680c4000000109400810000020a82103000003140a201000002081440200000840488000000102051000000043485200
  | 15 => 0xa0a1a40000001010188000000208409008000031402201000002a02440c00000c520480000002120310200000454412000000086a0a40000000d5204800000010a03102000002041220400000a49824000000101210800000028a60900000004140a204000002a02440800001143248000000202051020000005841200000004080c408000004101881000001920710080000424c9200000008280c4080000041028818000010a07100800000000a109000008401c40000000410488180000000808820000041500200
  | 16 => 0x1420000000004244000000000808800000000105100000000000c200000000030440000000008688000000000c510000000001922000000000400400000000009080000000004110000000a6a124000000081018804000029a8290000000214c020100000001002120000104324804000010209103000004548520000000629804020000148434800000021a40900000004040a20000000648044020000081018818000020264900000005250d20000000829824000000109048810000010a011008000000002109
  | 17 => 0x20820800000002104000000000840800000000085100000000010220000000000384000000000820830000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x5c16054000000a0501404c120440f0400f0380d030000000b028090200801c060140400c0000801
  | 5, 1 => 0x1b0141a060000001a0640e0301800016
  | 6, 0 => 0xb4330c8310c02f0b82d0b02b03c2a0a427074280842709825074240801f08c220842007c1e0741c
  | 6, 1 => 0x11c460a02c0700a11441110431080510041088211003f0f83d0f02f0ec3a080200e4380dc360d434
  | 6, 2 => 0x16c5a1645805857158551505305852004511404f138291344c12c4a118110884b0044a1241b12032
  | 6, 3 => 0x1b46c0444b1ac6a1a05c0b0690a46819c24198651900118c01188331846017c5e1741b1345c11427
  | 6, 4 => 0x1c8760b0691e0771580517076144051d44d10474144650a8530043603c70014731c8711c06e1bc6e
  | 6, 5 => 0xcc82110480c0430806011481158710bc602000f1fc7e0cc7d06c7e0447d1f0481ec7a0804113c79
  | 6, 6 => 0x180481ec6b2408d23c01238421802023460004890f81d2308b1ac8a2248821c8621448178840d083
  | 6, 7 => 0x26c28268990285401498160971ac961509510094238930183d2384b24c9224461154490f42d2408f
  | 6, 8 => 0x2a8621c4a9238a80c836298a7298a529033014a325c062889e1049128452074a01249f2789d27071
  | 6, 9 => 0x2dc98178b62d4802d0b30dc4f2d0b32cc4b104b22c483028b0100af2b8ad1c83309cac090672ac75
  | 6, 10 => 0x1b4c0028bf0dc24028412f4be0bc45078bd0902f11cbc0187c2ec052e4702e8b82dcb92d4af2e051
  | 6, 11 => 0x244c82781b0b0c7018012bc64018c60f44b314640f0c430c22078330f0011f8521f03e3081d3046e
  | 6, 12 => 0x180a73385633c452408f338231dccd2340a250cd3301d32c8a3289f03c051ec9b19c16080c90582c
  | 6, 13 => 0x14811028d73180603c9e004ac3588303c05028d6354d31e8d42380f344d3284d20c0d109cd13406e
  | 6, 14 => 0xb43337cbc074e037c1d12cde0141e378dd3707636cab1f0d20ccda028a1368971b8da3642412cd8
  | 6, 15 => 0xac48018810801c3a0b01107b39c2927001150e639440098112fc0a0806b080453902d38ce22f8e1
  | 6, 16 => 0xf4012c03d004340c8601707b3a8ee0d02e3b4393b04f3aca0394b93a8330b80a3a4812dc670280f
  | 6, 17 => 0xdc6013cf83dc0f3d84c3d48325cf43ccdd250013c4f20181b3c4b8144af018c83c0713bc9c28cd0
  | 6, 18 => 0x180301d80f3f837270f63f4fc0bc213ec70120d93e870360453481b12caf0b0f9238bc394e73e4bc
  | 6, 19 => 0x270e22e0163d81e0ac7125c0f3dcb7409031e8053590210101260221c46a0846a2e100028013fcce
  | 6, 20 => 0xf0201010a085092bc7a420f61647a118bb41c1b1041e41d041ed0618105410e41ec780c8051101b
  | 6, 21 => 0x590d0044c43c0a12d0e03d0d2bc5412d0d25043120c412c113c0403610c1b8433482042c6e12c41
  | 6, 22 => 0x451130a04d0d0063d8f44485b028a03a8a12c078444d131c714405b31d0a34878270fd0c06c3d830
  | 6, 23 => 0x2b11c1691b461171311a3d11946117270c809cb206d16074711ed1528c7a16cfb12c290142401446
  | 6, 24 => 0x1306b0bc720144b081221a521028600d82c28d2016446394460d82c0711f478b703c25184254751c
  | 6, 25 => 0x4a44c200782489c1ac8006c9c1040a2c12815927238453901b499254907248c4b1300f3804b0783d
  | 6, 26 => 0x39c0506c1e3887b0741d1844b4b81612ca94b4342410a4b02e100c8131024ad0b0ad2a0143c1b005
  | 6, 27 => 0x1bd322e1334c846084c8144542e04c4c428238661ad31190664c04b0ec9a190850752f0cc3309885
  | 6, 28 => 0x164514e84d39c5f0780a12d38090064e5381b46509c450293703c63389364d4711506f4c934088a1
  | 6, 29 => 0x11912c330787a4f8333890c490262613d310064f11b1a9224f0f90cd3b228014642b2ec8e06c5a
  | 7, 0 => 0x50d4f2c14e5347a524af1146d5314b529494fc985200151d46081455102450c6b50941500611ad3f
  | 7, 1 => 0x574015515c1fd5b2449d56959081522395855c8e1fd565455553d52551530800108152545500049c
  | 7, 2 => 0x5996556037590e21ed590815958d60080715455956001570015295b5880158560564013609157d5e
  | 7, 3 => 0x5b4a453801148a450c8e5b14d578200c1670f96b0056a4f96900568540015796713d590280113d48
  | 7, 4 => 0xcd4c5d4205e00a51562585685dcd85d9751c54657974585735c9715c15a0816f5b87b55d620fd5a
  | 7, 5 => 0x4197f5a17e005650902006d7d5b1435f0065ed7a5448e0ad715b1795456f5c43f5840a0804f0807b
  | 7, 6 => 0x5795f5a42058d835193f609765202760568291690053f0815e4f94b0cc8e540015601b5642060001
  | 7, 7 => 0x59d894398859d871c553238015614361958614910185103c204f984521433008e5314c5a07151957
  | 7, 8 => 0x63c205c58e20c7b270205bd675398d5c4265058c29143028246297d61c015456a1794d62d640298a
  | 7, 9 => 0x6516455c8e0a15064d8d0dd925dd62171416441d1fc372f1905f0200a576591826357e538245040a
  | 7, 10 => 0x30d99660062917c12d8313c9c65d4b0814d5440f28c0106c6c3914b1843e11596539526555e1214b
  | 7, 11 => 0x539a054cd267d9c0059e5454c0141d6599d54c060c15e005516704c6359b20c2053d615219a13c01
  | 7, 12 => 0x57913d6a54556661a86698d5ada72c15652d625ad605a8cf6989c5044f69582691a3679a26857a
  | 7, 13 => 0x585ad5e98566058589855c19b6b0016ad5106da912c05609506a56b0185c0a56a565aa6a59a54001
  | 7, 14 => 0xcc0100420589535e9685b8016bc05625ae50d855d96808943080011ec4c544201ed554fd5952405
  | 7, 15 => 0x589b52553e388c36d1ae015b320db21ed5e539b0588202914853991515b103d400047b6c15508001
  | 7, 16 => 0x296a170205940530c5c52d6a121486dd990807109d4617153271506c97454d406d9515e91a3214b
  | 7, 17 => 0x6ec0132172015686e5ba535b95f57d2700a0044b07820004a41e9856e5b859051005512397a6e171
  | 7, 18 => 0x6c9c541821ece25305a5656213c2058dbc5bc2039c7a5dc5c6e5735302b580d83493e5e9773481b
  | 7, 19 => 0x5381e5f1bd081c1515825bd680814b25d4c0a1c0644945c8206fca46f8205404f59d911c5bd01820
  | 7, 20 => 0x50d51075c2080205494858d4b081832716f6315058d4620d4b5d00139c8e004b0081c10055e6ec9c
  | 7, 21 => 0x6c145709c70047b71d9300426719bb5354b714245a94e7103354da3091c36a54e518e23202b578eb
  | 7, 22 => 0x3c4f1154557d9651c4f00593539be1214f725bf0804813d6172145239c75e9416fc244fc011e94e
  | 7, 23 => 0x529451814e589910adcc5441d6415c729455902617098604830eda15a8d213dbe3d982005cb13dca
  | 7, 24 => 0x579ce6454e5196b6dda55a94c081ad5c4601c433090015455313d46735b719d436443f6414320d91
  | 7, 25 => 0xa162621a5521b759c205500168dcf5695f740053214c6796120db7081545440173daa5bc305504b
  | 7, 26 => 0x119450717d12d4358029029d413ca36cd68699d35443309c9408151749d15e95f13d615195966182
  | 7, 27 => 0x53d5b5157d0808e015c25f44c5454c0816255d840cd7d5281b005d46f964755ae68d5000551121a3
  | 7, 28 => 0x55e7444b30dd66dc1e5c44f5bc01540055d961501d1759685f1a14f82067c20080e728d460fd7d
  | 7, 29 => 0x50d590809c579a8090290adbe239b507550081620804f119d86d44f5e56c5902050dd85f85a75d8d
  | 7, 30 => 0x53e6e001171dc0891f005a65c1035216f3d96613d065142013ddb519da0041e419d90043358506
  | 7, 31 => 0x6e56f774206a0c350187544a35f93f029b05c1c25c8af65d4061c2061d6f591c20917671c6054151
  | 7, 32 => 0x6184b0a95053071715e150194029435f81b0041b20d687817677d71519de4fd9f51c2052c1c57d50
  | 7, 33 => 0x800f080015395555dd27854c5bc1d545e3519a4671a97894c6c8c340d8c0817e270c34284c1ed6a
  | 7, 34 => 0x20d58135501ed430804f2c150080c35315854d5312d981ec456f88e1ed556049c015545616802958
  | 7, 35 => 0x5395e5302020d670196609164709586417a099bd7518d004950040159ca42901b519665d1685159a
  | 7, 36 => 0x6b53f080460cc1c50c0175de51ec01645ad5384b518f6585e6080e2658207956b57c7b62967505e4
  | 7, 37 => 0x15465194e7087b590e22384b5397068c01641be58564579685195108060708015f88e0800670974
  | 7, 38 => 0x5a15e07998029966cd405454c541570a5c26044b569960055e6cd6239d6d6647179d4558d7c06c01
  | 7, 39 => 0x2bd862908e5314b5400f0cc016ed816e57e4f9626b14c17164005d32bd80005512bc8e2397c00580
  | 7, 40 => 0x8187585817a146698016680503db61156f5c1685a0205bd0a751b6565686d80150cf813d7d080a4
  | 7, 41 => 0x461081eb5f51a5c0e47a8e261c201ec965656253d9851c015e17003c20005a65456850d9f7a57a
  | 7, 42 => 0xa00170401005915c5a12f1ec5015a5e993270055e84f5f1825cd400295e609936504f541435e176
  | 7, 43 => 0x813f0ad3e7b9681717e54c61505b213d62599e06a001004717b4015e953515647614358c5c71db2
  | 7, 44 => 0xfc3354c4f5c15f06c201717701953609a55e94054d99239625c94e5902450de10803f6854c08153
  | 7, 45 => 0x49d5c501ae591545d943545e1428c3578c800590180a4081d668db92399f0805b50c0a0813f20c20
  | 7, 46 => 0x504335c0b22916400401081c55c96812c7b0fd7e091595417253883589ef081ca699700715100570
  | 7, 47 => 0x6257b6bd4b59ce70cc20531896bd615914e579625c1b272dbe0057a6654066998544205bd8d54001
  | 7, 48 => 0x578e45154b6154e579f2290717c574501b650c956c94b525f0579407081d391660a01b5e8e40a54e
  | 7, 49 => 0x17871171f4171671fdcf50df35889e7514b0188e5a162515996057a02820239c650d857517a03d4d
  | 7, 50 => 0x1e820099591690e6517c1c401228205788e029600055950c015895f5454e0cc0a06c4b6c8a469801
  | 7, 51 => 0x5cd9151441515a857d9a5f4481edf76458a23946005f62919b004615cc267d9d612d6b20c607d56a
  | 7, 52 => 0x1ec200cca45c5627a1f80f9e1600205440501820591915a06d5185c5f19f6442461ca70a56a5a54c
  | 7, 53 => 0x7eda352c957c97d078015a0e0565a320d500808e7e96800551771764fd8d504307e45c13d437e1b9
  | 7, 54 => 0x5f551320a455d89004c41799c68d63564246b959260062387b781e150c017c85c781cb5bc0124561
  | 7, 55 => 0x5e44f6e5476f9c8014c3119620708e290017b959561b06d8246f9c858801081fc08020531767096f
  | 7, 56 => 0x8005634455055e00545578bc239066f80157c4b51c205655a5c54554c0a004017f44f538836844f
  | 7, 57 => 0x53d575c5525c14e005660040157c016342208183169485042111545081665305a591f213d680fd6b
  | 7, 58 => 0x68d616c99358551081d250d7c5455152d5f12071549d009c9c7f96b1694b50d5a579f16049501401
  | 7, 59 => 0x14207d93e6f9430801b27001080207fd9f20c011796008169170a45c48e12c06784050813e0044d
  | 7, 60 => 0x501516355b20cc85054553c7a0c9680815b09d516d85213c8e239be709966919e5bd6353dc25cc20
  | 7, 61 => 0x749626bc6d8054e08143081430054b8096b7cc2016d61805d75144c80001589595d16b2396a69943
  | 7, 62 => 0x52de35914b5d14e58801618c31694b591b91140102967748200817d0818d0805c7d9410814c20e03
  | 7, 63 => 0x294308021081fe0e9c252d590809c291627f95e5a1715d9b70058d5d1685881d5d54e7841d0807b
  | 7, 64 => 0x5f8483017c1e9c28116b5f9645a93e01591709ec044011714375dc17093e004220854e5017a0887b
  | 7, 65 => 0x361e35f96f81d865ad6a651400060620c0155c0a5a8835e1b9815945f8c8005785f5786e168545a6
  | 7, 66 => 0x20db91a48325551541a40196406d6a7f96251c20604677154d6e58600401171716ed856097a54046
  | 7, 67 => 0x5c560531620288e09dc266c0551430081506045c825688219a5a9a35bc4f12c015644c13c3354001
  | 7, 68 => 0x142063d460cd4e6fda10056f028015c982080200195170801004a454c5b1ec0133c5b39c4f5bc20
  | 7, 69 => 0x721a96dc01529ae028335f9985c020539ae2504f5280153a045c19760851389430054d56d4365c83
  | 7, 70 => 0x58d46349813617a0196f684205e9815b46123801685a95a0015b56f59d3e458066055a6e4a355d4e
  | 7, 71 => 0x548080606595e54d510280119c8e1717d5146013c2b13d685581c6e54f1b60a51479004830055e
  | 7, 72 => 0x288e821400059b5895768a0c531585c17c0820858946098830742466dd6545a2239d058a0b5319b
  | 7, 73 => 0x5e16e8356f029665c05c58c0f5c1516dc010047b1a55b5a00159c69521902f1501d1705e95968959
  | 7, 74 => 0x609dc7b1455cd6a080200804b0288e1714b501730049c271435014b544a35c1750800f6dc011ac45
  | 7, 75 => 0x10406615cb02a0850d51709995f48e229406253e5bdec72db258dd4131405a08e68c4f5009523820
  | 7, 76 => 0x114954f95e090246f5450040a7d96812d7c518bc5a9a86504f5397d245b25c4677edf503d716fc5c
  | 7, 77 => 0x5dc01018016dc013add820c205894c8382660d76791ff08177529644fc972c0c36c80a6f56250d96
  | 7, 78 => 0x18182144600040f0ce10591595e801649405d96567cf80809c842050160f5c0a45156a2398f67d83
  | 7, 79 => 0x5f5c7561f83882028d465400f4199f005b7080200809550c206a1516dc01500064b94d0056f565d2
  | 7, 80 => 0x820c6c95f6f84b78d500815f6ca0c0056f5440171c0159ca450e12539628454d20d9a1703325406
  | 7, 81 => 0x150716135c97d
  | 8, 0 => 0x5361c8761913c8e8721b8682013c8e85d50004c38654c8604f85d4c67e168514a08215006142384f
  | 8, 1 => 0x6421f0821b5304f8621a531e18513e0048e23a1f23a1986d6413c205d8c3850018721e13c8e51820
  | 8, 2 => 0x5bd4c13e200802013d501ed46885510054a8714a851a62387b13d9f8515f862150055f8508e88020
  | 8, 3 => 0x859430044f541518594e8788e8580189223006165195788e225a08e8561f20c2086a1f13c0123801
  | 8, 4 => 0x814a899505185c1ee1f239512562113c208557685c0187c8e85d438622586a17004010814c6408e
  | 8, 5 => 0x87d6f1ee1d13d4689e151707b5321569a2450e1853217870838608313c0187de10061e660955921e
  | 8, 6 => 0x531438908e88c8e5204f88e1855e1f0922287a23238201ec4f13e19080248961723a1e13c4f004c3
  | 8, 7 => 0x40113e1589a256161f862252394388615292158642066223660838784f30e2086224081998561e
  | 8, 8 => 0x8908e0048e2395e5321708222006241700113c5c88e1413d4c5a22608020856228594c5314c89820
  | 8, 9 => 0x1ee25665512394c13d9913e278948e0062606c95890a40817686820006268721d2394c896220804f
  | 8, 10 => 0x88c248808e86c7b87d4f0061987c0186e198684f1ec8e866195408e006245307b5d9858758523a20
  | 8, 11 => 0x13e15005e1082225794c0821813e1d522172388e8507b0054c8515113e1458a1b2388e0054c85e1b
  | 8, 12 => 0x808e6622087d4c588c323a1a8796f640018514623a1c4fa2569a1b540a4876270800113e1925618
  | 8, 13 => 0x8821f004831ed5187e1f8694c8702086a1f8561f870200048e6656850e15875bb8744f238018604f
  | 8, 14 => 0x8545c89401868018544f784c323a1d13c0155e19891485361d88cc30044f23a20531828887b23a19
  | 8, 15 => 0x53e8784f5bc8e0062013d4687a1f6ee1e699bb13e1a081761ee205403f8744f8521f5348e53e1f
  | 8, 16 => 0x8561585615005626098223a1567c838608323a1485a155308e0061853d4c0043f87e188702013e1a
  | 8, 17 => 0x8561b4fa2423a2453a220808e004018621c6a05c170018721a889768561e0042085c8e85d4354215
  | 8, 18 => 0x80018894c06d4c8888e1ed46871512914c87e218961913e16536250822520c4f13d5e87d9023a24
  | 8, 19 => 0x5308e85c0106d4c87801859616a08e238206a2162380189551531bb85e1c88d4613e248704f5a217
  | 8, 20 => 0x420531488521713c0167e1687a1d891682387b854200814c239575453e0804f862262382085617
  | 8, 21 => 0x5882089561586246a19f2921f892178802053d4687c0188a1a080204fa175784f88e168594378550
  | 8, 22 => 0x53a1913c8e89e2113d4c0062366e15082238794c66d4c13d9089a25238205421717001255641ed4e
  | 8, 23 => 0x23a1d8888e2380113c4f8762123a1d88d628997a8508e8988e55d4f8944f6421b530205304f87d43
  | 8, 24 => 0x66e2086226531a623a1a5362087c7b2908e13e2387c8e8695013e1a0059f081438914823a232394f
  | 8, 25 => 0x5ea1a854018561453a266161513c0186c4f08020876265904f53219881510059966d512561f8704f
  | 8, 26 => 0x13e86d5f5448e86d4c13c4f532195321b8661f8654c2381e89e1f2397a54215
  | 9, 0 => 0x1ed4c5307b13c7b1ec7b5307b1ec4f2387b2387b13c8e13c8e1ec7b2387b1ec7b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 5 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 7 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 8 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 9 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 10 => checkCutEntry dom_38 roots_38 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 221 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 221 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 391 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 391 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 162 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 162 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18383740000145490127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129786__k11_aux

theorem PEqualNP.Outside.V_meta_129786__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383740000145490127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383740000145490127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129786__k11_aux.upper, PEqualNP.Outside.V_meta_129786__k11_aux.lower⟩
