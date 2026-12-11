// The table of loops of one number type (Part B of experiments/expansion4/README.md). EXPERIMENT.
#pragma once

namespace e4bench {

template <class T>
struct Table {
    using F = void (*)(const T*, const T*, T*, int);
    F add_tp, mul_tp, sqr_tp, neg_tp, add_lat, mul_lat, sqr_lat, horner, det3;
};

// nearest; round-up with the mode set once per loop; round-up with the mode set and restored around
// each operation (a program that runs to nearest and calls one round-up operation at a time)
Table<double> table_rn_double();
Table<float> table_rn_float();
Table<double> table_ru_double();
Table<float> table_ru_float();
Table<double> table_rus_double();
Table<float> table_rus_float();
Table<double> table_rur_double();   // per operation, the register-only scope of the library's arrays
Table<float> table_rur_float();

}  // namespace e4bench
